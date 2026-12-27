import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144013269854748707) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 9371864818334892130348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 1130512371275055172) (lf 135804250415303) (lf 135804250415303)) (lf 15638143161)) (node (node (lf 13422895238) (lf 138551552344148) (lf 13422895238) (lf 13422895238)) (node (lf 100617327796375) (lf 98962489475124) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 972878683977482252) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 14429905047) (lf 109955995140112) (lf 14429905047) (lf 14429905047)) (node (lf 8523341879) (lf 117654187327552) (lf 8523341879) (lf 8523341879)) (node (lf 62129722712141) (lf 8560172056890246201400) (lf 62129722712141) (lf 62129722712141)) (lf 3539297)) (node (node (lf 31338833174565) (lf 1144014369366392872) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012041) (lf 138000521592844) (lf 15638012041) (lf 15638012041)) (lf 16175177905) (lf 131948912074768))) (node (node (node (lf 872488965) (lf 109955995140131) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 810743596881182766) (lf 12282405043) (lf 12282405043)) (node (lf 761883) (lf 129756868476955) (lf 761883) (lf 761883)) (lf 16980484285)) (node (node (lf 11610988683) (lf 138551552344160) (lf 11610988683) (lf 11610988683)) (node (lf 3825655849) (lf 8855401024664405458996) (lf 3825655849) (lf 3825655849)) (node (lf 16443547845) (lf 1062968269248233492) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 1548429) (lf 1144026463994478608) (lf 1548429) (lf 1548429)) (node (lf 614467) (lf 963882476215369804) (lf 614467) (lf 614467)) (lf 139104396091565) (lf 3285391)) (node (node (lf 7181033515) (lf 1135019264605519912) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 138003206012948) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68727329169461) (lf 131948911853603))) (node (node (node (lf 13221666949) (lf 13087014976) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025331) (lf 1080959575597252654) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389402717) (lf 6789068426640514777096) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 11745222795) (lf 139646432772112) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 918834385179476022) (lf 417835) (lf 417835)) (node (lf 16577798375) (lf 828759099599945766) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 1466531) (lf 783720896249823272) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 138546787385428) (lf 918844288368394372) (lf 918844288368394372)) (lf 69826572574767) (lf 3342711)) (node (node (lf 95119232770189) (lf 8855220876281263800364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630351) (lf 138000521805862) (lf 1630351) (lf 1630351)) (lf 69826975162423) (lf 1080971124496269356))) (node (node (node (lf 11208351879) (lf 963882483530252364) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 1080959575597514798) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1107982274484158472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 1220629) (lf 95663954444304) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 109956800512064) (lf 4362575917) (lf 4362575917)) (node (lf 13282160193960349040680) (lf 118760410579012) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391829)) (node (node (lf 30239724216359) (lf 95663954444328) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 96766150270984) (lf 57729259987013) (lf 57729259987013)) (lf 17114718383) (lf 3539327)) (node (node (lf 25841409253391) (lf 8855256905078282829868) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 138004279984232) (lf 14430134419) (lf 14430134419)) (lf 9372058511608756486326) (lf 107214061436974)))) (node (node (node (node (lf 1138821) (lf 100066497396790) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715618958) (lf 8855401020266358947884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759)) (lf 2072827)) (node (node (lf 11476770955) (lf 117654187327555) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 900818887963639860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852630117) (lf 792724803412082702) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 3825393673) (lf 6442975248) (lf 3825393673) (lf 3825393673)) (node (lf 17114325175) (lf 131948912312384) (lf 17114325175) (lf 17114325175)) (node (lf 68727060930637) (lf 972886384317087812) (lf 68727060930637) (lf 68727060930637)) (lf 3309923)) (node (node (lf 57728185999399) (lf 117653516058664) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996939) (lf 138003205947404) (lf 5167996939) (lf 5167996939)) (lf 7986913395) (lf 94568939094056))) (node (node (node (lf 4630618117) (lf 112161125400640) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 819750793988456494) (lf 16308953267) (lf 16308953267)) (node (lf 680011) (lf 138005219836022) (lf 680011) (lf 680011)) (lf 14093884496544902398014)) (node (node (lf 13758472325) (lf 1135039060579942512) (lf 13758472325) (lf 13758472325)) (node (lf 4362543145) (lf 1144013269855109172) (lf 4362543145) (lf 4362543145)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 1237135) (lf 138546787287056) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 1144026463994544204) (lf 1663171) (lf 1663171)) (lf 130307497500845) (lf 3441009)) (node (node (lf 11745452171) (lf 1135024762163740712) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 1130504671606538262) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 13724904574675183108148) (lf 138549404860456))) (node (node (node (lf 1543577607) (lf 131954482479168) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 8855337970971087274030) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353229) (lf 792723703497785352) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 9346855575561) (lf 918828887084204048) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548467) (lf 9371864823832450269238) (lf 1548467) (lf 1548467)) (node (lf 16040911047) (lf 1071953479478394918) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 55528894341157) (lf 918828887084204072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1080981565830070358) (lf 1630279) (lf 1630279)) (lf 16175194347) (lf 3375485)) (node (node (lf 130304007577765) (lf 810742495222071340) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 138003206160422) (lf 16040648847) (lf 16040648847)) (lf 17114783987) (lf 819750794189783086))) (node (node (node (lf 13356032135) (lf 112163273048140) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 9372026949020989390894) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 8560117987306438590472) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 12147925125) (lf 98960341893136) (lf 12147925125) (lf 12147925125)) (node (lf 8389107757) (lf 1144024264971190336) (lf 8389107757) (lf 8389107757)) (node (lf 15638257865) (lf 1062958375522631750) (lf 15638257865) (lf 15638257865)) (lf 3424599)) (node (node (lf 56628540203047) (lf 98960341893160) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477220814650114056) (lf 1130511267736879112) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1657386792662171752) (lf 95662008287248)) (node (node (lf 11142328850567594852390) (lf 918828887084367916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544200348022960848916) (lf 138005085290612) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2023657) (lf 1144009971319988270)))) (node (node (node (node (lf 1138823) (lf 100062001020963) (lf 1138823) (lf 1138823)) (node (lf 131953275027628) (lf 1144008871808598060) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108004270019068054) (lf 118760543928347) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701)) (node (node (lf 24740152582155) (lf 1135024766928781398) (lf 24740152582155) (lf 24740152582155)) (node (lf 9076653869361651826838) (lf 8855355988668131672116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 1044931880103510030) (lf 6778560549) (lf 6778560549)) (lf 3375405)) (node (node (lf 153935386165268) (lf 109956800512016) (lf 153935386165268) (lf 153935386165268)) (node (lf 1441187619047702584) (lf 1144046255204073536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68726792233005) (lf 1044953874094161990) (lf 68726792233005) (lf 68726792233005)) (lf 3260777)) (node (node (lf 57727112224777) (lf 139646432968744) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 138003205963790) (lf 1925323) (lf 1925323)) (lf 16577880275) (lf 10939269160))) (node (node (node (lf 9463472261) (lf 5637693504) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412517) (lf 819750796135940142) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (lf 17114718399)) (node (node (lf 1171471) (lf 1144052852273938499) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 918834384642506806) (lf 499763) (lf 499763)) (node (lf 7047274535) (lf 9076861016248450646038) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 1335331) (lf 1135024762163740688) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1080976068271931468) (lf 55531042086981) (lf 55531042086981)) (lf 8855504637150434525356) (lf 3178869)) (node (node (lf 59926403915789) (lf 139646433230888) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480325) (lf 1130531059885998102) (lf 15906480325) (lf 15906480325)) (lf 16980549813) (lf 94562295316515))) (node (node (node (lf 4764852231) (lf 138551552344128) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 9298077843139431333934) (lf 103915996881045) (lf 103915996881045)) (node (lf 8523620447) (lf 972868788104249352) (lf 8523620447) (lf 8523620447)) (lf 3514795)) (node (node (lf 1204243) (lf 1135001672419213328) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 9371909859828724056118) (lf 1564843) (lf 1564843)) (node (lf 15503777959) (lf 882806693846089784) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 99517413499013) (lf 1135001672419213352) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 1135039055815114848) (lf 14430052551) (lf 14430052551)) (lf 140203907735727) (lf 3473789)) (node (node (lf 130303739076749) (lf 810742497369554988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974473) (lf 1130537658029604902) (lf 1974473) (lf 1974473)) (lf 17114783959) (lf 918829992434565166))) (node (node (node (lf 2751602697) (lf 1144026463994478659) (lf 2751602697) (lf 2751602697)) (node (lf 93696104730989123407855654) (lf 819754094670823476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892547) (lf 1044953869933412360) (lf 1892547) (lf 1892547)) (lf 3522835)) (node (node (lf 5838659603) (lf 1135006070465789968) (lf 5838659603) (lf 5838659603)) (node (lf 1548461) (lf 1080976068271767616) (lf 1548461) (lf 1548461)) (node (lf 7449976939) (lf 134154915545204) (lf 7449976939) (lf 7449976939)) (lf 3490139)) (node (node (lf 100617059360903) (lf 1135006070465789992) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 138003205914632) (lf 13490512009) (lf 13490512009)) (lf 16175194349) (lf 112155286855696)) (node (node (lf 97318524510375) (lf 1080958476085624876) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 1130512370469748792) (lf 1761367) (lf 1761367)) (lf 16577667257) (lf 98966985932852)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 810743594733699118) (lf 3691421747) (lf 3691421747)) (node (lf 14564376776) (lf 1130534361642156102) (lf 14564376776) (lf 14564376776)) (lf 14020088513050675216444)) (node (node (lf 42334217707533) (lf 131954482479200) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772813353) (lf 1080962874132299828) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638241445) (lf 972859992816402452) (lf 15638241445) (lf 15638241445)) (lf 3506477)) (node (node (lf 221195) (lf 963882476215304208) (lf 221195) (lf 221195)) (node (lf 175926223028280) (lf 1080973869248675912) (lf 175926223028280) (lf 175926223028280)) (node (lf 139104127639757) (lf 9076870070726705397868) (lf 139104127639757) (lf 139104127639757)) (lf 3195245)) (node (node (lf 10920940896786378424328) (lf 1080973869248479272) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59928551710789) (lf 1130494775867523092) (lf 59928551710789) (lf 59928551710789)) (lf 2007157) (lf 112163272884264))) (node (node (node (lf 10000375941) (lf 117660831105088) (lf 10000375941) (lf 10000375941)) (node (lf 93089501971846011145191444) (lf 918829986595995694) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 137453719142602) (lf 1130537662861443182) (lf 137453719142602) (lf 137453719142602)) (lf 2072817)) (node (node (lf 9961448974183116652550) (lf 4295294992) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 516147) (lf 1080963973643763766) (lf 516147) (lf 516147)) (node (lf 7986798663) (lf 1044931881579905060) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 417827) (lf 139646433230864) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 117654187327572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574827) (lf 3211639)) (node (node (lf 11068532865973856059404) (lf 6715398563727063498796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 1130494776941264932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543) (lf 94563637682220))) (node (node (node (lf 9597689991) (lf 139651063988288) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 1080959575597416494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556818524) (lf 118759068073992) (lf 193520556818524) (lf 193520556818524)) (lf 3293449)) (node (node (lf 14161191059) (lf 95661806960656) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 9298239977124063477814) (lf 2056363) (lf 2056363)) (node (lf 57731273269289) (lf 1062950678941237304) (lf 57731273269289) (lf 57731273269289)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 95661806960680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 1130481580922486792) (lf 14430036103) (lf 14430036103)) (lf 16040943791) (lf 3383707)) (node (node (lf 8707709976289488486540) (lf 819749694476828716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 138001058758712) (lf 5839167571) (lf 5839167571)) (lf 16577650871) (lf 963865983540813870))) (node (node (node (lf 9195012228) (lf 13087014996) (lf 9195012228) (lf 9195012228)) (node (lf 101717107957927) (lf 900818886352961588) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 828759097855115276) (lf 1925283) (lf 1925283)) (lf 3473689)) (node (node (lf 14429642899) (lf 963870381587218448) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 6443139136) (lf 4362592311) (lf 4362592311)) (node (lf 16040943787) (lf 1099005864239333480) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 1035927981531652258) (lf 918834384642424872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 1130537656016338952) (lf 128107668906181) (lf 128107668906181)) (lf 16175194289) (lf 117653516083216)) (node (node (lf 131403519221903) (lf 9298059827641410191404) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672278) (lf 1130534360702631992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443449529) (lf 98962489499700))))) (node (node (node (node (node (lf 286725) (lf 1144013272338382900) (lf 286725) (lf 286725)) (node (lf 8781505959783715651750) (lf 963864884029325356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 118760409694235) (lf 119311441649815) (lf 119311441649815)) (lf 1108019664322756792)) (node (node (lf 13422895236) (lf 139648916504660) (lf 13422895236) (lf 13422895236)) (node (lf 135801968418967) (lf 1080962874132135988) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852597349) (lf 1062968268711362572) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 112155286831120) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 1080981565829988416) (lf 8523341871) (lf 8523341871)) (node (lf 62129722712109) (lf 8560181064089500958776) (lf 62129722712109) (lf 62129722712109)) (lf 3162467)) (node (node (lf 22542605918217) (lf 109955995140136) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 828739301008433164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1974505) (lf 138551552344080))) (node (node (node (lf 1409359877) (lf 109955995164736) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 8855247898978539700270) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 138004548747372) (lf 778323) (lf 778323)) (lf 9335178535360133824700)) (node (node (lf 13758472331) (lf 139648916504672) (lf 13758472331) (lf 13758472331)) (node (lf 35737953542185) (lf 9371909858729212428340) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443547813) (lf 9076861015148939018260) (lf 16443547813) (lf 16443547813)) (lf 3195187)) (node (node (lf 1810573) (lf 117653516222480) (lf 1810573) (lf 1810573)) (node (lf 680003) (lf 112156629172300) (lf 680003) (lf 680003)) (lf 132507057627309) (lf 3342703)) (node (node (lf 11745468587) (lf 1144026463994478632) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 1130531059751780372) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 64328208916533) (lf 131952334995496))) (node (node (node (lf 13221798021) (lf 131948912050211) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 1135002771931004974) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820749) (lf 6124994647185017716744) (lf 6241820749) (lf 6241820749)) (lf 3219847)) (node (node (lf 11745222791) (lf 783720896249823248) (lf 11745222791) (lf 11745222791)) (node (lf 352283) (lf 918834385984782390) (lf 352283) (lf 352283)) (node (lf 15638257863) (lf 118759068319782) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 1351717) (lf 810742494416699432) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 139646433230932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324271) (lf 3449251)) (node (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958031) (lf 1130504672680280102) (lf 1958031) (lf 1958031)) (lf 69826975031351) (lf 1144008871808360492))) (node (node (node (lf 13355835527) (lf 112156629106723) (lf 13355835527) (lf 13355835527)) (node (lf 31339772698647) (lf 1135002771931267118) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (lf 3326223)) (node (node (lf 5704425491) (lf 1080959575597105168) (lf 5704425491) (lf 5704425491)) (node (lf 8389140541) (lf 963880277192015936) (lf 8389140541) (lf 8389140541)) (node (lf 108807456308923179341512744) (lf 1044942877501489220) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424597)) (node (node (lf 56628003282983) (lf 1135002771930857512) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 138000521560072) (lf 40136939708425) (lf 40136939708425)) (lf 9372026984762366017710) (lf 112161125400643)) (node (node (lf 61026049810471) (lf 9297978762848117375020) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 138004548419692) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023669) (lf 1135002771931029550)))) (node (node (node (node (lf 1204357) (lf 100060054945846) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 9371909854331165917228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 1130534361507938372) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 11476787339) (lf 1080981565829988419) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 918833285667848244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693637) (lf 828759097989333006) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 3825377289) (lf 131948912050192) (lf 3825377289) (lf 3825377289)) (node (lf 1564847) (lf 138546787385408) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 1044953873959944260) (lf 68727060930605) (lf 68727060930605)) (lf 3342691)) (node (node (lf 57727112241161) (lf 6442975272) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 1130494775464869902) (lf 1679563) (lf 1679563)) (lf 7986896979) (lf 95668450738216))) (node (node (node (lf 2483200005) (lf 112155286855744) (lf 2483200005) (lf 2483200005)) (node (lf 16308920467) (lf 7379517380278345973806) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608356753915930) (lf 1130533264412213352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102)) (node (node (lf 112711552835717) (lf 1144046257687216240) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 7449944167) (lf 828759098526203926) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 1564823) (lf 139646433132560) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 963882476886474828) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 3457393)) (node (node (lf 15772016811) (lf 1144031961552699432) (lf 15772016811) (lf 15772016811)) (node (lf 13758980293) (lf 882787994900324374) (lf 13758980293) (lf 13758980293)) (lf 16443662517) (lf 138551552344104))) (node (node (node (lf 2617319431) (lf 138546787123235) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447573) (lf 918829987132964910) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810637) (lf 792724803009429512) (lf 1810637) (lf 1810637)) (lf 3416479)) (node (node (lf 149534722342924) (lf 963864884028997648) (lf 149534722342924) (lf 149534722342924)) (node (lf 1548459) (lf 100062001266742) (lf 1548459) (lf 1548459)) (node (lf 16040911015) (lf 1098975077242667046) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 963864884028997672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858498) (lf 1135024762163822678) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 132507192090799) (lf 3391869)) (node (node (lf 130304007577741) (lf 7527082324569524437036) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855441318030) (lf 1130531060959739942) (lf 130855441318030) (lf 130855441318030)) (lf 16577880279) (lf 95668450885678))) (node (node (node (lf 7305658333200028598407) (lf 1080976073842098252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 9372080992216517935150) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 972885280778911752) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 98966046916740) (lf 98961684070416) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 112155823800384) (lf 12685058221) (lf 12685058221)) (node (lf 16175145189) (lf 127557845778536) (lf 16175145189) (lf 16175145189)) (lf 3490135)) (node (node (lf 88859811084653856798556166) (lf 900818886352863272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 891787497707888648) (lf 119310502125765) (lf 119310502125765)) (lf 202317723713644) (lf 100066497314832)) (node (node (lf 11142328842320922066958) (lf 94563637657644) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308438262509879316) (lf 135251742343195) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023641) (lf 98960341893155)))) (node (node (node (node (lf 1204359) (lf 100066497658934) (lf 1204359) (lf 1204359)) (node (lf 16107577518) (lf 9298239971626505338924) (lf 16107577518) (lf 16107577518)) (node (lf 1108004270018969750) (lf 138003206422598) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 68727329366077)) (node (node (lf 42332338626571) (lf 1144031961552699459) (lf 42332338626571) (lf 42332338626571)) (node (lf 9076653868811560468630) (lf 9298077846437966217268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709733) (lf 1062946278613024782) (lf 15906709733) (lf 15906709733)) (lf 3391789)) (node (node (lf 153935386165256) (lf 963880277192015888) (lf 153935386165256) (lf 153935386165256)) (node (lf 1441187619047702584) (lf 1144052852273938496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 110016824881924623630630956) (lf 9076861042636729712710) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309929)) (node (node (lf 57728185999369) (lf 109956800512040) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 1130531059349127182) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 109955994943523))) (node (node (node (lf 10000343173) (lf 13086916672) (lf 10000343173) (lf 10000343173)) (node (lf 31339638464533) (lf 8855256906177794457646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (lf 1148555360443678910)) (node (node (lf 25839664226315) (lf 95660598951952) (lf 25839664226315) (lf 25839664226315)) (node (lf 499755) (lf 100061195796534) (lf 499755) (lf 499755)) (node (lf 7986864231) (lf 792724804888477732) (lf 7986864231) (lf 7986864231)) (lf 3522875)) (node (node (lf 303139) (lf 1144031961552699408) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 1135019264605683788) (lf 46734412128261) (lf 46734412128261)) (lf 9298240007368015970476) (lf 3195253)) (node (node (lf 11068316684945203691532) (lf 1135039055815114792) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758931085) (lf 1130534358420930582) (lf 13758931085) (lf 13758931085)) (lf 16443547829) (lf 94562496806956))) (node (node (node (lf 2617434119) (lf 139646432968739) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 9371864819434403758126) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523604055) (lf 828759097586679816) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 1144008871808172048) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2056383) (lf 1080963973644025910) (lf 2056383) (lf 2056383)) (node (lf 9076870068535266164902) (lf 891813893100847160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 125906229502117) (lf 1144008871808172072) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1144046255204073568) (lf 127008023060679) (lf 127008023060679)) (lf 16175194287) (lf 3506557)) (node (node (lf 6936768500368374268044) (lf 8855247897879028072492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174915785) (lf 1130538757541249062) (lf 16174915785) (lf 16174915785)) (lf 17114783927) (lf 918841538044854318))) (node (node (node (lf 4899086345) (lf 117653516222531) (lf 4899086345) (lf 4899086345)) (node (lf 93696104730989123407855638) (lf 8855256909476329340980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 9076861008551869251592) (lf 1892515) (lf 1892515)) (lf 3375385)) (node (node (lf 5838659591) (lf 1144013269854748688) (lf 5838659591) (lf 5838659591)) (node (lf 16980091053) (lf 1135019264605519936) (lf 16980091053) (lf 16980091053)) (node (lf 16040960235) (lf 135254427172982) (lf 16040960235) (lf 16040960235)) (lf 3318163)) (node (node (lf 127005875364007) (lf 1144013269854748712) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 1130531058946473992) (lf 128107668906183) (lf 128107668906183)) (lf 16175194349) (lf 112163272884240)) (node (node (lf 105015240155303) (lf 1135001672419377196) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426780905495) (lf 138003206307896) (lf 65426780905495) (lf 65426780905495)) (lf 2007273) (lf 98961684193332)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 3691405331) (lf 7527082325669036064814) (lf 3691405331) (lf 3691405331)) (node (lf 778333) (lf 1130537660177088582) (lf 778333) (lf 778333)) (lf 14020088513050138345532)) (node (node (lf 9887652990688889487364) (lf 138546787385379) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655861) (lf 1135006070466052148) (lf 3825655861) (lf 3825655861)) (node (lf 16443613413) (lf 828759098391986196) (lf 16443613413) (lf 16443613413)) (lf 3522861)) (node (node (lf 1220749) (lf 112156629106704) (lf 1220749) (lf 1220749)) (node (lf 175926223011896) (lf 1135017065582428232) (lf 175926223011896) (lf 175926223011896)) (node (lf 139104127639725) (lf 9076897092324469669996) (lf 139104127639725) (lf 139104127639725)) (lf 3162479)) (node (node (lf 1400875) (lf 1135017065582231592) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 138000521658388) (lf 42336231399437) (lf 42336231399437)) (lf 68727329415253) (lf 10939531304))) (node (node (node (lf 11074117765) (lf 6442975267) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 95663149285422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 1130538762373087342) (lf 1810525) (lf 1810525)) (lf 17047716080)) (node (node (lf 1215997189164187654) (lf 6442778640) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516139) (lf 1135007169977516086) (lf 516139) (lf 516139)) (node (lf 7986798631) (lf 1071953479344177188) (lf 7986798631) (lf 7986798631)) (lf 3440961)) (node (node (lf 1351843) (lf 1135039055815114768) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1080981565829988436) (lf 125907840344261) (lf 125907840344261)) (lf 62129856929839) (lf 3228023)) (node (node (lf 11068532865973856010252) (lf 783720897457799212) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663175) (lf 96768029392923) (lf 1663175) (lf 1663175)) (lf 69826975260759) (lf 963864884029186092))) (node (node (node (lf 10134560903) (lf 109957605818435) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 963865984212058158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556818524) (lf 1044931879700856840) (lf 193520556818524) (lf 193520556818524)) (lf 3326217)) (node (node (lf 12013723795) (lf 918829986595848208) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065187498) (lf 9372026953419035902006) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 57731139051561) (lf 1071957878195994680) (lf 57731139051561) (lf 57731139051561)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 900815587817930792) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 1130484879457419272) (lf 127008023044231) (lf 127008023044231)) (lf 17114718439) (lf 3441023)) (node (node (lf 8707709974640019669132) (lf 7527091331768779194412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 138001864065092) (lf 5704933395) (lf 5704933395)) (lf 140204310421687) (lf 95663954444323))) (node (node (node (lf 109960357789828) (lf 131952334995540) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 918833285130879028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990819) (lf 891809492638416908) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 118209782145171) (lf 100062001020944) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 131948912214080) (lf 4362592303) (lf 4362592303)) (node (lf 15772246187) (lf 1108013063494090856) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 1035923583015338118) (lf 100062001020968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 1130538755527983112) (lf 119310502109321) (lf 119310502109321)) (lf 16175194289) (lf 10939531280)) (node (node (lf 131403384971431) (lf 9371846803936382615596) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 1130537659237564472) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1908953) (lf 107214464090164))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854871604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 94564443127852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 138003206406212) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 1138699) (lf 139646433132611) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 1135006070465888308) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258181) (lf 9076861010750892507148) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 1543675913) (lf 5637668880) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 1135024762163740736) (lf 12819292335) (lf 12819292335)) (node (lf 68726792478797) (lf 1071975470918910008) (lf 68726792478797) (lf 68726792478797)) (lf 3195235)) (node (node (lf 57727112241189) (lf 112155286831144) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1130504670935449612) (lf 1663051) (lf 1663051)) (lf 16175145137) (lf 139648916504592))) (node (node (node (lf 2483101701) (lf 109964249595968) (lf 2483101701) (lf 2483101701)) (node (lf 16308936883) (lf 9297969756748374245422) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 138004682965102) (lf 778315) (lf 778315)) (lf 2089087)) (node (node (lf 112711552835723) (lf 139646433230915) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362543157) (lf 1080962874132398132) (lf 4362543157) (lf 4362543157)) (node (lf 15369543845) (lf 972867689532129302) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 14832279693) (lf 6443139088) (lf 14832279693) (lf 14832279693)) (node (lf 1614019) (lf 1080976068271833164) (lf 1614019) (lf 1614019)) (lf 139104127590605) (lf 3375473)) (node (node (lf 11611234443) (lf 6443139112) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 1130494776001740822) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13724936101522781798484) (lf 131948912074792))) (node (node (node (lf 1105927) (lf 131952334995520) (lf 1105927) (lf 1105927)) (node (lf 134702322573477) (lf 1144009971319963694) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 7305586267904576503816) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 1171591) (lf 819749693805658128) (lf 1171591) (lf 1171591)) (node (lf 94905178124558540946620442) (lf 8855355989767643299894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638257831) (lf 1044931881714122790) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 29140078370853) (lf 819749693805658152) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 1135039055815114836) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 69826438291503) (lf 3187075)) (node (node (lf 103915728511141) (lf 9371729710346070769708) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040681671) (lf 1130511269750145062) (lf 16040681671) (lf 16040681671)) (lf 13798732086116386390102) (lf 819750793317302307))) (node (node (node (lf 11208417415) (lf 112161125564492) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508519) (lf 1144009971320225838) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 5704687637) (lf 1135002771930857488) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 109957605818432) (lf 4094074925) (lf 4094074925)) (node (lf 13282128667113555558440) (lf 118760544796742) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539285)) (node (node (lf 56628540153895) (lf 1144009971319816232) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 10939072528)) (node (node (lf 61026049777679) (lf 9371765739143089799212) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 130853695766555) (lf 64327135043605) (lf 64327135043605)) (lf 16577896665) (lf 1135014320159031342)))) (node (node (node (node (lf 1335429) (lf 107214598045750) (lf 1335429) (lf 1335429)) (node (lf 132503030849709) (lf 1080958476085887020) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108004270019068102) (lf 1130537660042870852) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056435)) (node (node (lf 909820592747806859) (lf 1080981571400237142) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651925142) (lf 7896125296833490157620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564549) (lf 891809492772634638) (lf 7852564549) (lf 7852564549)) (lf 3424553)) (node (node (lf 1261038683465875464) (lf 138546787123216) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17114325167) (lf 139646433230912) (lf 17114325167) (lf 17114325167)) (node (lf 62129722466349) (lf 1062968272469459012) (lf 62129722466349) (lf 62129722466349)) (lf 3178857)) (node (node (lf 31338833158153) (lf 131948912050216) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 1130511268139532302) (lf 15772262603) (lf 15772262603)) (lf 16443662547) (lf 98966985670696))) (node (node (node (lf 4630683653) (lf 112163272884288) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 7527091332868290822190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (lf 17114783983)) (node (node (lf 13758734477) (lf 1144046255204073539) (lf 13758734477) (lf 13758734477)) (node (lf 12416630964) (lf 9372026952319524274228) (lf 12416630964) (lf 12416630964)) (node (lf 7986815079) (lf 118759068188694) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 1564815) (lf 117654187327504) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 8855401037858544992332) (lf 1613893) (lf 1613893)) (lf 9298240007368016167116) (lf 3482023)) (node (node (lf 8633859947400709554314) (lf 131948912312360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 1130511268676403222) (lf 130305886871693) (lf 130305886871693)) (lf 139104664576181) (lf 139648916504616))) (node (node (node (lf 4764803079) (lf 138549404860480) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 7896125293534955274286) (lf 101716973625493) (lf 101716973625493)) (node (lf 2072797) (lf 6789149491433807593480) (lf 2072797) (lf 2072797)) (lf 3449251)) (node (node (lf 149534722342920) (lf 94564442800144) (lf 149534722342920) (lf 149534722342920)) (node (lf 2056381) (lf 963870382258569270) (lf 2056381) (lf 2056381)) (node (lf 16577781959) (lf 1107982276497424422) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 94564442800168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 1144031961552781398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194343) (lf 3416479)) (node (node (lf 103915460010125) (lf 810742496564248620) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679561) (lf 1130533259983028262) (lf 1679561) (lf 1679561)) (lf 16577880247) (lf 107214061174830))) (node (node (node (lf 1122313) (lf 1135019267223158860) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 819754092523339828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 9002893888271801679880) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 1237015) (lf 98962489376784) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 963882476215304256) (lf 1548469) (lf 1548469)) (node (lf 15638241481) (lf 129756869034092) (lf 15638241481) (lf 15638241481)) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 918833285130780712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (lf 202317723713640) (lf 10939269136)) (node (node (lf 11142328850567594852366) (lf 963864884029161516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308434414017740820) (lf 138005219508342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023609) (lf 98960543318068)))) (node (node (node (node (lf 1335431) (lf 100062001127478) (lf 1335431) (lf 1335431)) (node (lf 16107577516) (lf 9372080991117006307372) (lf 16107577516) (lf 16107577516)) (node (lf 1108003719927611542) (lf 1130531063107223622) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020088513050675347548)) (node (node (lf 24740152582149) (lf 131952334995552) (lf 24740152582149) (lf 24740152582149)) (node (lf 1515577) (lf 9371864822732938641460) (lf 1515577) (lf 1515577)) (node (lf 16443580645) (lf 972878684111699982) (lf 16443580645) (lf 16443580645)) (lf 3440941)) (node (node (lf 153935386148872) (lf 109957605818384) (lf 153935386148872) (lf 153935386148872)) (node (lf 1441187619047702584) (lf 109957605916744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 110016382146554406048989228) (lf 1108015265201700972) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342697)) (node (node (lf 10920724715757726105608) (lf 963880277192015912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15772246155) (lf 1130537656418992142) (lf 15772246155) (lf 15772246155)) (lf 16309182643) (lf 109955995164712))) (node (node (node (lf 11074084997) (lf 117653516058659) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 9297978763947629002798) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056403) (lf 1130537662727225452) (lf 2056403) (lf 2056403)) (lf 2089213)) (node (node (lf 25839664226311) (lf 98959536488464) (lf 25839664226311) (lf 25839664226311)) (node (lf 499739) (lf 963870381587300406) (lf 499739) (lf 499739)) (node (lf 7449927751) (lf 828759099465728036) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 319523) (lf 131948912312336) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 1144026463994642508) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 9298240007367613317292) (lf 3277173)) (node (node (lf 11068532865973856059428) (lf 1144052852273938472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906480269) (lf 1130537656955863062) (lf 15906480269) (lf 15906480269)) (lf 139104664461493) (lf 107213926957100))) (node (node (node (lf 4764917767) (lf 139648916504640) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 963865983540953134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 193520556818524) (lf 882802293115224072) (lf 193520556818524) (lf 193520556818524)) (lf 3178761)) (node (node (lf 10134659219) (lf 810743593928343568) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 1135007169977778230) (lf 1466539) (lf 1466539)) (node (lf 1908841) (lf 118759605272632) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 125906229436549) (lf 810743593928343592) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 1144052852273938528) (lf 118210990497927) (lf 118210990497927)) (lf 17114718443) (lf 3539325)) (node (node (lf 8707709976289488486564) (lf 9297969755648862617644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16107798728) (lf 101166881374235) (lf 16107798728) (lf 16107798728)) (lf 16577781975) (lf 95668451049518))) (node (node (node (lf 4899282953) (lf 10939531348) (lf 4899282953) (lf 4899282953)) (node (lf 93696104703966975552176150) (lf 9297978767246163886132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990891) (lf 792723703766220812) (lf 1990891) (lf 1990891)) (lf 3408153)) (node (node (lf 5838921751) (lf 100059853537296) (lf 5838921751) (lf 5838921751)) (node (lf 2072765) (lf 1144026463994478656) (lf 2072765) (lf 2072765)) (node (lf 15906726091) (lf 1062977067220303976) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 127005338427527) (lf 100059853537320) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125705) (lf 1130533257969762312) (lf 119310502125705) (lf 119310502125705)) (lf 16175194345) (lf 10939432976)) (node (node (lf 97318524477583) (lf 1144008871808335916) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248672326) (lf 1130531062167699512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2007257) (lf 98962489376803)))) (node (node (node (node (lf 1597587) (lf 1135007169977540662) (lf 1597587) (lf 1597587)) (node (lf 7717937171) (lf 810743596075876398) (lf 7717937171) (lf 7717937171)) (node (lf 761939) (lf 1130538759688732742) (lf 761939) (lf 761939)) (lf 114852565098911132447113276)) (node (node (lf 9887797105876965343236) (lf 138549404860512) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737953558569) (lf 1144013269855010868) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906676933) (lf 118759068172308) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 1548437) (lf 1080976068271767568) (lf 1548437) (lf 1548437)) (node (lf 565315) (lf 1144024264971386952) (lf 565315) (lf 565315)) (lf 130307900154029) (lf 3211631)) (node (node (lf 3154485291) (lf 1144024264971190312) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710733) (lf 882786895388696596) (lf 59928551710733) (lf 59928551710733)) (lf 64329148440629) (lf 6442999848))) (node (node (node (lf 13221601413) (lf 10939531328) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 963865983540789294) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321749) (lf 792710509358055432) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 11745222795) (lf 131948911853584) (lf 11745222795) (lf 11745222795)) (node (lf 516123) (lf 1144014369366474806) (lf 516123) (lf 516123)) (node (lf 6912794663) (lf 1108004266595762212) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 1368227) (lf 1144046255204073488) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 1144031961552699476) (lf 125907840311429) (lf 125907840311429)) (lf 69826572574823) (lf 3252619)) (node (node (lf 97318390292645) (lf 7895990184446622285868) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958091) (lf 138000521789476) (lf 1958091) (lf 1958091)) (lf 69826975260727) (lf 94568939520044))) (node (node (node (lf 11208302727) (lf 1144024264971190307) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 8855401021365870575662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 23623114846) (lf 1062946278210371592) (lf 23623114846) (lf 23623114846)) (lf 3195149)) (node (node (lf 14161207443) (lf 95663149137936) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 9372080996614564446262) (lf 1548349) (lf 1548349)) (node (lf 62129453998121) (lf 1107986675215024184) (lf 62129453998121) (lf 62129453998121)) (lf 3490125)) (node (node (lf 8412526040113556504708) (lf 95663149137960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1130485978969063432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773452463) (lf 3473791)) (node (node (lf 8707709976289488437388) (lf 7896026213243641315372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7718232147) (lf 138001998282822) (lf 7718232147) (lf 7718232147)) (lf 140204310323383) (lf 95668451147822))) (node (node (node (lf 109960357789828) (lf 131954482479188) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 98961684168756) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929278100447367282850) (lf 118759068106764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522841)) (node (node (lf 12282159239) (lf 1135007169977434128) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 138546787287104) (lf 8523358271) (lf 8523358271)) (node (lf 9224444023324234301610) (lf 1108015262517346412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 1035927981061849222) (lf 1080963973643681832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 1130494775330652172) (lf 15638143177) (lf 15638143177)) (lf 1974509) (lf 6442999824)) (node (node (lf 131403384971407) (lf 7896125292435443646508) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 1130538758749208632) (lf 119311441748167) (lf 119311441748167)) (lf 1908921) (lf 1080971125033140276))))) (node (node (node (node (node (lf 1106053) (lf 100059853537315) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651726) (lf 963864884700430380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 1130531062973005892) (lf 118211661586583) (lf 118211661586583)) (lf 1040507)) (node (node (lf 1006739467) (lf 117658683703382) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 1144013269854847028) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258149) (lf 792723703900438542) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 3825393685) (lf 117653516058640) (lf 3825393685) (lf 3825393685)) (node (lf 1564855) (lf 1144031961552699456) (lf 1564855) (lf 1564855)) (node (lf 68726792478765) (lf 9076861034940148318264) (lf 68726792478765) (lf 68726792478765)) (lf 3260771)) (node (node (lf 31338833174537) (lf 5637668904) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181279307) (lf 1130512367516958732) (lf 7181279307) (lf 7181279307)) (lf 1974449) (lf 139646432993296))) (node (node (node (lf 4630585349) (lf 112155286831139) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 9371756733043346669614) (lf 12282388627) (lf 12282388627)) (node (lf 778267) (lf 138005085618292) (lf 778267) (lf 778267)) (lf 14093884496544902529086)) (node (node (lf 11610988677) (lf 139651063988320) (lf 11610988677) (lf 11610988677)) (node (lf 3825639465) (lf 1135006070466150452) (lf 3825639465) (lf 3825639465)) (node (lf 9003074085041038983332) (lf 792724803948953622) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565)) (node (node (lf 120958896734348) (lf 131948912214032) (lf 120958896734348) (lf 120958896734348)) (node (lf 1630403) (lf 1135019264605585484) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 3408241)) (node (node (lf 15772000427) (lf 131948912214056) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 138000521674774) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 13724936101522781798452) (lf 131954482479144))) (node (node (node (lf 1006706695) (lf 131948912074816) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 900815589428756526) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369933) (lf 9076473698983914684424) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 1433743) (lf 94562295316496) (lf 1433743) (lf 1433743)) (node (lf 1564861) (lf 9298077847537477845046) (lf 1564861) (lf 1564861)) (node (lf 16577847527) (lf 1062946280223637542) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 29140078338053) (lf 94562295316520) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878448541828) (lf 1144052852273938516) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13503521126143666995246) (lf 3219847)) (node (node (lf 97318390243469) (lf 6715425585324827770924) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624729743) (lf 1130512369261789222) (lf 13624729743) (lf 13624729743)) (lf 13798700558169410289718) (lf 819750800632234030))) (node (node (node (lf 13355901063) (lf 112156629106755) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508503) (lf 9298239972726016966702) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990885) (lf 972878683709046792) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 12147925139) (lf 1144009971319816208) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 1135017065582231616) (lf 8389107765) (lf 8389107765)) (node (lf 16175145191) (lf 1044943977013116998) (lf 16175145191) (lf 16175145191)) (lf 3359063)) (node (node (lf 30239724199943) (lf 819754091852234792) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 882780298318929928) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 94562496643088)) (node (node (lf 11142112669538808283150) (lf 900814488306450476) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879364) (lf 138004682637422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577896633) (lf 1144009973803499566)))) (node (node (node (node (lf 1597573) (lf 100061195821110) (lf 1597573) (lf 1597573)) (node (lf 11879694508) (lf 1135001672419639340) (lf 11879694508) (lf 11879694508)) (node (lf 972895731106496662) (lf 1130538759554515012) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056427)) (node (node (lf 1155085) (lf 1135024762163740739) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 918833286473154612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852564517) (lf 118759068123150) (lf 7852564517) (lf 7852564517)) (lf 3457321)) (node (node (lf 153933104447496) (lf 139646432968720) (lf 153933104447496) (lf 153933104447496)) (node (lf 2089151) (lf 1135039055815114816) (lf 2089151) (lf 2089151)) (node (lf 68726792429645) (lf 9076861041537218084932) (lf 68726792429645) (lf 68726792429645)) (lf 3211625)) (node (node (lf 57728185999397) (lf 138546787123240) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 1130512367651176462) (lf 13758980235) (lf 13758980235)) (lf 16443662515) (lf 100066497314856))) (node (node (node (lf 4630814725) (lf 10939433024) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635)) (lf 17114783935)) (node (node (lf 918828891447050372) (lf 1144052854756982908) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516157) (lf 9372080995515052818484) (lf 516157) (lf 516157)) (node (lf 7047274567) (lf 1107982275423682582) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 12751913102) (lf 1080981565829988368) (lf 12751913102) (lf 12751913102)) (node (lf 46734412161093) (lf 9371909871923351961676) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007368016167084) (lf 3539313)) (node (node (lf 1417261) (lf 138546787385384) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 138003206029334) (lf 14832738501) (lf 14832738501)) (lf 16980549861) (lf 139651063988264))) (node (node (node (lf 2617368583) (lf 138546787147840) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 918829987938271278) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510338135) (lf 7305658325498614562824) (lf 6510338135) (lf 6510338135)) (lf 3482023)) (node (node (lf 149534722326536) (lf 1080958476085461008) (lf 149534722326536) (lf 149534722326536)) (node (lf 1564851) (lf 8855401025763917086774) (lf 1564851) (lf 1564851)) (node (lf 16577781927) (lf 9076861025044543668262) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 1080958476085461032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 9372026971011221946454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507192058031) (lf 3441021)) (node (node (lf 130304812884133) (lf 7896017206044386557996) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974477) (lf 1130534359494672422) (lf 1974477) (lf 1974477)) (lf 17114783975) (lf 900815587817930787))) (node (node (node (lf 1140924423) (lf 1144026466477916236) (lf 1140924423) (lf 1140924423)) (node (lf 93694038668630720082395158) (lf 7527091336166825705524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990887) (lf 972886380290555912) (lf 1990887) (lf 1990887)) (lf 3391763)) (node (node (lf 3691175955) (lf 1080962874132037648) (lf 3691175955) (lf 3691175955)) (node (lf 16980091061) (lf 112156629106752) (lf 16980091061) (lf 16980091061)) (node (lf 1080992019110461640) (lf 130856380661870) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 98962489376808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 118756382826504) (lf 14564270279) (lf 14564270279)) (lf 202317723697256) (lf 4496818192)) (node (node (lf 11142328850567594819598) (lf 94564442964012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509764628) (lf 1130511270958104632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577798361) (lf 107214463828020)))) (node (node (node (node (lf 1597575) (lf 107214598307894) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 6715425586424339398702) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 1130533262130511942) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675347516)) (node (node (lf 42332338626565) (lf 131948912312387) (lf 42332338626565) (lf 42332338626565)) (node (lf 35737953558581) (lf 98962489638964) (lf 35737953558581) (lf 35737953558581)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 221203) (lf 112155823800336) (lf 221203) (lf 221203)) (node (lf 175926223028284) (lf 963880277863219272) (lf 175926223028284) (lf 175926223028284)) (node (lf 132507057873069) (lf 9076861061328427384936) (lf 132507057873069) (lf 132507057873069)) (lf 3178861)) (node (node (lf 10920940896786378440712) (lf 109957605818408) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 1130538755930636302) (lf 1679437) (lf 1679437)) (lf 9224480056519836713138) (lf 112161125400616))) (node (node (node (lf 13221568645) (lf 117653516083264) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 9371765740242601426990) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1130538762238869612) (lf 2056395) (lf 2056395)) (lf 2089201)) (node (node (lf 1215980696489771014) (lf 100059182333968) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1007677) (lf 100062001102902) (lf 1007677) (lf 1007677)) (node (lf 7449927719) (lf 118759068303396) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 352291) (lf 138546787385360) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 3162487)) (node (node (lf 11068532857727317475340) (lf 6641611587432091074604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 1130538756467507222) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513980596) (lf 918841537910636588))) (node (node (node (lf 4765048839) (lf 139646432993344) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 95663954755630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 193520556818524) (lf 891809492369981448) (lf 193520556818524) (lf 193520556818524)) (lf 3211529)) (node (node (lf 12013707411) (lf 819750793317302288) (lf 12013707411) (lf 12013707411)) (node (lf 2056371) (lf 1144014369366736950) (lf 2056371) (lf 2056371)) (node (lf 62129454243881) (lf 1044936280431722552) (lf 62129454243881) (lf 62129454243881)) (lf 3457353)) (node (node (lf 810742502000967812) (lf 819750793317302312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 1130480481410842632) (lf 15503909063) (lf 15503909063)) (lf 140203773485231) (lf 3359103)) (node (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 101166881923128) (lf 1728595) (lf 1728595)) (lf 16577781943) (lf 107214061338670))) (node (node (node (lf 79791760605864921497911300) (lf 6443139139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407757334) (lf 9371765743541136310324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 792724803277864972) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 12282159251) (lf 900819985864507408) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 117653516222528) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 1071984266475061352) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 819750800901554310) (lf 900819985864507432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 1130534357481406472) (lf 14564270277) (lf 14564270277)) (lf 1974511) (lf 5637693456)) (node (node (lf 131403519221927) (lf 900814489917128748) (lf 131403519221927) (lf 131403519221927)) (node (lf 12617996332616565440534) (lf 1130533261190987832) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2007225) (lf 98966986031156)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014369366499382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031301390908245950482) (lf 7896017207143898185774) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761931) (lf 138004280311912) (lf 761931) (lf 761931)) (lf 16980549869)) (node (node (lf 9887797121270128132100) (lf 138546787385411) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543159) (lf 963869282746941492) (lf 4362543159) (lf 4362543159)) (node (lf 15906676901) (lf 972885281584218132) (lf 15906676901) (lf 15906676901)) (lf 3408175)) (node (node (lf 1810581) (lf 1135019264605519888) (lf 1810581) (lf 1810581)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (lf 132507057823917) (lf 3244399)) (node (node (lf 3020251147) (lf 112156629106728) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (lf 68727329300565) (lf 13087014952))) (node (node (node (lf 11074183301) (lf 6442999872) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740181) (lf 95663954591790) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321741) (lf 792711608869699592) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 1171595) (lf 138546786926608) (lf 1171595) (lf 1171595)) (node (lf 1007679) (lf 900819987475267638) (lf 1007679) (lf 1007679)) (node (lf 16040927463) (lf 9076861023945032040484) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 1400995) (lf 1144052852273938448) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 131948912312404) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129856897071) (lf 3277175)) (node (node (lf 130304007577771) (lf 783720899605282860) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958087) (lf 1130504672546062372) (lf 1958087) (lf 1958087)) (lf 69826975162455) (lf 107213927219244))) (node (node (node (lf 13355786375) (lf 112155823800387) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 9371909855430677545006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 23623114844) (lf 1071953477465128968) (lf 23623114844) (lf 23623114844)) (lf 3162383)) (node (node (lf 945853788350218387) (lf 963865983540641808) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575925) (lf 918844280247222336) (lf 4362575925) (lf 4362575925)) (node (lf 13282160193960349040712) (lf 891820490170613828) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539277)) (node (node (lf 1368103) (lf 963865983540641832) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 3506559)) (node (node (lf 1433647) (lf 819749696624312364) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 16846094512) (lf 16309215443) (lf 16309215443)) (lf 140204310192311) (lf 95663954616366))) (node (node (node (lf 109960357789828) (lf 138546787287107) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 963869282075672628) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 1044931879969292300) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 14429642887) (lf 1144014369366392848) (lf 14429642887) (lf 14429642887)) (node (lf 4228309039) (lf 139646433132608) (lf 4228309039) (lf 4228309039)) (node (lf 1941613) (lf 7305793459875714990136) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 1135007169977434152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 96766418706444) (lf 14564270217) (lf 14564270217)) (lf 16175177905) (lf 13087014928)) (node (node (lf 131403384938639) (lf 918828888426643500) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 891820483057057819) (lf 119311441748119) (lf 119311441748119)) (lf 1777849) (lf 1135006070465912884))))))
set_option maxRecDepth 524288 in
private def p25472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1210fc6a3043d034e33880d28c7b19bc06940058c7a0012322c6450009191e323800480a301446ff4dc180ae3702321c3250c85362e0328d8a9adb019c6b64d8d898a36322cbc60d0b2d06b609f81ac82f704f40bd4179827a05e20aec13b02b9056e09d815a82b304ec0ac4177827a05da1a0c32506810d1e192834689fb183c27e435d864e0d72116c14104590f8e19583e282af04ec0ab46238c12188a1a1c32506850cfe192833e9abf01946af440b899a102a700c0611c0135660348d589ae30c946b84d3f889234fa6dbc2d505a20a2a1a5c4af063e37a41a5416d896204d46db816c83bb017409e81f502f5075e0eb82cb03b937c62b384de9afb017403c4685895e1a146be8dd69a6b0c1469a428781aa0a1a345c6b50d151b2e0c48e048d0b04d418f86850d9605b46f8834e850f0a1c0814e2180b201ea70fc103001601e228ac1890a2a36de6db84e49abf04f41438d5e9c3b10cc20a4e1b83be02e270cc13d04fe133c0bc417d827a05f40bd827903e5385e37b86e18e9a1b826cfcd9f087203741f14339863a0ce270ac13502d9381609a84b11c09373e064807682ff019409e828702fd354609e827d1aa1192e32586e08cb7196c6e784e29c2715846c7425f80ce097a205c32700ce102c1ae470588c21c743a387049b2b11446ca47198e8e1c6239ec38b0871197e3a2865e8e3f1cf438f46ad8eb21ab41624e1185d60972330c6611bfd37b61318dec9c1f04f46a84e0d806601ea343c6870171382e2ec828e8d9f17642094345864a0d12362c03300f1198605c86610d9d125e362874700ae125a704c03100f1381e018807a9c0b098c0b64e03886610326e2c1df0a8d092e125823f05b5145609a8dc486e713c428a425f89860c9c1b9825e9c0307d46c34689863e09b432c8ded0d121b4225ac4b50a8d37fe25a834c9bfb172423e4dfb8e8e1c142304df9827a05f239bc7450e6d125e3668dc086f3125c1bc4df7826a012c6e2c4bb1b8937d627985309be70c7401383389be30fc4130810286f30c941bc4def83560b6a1bcc04106f137b609a84bd02d90de61bc83449b6b008c6da46898de61a226f5c3ff087137a62728de79b4e1c3201bc32706da00da695c3251a55196625c83f3069d0a463798658851f0a3c16782909bcb00d402f807e8d0f1a1c330c73d0cc1097e201835c84b7097c164825a9bc70d442064d5180d235426f0c4610b8a1c143a387389bbf377454282e91391377617182df05c2275229ac13b0076055a299c53508ca14ca6edc605088e02646ce8511037237663a886978e5a1a5a34dc6c30d35375e25784e49bab06740f64dd3860a0a226e8c46308ca158a3aec1ed0c0e1d726e7c6b50e29373606a80ea82ff133c0bf46b38ec20b1436186b29b970f842064dc984e61d6c355c7430d551cce3a387329b8f04fc0d2801e9b6b01346da4dc584ca05b26e1c01508f9370625e834d863e0d326dfc31f00ae0d3a39ac7210e6936f611082da9b7704f4265847c9b731c0c32a4db78e061c326dac31f069a01dc36587450ca936ce1f38db18e9e1b8e3a186e29a4f18146934037806e0d126d7c47d0c1a164421c4dad85f60c4a325c64b0dee11626d5c2e30c2d36a62208614866f0c7419b4da78e8a1b2a6d2c26512ed185e30286169b47016c03d46158c0a18526d0c60505ce185a6cfc60d0b1a10e26c0c2fb1b01367617485110c35366e1718441089e107e22d831707531bf437f86be874b0e9420f83a89b3310f422a4d97888e14246934083827600d4251824f02b5020604180070101190e02083408c83001432186409b2b116c3158d939a461bd26c8c6f90cef1d0c33b4d8f861a18ca6c6c49909dd052e243814a9b1704f46c54d6d864e35b26c5c27d02f936262c382129b0f04f4262817a9b0b08a416d4d8384420a2a6c0c2e3062d35fe02080ea9afb1d143864d7b81aa040a319c60b0c6535de1928d769af30c9409d8043003d35de1a383cd06891c6e3a2871a9aeb0eec20384389ae71a043874d71894a010c1a146c78de61b1a6b7c11f08711a063a386809adb100c1b7835c9ad7035c16d468384a603aa324c6490d0507ce0f981f105b535a621c82cd024d358e1e08d629acf14dc1034d65893e14c26b1c3bf040d3586305817f0996133c3194d5f899e05f26aec0c7040d356e375845a9ab304f4268817e9aaf18d45854d55890a122c2b74d538e8e1b126a8c4d102f9353e37a86e78eb21b9a349c74d0d251bae3a586f68dd31bfc375464d8c9a1ba26a6c4490771347e36287470e1d1c5e2308d1f0e2d352e0388c489a9313cc29747578eae15aa6a3c6a70e861d3a3abc7570eb21c92395c56b0c9f193c3954d4585aa082a6a1c13f02820b6a6a0c1a303b134fe30482f30a56188a69ecd2f062519ae35f80cb0ca319443354d3b84761ae4352c74d0d4934e6194832b087134de1ec83f89a4b34942b74d35844234ce0d182eb05b534c607081109a5f1d2c35c4d2d84260762515c2fb05f228aa695c4a106891c0e3a286848d831d8418986538ca61b0231fc63f0e0611823aec62b0eba1a8639686a09a5307b4392869d8eb21a72693c56b0c363496393874b8e9a1d2a691c7590ead3486230870d1a3f1d14381445f862e0c6e3ab87590d6d0c6618d82af0631117622f841b08b9347614f82f90631) (q (ReplayFast.packedGroup 6 0xeae0bd8d351bf10d367198c7306ca09e613c8d1282b700fc251825302b507160e28cfc84f30efc04d425f895e0d94012848704bd07ce27c81ac838b026c0fb857882970d9405cc3bf1a25026e05c809b192d02e605c8d86813707cc68b814b197e121c1d58e41190a3464255809b1c6631cc72a81578042011c6e7414b875634640f98d170956026c0a582910e26055c6cf8d0e837b042c683417d81aa093407541579a2a12941a6414b9c6631cc72980b919620eac7198c731c823214010809b00ee032472740b9875638cc6398e41190a00840f98d17013630dc02480b9197e052c03b8105021205f40648ca31a0e325c67e803f02b6055c0e282ad025a11fc0de826105b605b413c8cce831b12940c6465b849e056a1a6c377031b010c1a2414b8caa197c6d387031c6631cc02483ab1c82321404d8d190296325c0288087019206346898ccf1cb2134470d817a829719546d383ab1a3207cc68b84ab07820d3468940b983e6345c68c809b0756121c2558e3318e6390464280b91a26139418f813300920084387870d0e261a046d3829102960d3c03b80f10122190212fc65b00ed02e67198c731c82321412f81f31a2e121c7198c7300920eac7208c8500423464255809b00ee195c32a82910d02197c389814b09c606bc67e85650782325c04380b9075f077c10843ab875e0eac65843af9c8232140f98d171c6631cc1b28d131a2a395c68c8d6d09a20f046678c970096079404386871b710eae1af81f31a2e38cc63983651a2634541b38d0f186e0414651864308320eac1d783fc9cb307cc68b8d191c6631cc0348063199e36e464b43fd87fa10e272bce3318e6097e064825e9cab0a4438984e49ca701240238cb11c9f04a464b4e419c6631cc08d8ca3021634542ff8d069b7307943854d87825232c2695c0411a5535e61e384389aa31264330c24d02b512de2488336831b12dc01080c9031909261b1834c83e717ec68a41cd84420a320c6c1e500ee36e40b5409b9a3238cc639809b039a345c0c681f3190a00ec720418d800e002c0048cfd0492343c2c2818c849338cc6398d791c8106361af8e3318e60d8c6898d15098618042778d070932063465f41f399fa073468b80071c6631cc0f9824884bf0f0464b41f39c6631cc7008d87192e077c0238087019219846898e3318e607cc65881091c9d07ce12f8d14839b001c7198c730316064c0c88ccf1a0e33f465f8043007e00ec6878ca3190a0d9c0e68d13009a07cc658827d02ee077c0fa8c97010e032433041f39c66041463941cd9c6631cc0c98d070316333c6a881051961026e68c81cd190a026c719807518e5026e7198c730136345c0f98e41997e063472741f39c6631cc61b849902b605f465881f30493333c0c38e4e83e70194720417d9c6631cc08481051a0e0934651409b9c6631cc0388021186e062c0c98191199e341c67e8cbf02fa01a403280611a2632c464b8105010e014465186cd049a19740ab81af013505f60e2817d08c6056c0ac823d037a07cc16d827b02ed07160e2824902ad3946268817a839b38cc63981cd197e06440c68d171c9f341c726c6011a2907367198c731c9e341c0e68ccf03163932727ce3318e6064c726ccfd1a2e071c72241cd986e33f40e681c702b214d42318465047a05f40f9801102f206b413d82da839b09240e64e4b86c201546ed4dd78946056a6b9c02f06c205346b98dd69c6b38d43874e4988c60562723c2eb1a81391624c81588d931b24324814c9c8700d46f441cd839a055a720c4c5093237e40bd815b1a6a056271fc4a502b138f60e381589c7706bc0e38cbf030a052a71cc35f010138de131816c9c6b1a040a64e339a2a32f61bf808087670ecc1ea41f999fa07e42bc470b8962062c0b541ff83fe1c2a652ccbd194938c6183828c9c5f116433886f69c5b0edc1a34e2b899e05ea714c11b04b51c462e386ed0e21389e0d5847c9c4b1c3c26f4e2389f2381604481ac9bff347c26f4ded86120b6a2bcc579042537a602d80788d97014c36545918b220f8a6edc4af069a12146f44d9f890a13926cec48309c9365e24683388e2b198c38a4d61860e04ba65ec3f319791d6611180de8e9b017403e47218e4232d238fc05d0e3d1d1e38684de8e8b0e3c0464743890a138a39fc4c906b91cb66e086d30d1605aa390ccb9031232ca38fc1f70e17132c0bd47098e3e151a383c4d106b91bfe69c8d9e8dfb18146cb451589621452379c2e91bb51bc609e8d60850f0194143468980ae1a2232cc31f0cb11bbe02b8dec829704cc0a546c38c0a367230ec6050c39053e099814e829b04cc0a64335863a0cd20b7c13502dd0d3e18f834e82d704d40b546278c0e189a314c6070c51186630286188c37181430d462b8c0e18aa069c6c301a519f6361867c8cdb1b0c33646a38dfe1a8a36ec6ff0df91ad637f86dc8cf71bfc33d46478d6a191a331c6b50cc5191637986448da31bcc36846db8e5a1b6a36bc72d0dad1a3e396868e8cd31cb433446d58e861b52353c7430d4d1a363a1868c8ce31d34338466f8e9a19ba31ec74d0c791b663a686d888571d6421546a98eb21aa2376c7210e7d087e3a3821e8cbb1d1c32e40058e8a0012230c70b08c11ac638484608d5f1c1c230442b8dda10aa351c6f1085519c6377842a858b1ac4162466f8d5e) (ReplayFast.packedGroup 6 0x34962848d25196314246584e4796aa2c34171863b1c8e13fc7438ea10c35391e5868e9d1d5226c415483190d721d2c7238ea69d63023c07481269c8f2c3415483190d7619dc35e868f0cd201c41758ead15ae3abc0b08e4714c93abe0ca81431d56096a756c22104b23aae07081149d530b8c7488ea18eaa194c18c82a913613a7658682e305562b5c68e86b90e963a442ff85ed1d4213fc74e4ea1961a2b5c68e86b90d7619dc35e868f0cd21d2c7508ea794221a9c1e98b349d4b14dc0f4433b8676129a750c2951d420bac4d8807115ae391c5328161032a050c12e80e1021a03b407a8e811699391e1068e471d47023c0674ea185d60b5411e8e9f8b0e075274ece870c353a6e15483189d3311f42e6817305153a5e16a81da9d2b166c6fd4e9383ae076c0d182129d23166474386188baf09540a181b68b9b17342eb847c9d1f02640dc4e8d8286085c12b4e8b8d3a1ada744c11b04a915262a4854d08f938c61108e309d0f11145a14e8585d608340a981a303a93a0e04c8e1c9d030d44209454b8a96153c23e4e65853e0c4272bc303075d36563038d949c9b12c47324df185c639326b9c4911ae5376e1b08dda9b9f12846e7468386061a0a6dcc44f1a6d1a1e2558df08cb3120c72b4249809a092212fc19104bd18f60258db881a7045c0694571822e18f210fc139043d06f618081bc896f00bc25b44c7898e15c2043c4450d0d00b601680868c3b0ba430e405580aa19626d0cd3d1b4139ce2508e729c7f010c71f470780d21c1a73fc60905ea188c292851908720f7c23e4e7d824e34ac6cb4e7b887e116a0dec453037939e617083109b9f0cfc2258dce9cef0c2c063812e9ceb114422c4b89971210e26b0c1011ac1364e691862b0c4e109c13586ac95bf11646c98628838b0bac0e2825693cf2b7c04c89e69bfb173c6fe4277861e04ba13ac277057209d2739c041068d37c62408df09ce300bc24883389af7016c6bd4c87990e32240c18c3e8e5b015c3964dc3802e370a396c4bd0e5938b624e803d1c5939be24283368ae313cc31685710ac539b62318d869cd7356c30d4e698076127c0e881589ccf12642c284ee9ccb12040c584e29ca301a47284e63836a398634b86bc9cbf124c2774e5d8ba2103212fc04d04bd0d3e026834e9cb713cc6dd4e59864a0c9c1c14e57895a139272ac56709c1394e200828c9c9f0c9c1e54e4d88821952720c5d902021042355c2f904de0c5435586ba9c7704fc09e82009c6703e407f801e8b6b06a410345ad8b5a16d423e4e1d80e2033a70dc44f08a22c1a6fac45d0196374e33687009b9f128469583451b8302a409341bb886610420dbc1bb056606da6dac0b10795367e70e83ca9b2f0e2c1dc4d878ae637d26b3c3d907d535461708c449a8f0d641e542098ac2081610482d10409346e2e88e128d8710fc6ad86c29a330c6c3144d178d3a079a68ac4cf02f1344e0ce86f29a1f0f8406f4d0780c205da67ec40b0e0e0a2a61bcc370e9d333e1c9808c997f023c0d947498e92186a06bc0d701d532c6223861a8d2b02c46b3429985ca086414c814504721a540dd4ca981320e9a651c3a7084a115264bc5410c4d1d260ce87490ea21a7434b864f03d206d40c28568990b128c24f862298e714dc627c349079531160ce81b88c3b1444223861c8d4f111c36146958d4e1a52621c0e107d130de37183ea8eaf05c46e9470b8c8a1ac228bc51f0a2e11f2374c2fd0c511b4e1518dac8d0f0b9c2d0861882af055c1fc42c5869a15ac21282c50e4d1a0e2a0862a8d03088412c465f9a5e186232dc49d0689195e69e86188477066c11d46558626163e697861a8297052c1d041ff85ce07fc30c4497899605e21d9c183198909c60b08270875f15041a643798dba11521a6c7570c550b1636c83a68477050c0e941ff9a8e08ea0fcc25d038b0b540ea41bd8b8618a20abc6e90ebd052e35a875281371d4436d83a680a703b42dc828c80930124029805700aa310a029c049189e014c62240498092012c0268ca8804300840fc809a817307b435082c4813b15d4277408787ca365a011c06103fd00867198c73038a333c01180210306021c01f8cbe804302747198c73192e011c0108d0f004e02e403b86551b4e0714667809b077e163a05ccc971c6631cc0648c850236008a04ec0211a1e026c7198c7306c602e2010c021190a345404d8cfd0af60eca043c023038a333c7198c730306061c0c58cbf1a0e354468b4021837a345c011804102ae07146678e3318e6062c64b80c9010e0084023809b06820e5c04e8657029601da04ece3318e6008432e809c82af07146678e3318e606f468b84b1192e062c1af81570caa1c0c0238e1505221c4c1bc834d1a0d0de60e28ccf096238cc639818b004601041318cb109ca03542438483197e1a0c68d434d838a333c7198c73192e06f468b84b10316055c1488713069a13920dec02306f23452011ce3318e6328c01181bc84f300ec0ac4023994634547268d1719fa38cc6398023038a333c64b8047013609e40648c850af60ecc6878367090a125c1b78d131b821b3436986810d1638ec1d7870a892f026c1ea83bf072e344c24b833687670ddc1d9434d88fe121c2418cbf1a36010c32d42799c9a345c7198c73038a333c0c5834d096236d413c458f9b82344a2bcc58f0459))) (q (q (ReplayFast.packedGroup 6 0x3a2c30585d302fe0b8c76583170d721d2c6588f170896396417682571c7e3bec16d8465093e06b41c780a30771396630585c90ba23c626fec3e30871173e766862f0bc617a42f582130b9d1bc605f801e82ff05fc378806104ed173e76685d305d60b8c76583170d721d2c2dc85d11d1632c43058d4305c6174c76583170d721d2c2e485cf02f23c5c77381c503b205440a981a71bfa370c03c8e589dcf182c27f85290a3a3c1a745c2e31d960c5c35b86a9169229845698ef501ea09d40b089ac8c630c243194617882e3a0219dc287047e035c723860b0a6e18b431886170676084474583cd1d8d3a2e7458f1502be360a19dc5b309da180c20b82e305d6054c785825704b608840708ecb062e1ae435d874b0cee32c419d8eec8c2f391c06b823f050e18c4316853705c63b9c1088f111d960c5c35e864f1e2a185c26a8569092e142c4df89df053a253230bc2e31d960c5c35c874b0c2e182c30184171d8e112c78d82ed1df53c6e1128f1984460f8c39e4f159d16057c77e4ec785c63b1c3aa86531b0226fc7548a4e9d17283453082fb033a360474581e89dcf18c4316853705c6182c7858f111d960c5c35c86bd0e96193c6588ee709aa15a427f8f149e2f2b0c527829d133d3c5610983cd1e123b02773c2e30c163c2c76583170d721d2c78a860304263b9a776c2e31dda2b0c78480f502213b9e77382eb1e0a07140e984f3015a14b2773c2e31d960c5c35c874b19623b9c1e68f089dcf125c175860b19ae33746608f171e3214b40e181d108963b9c16d4f1997aa0b8c76583170d6e181476081d903360dfc3568c5304d6062c4bd4f1789e6069c0ec8ec09e2b32c42cc86191e2711141e68b229e230884146828b1e1f132c032817a9e170bac29b8a6105f6360435b869d1e16084c24b8efc9e1b166430c8445167d3c2e110828b02be07a40cd82da867714a419d4f09853e2b0a77eca6115a626b414ec161053a3302143cefd1c8e035c11f82871c253c1e30d8dfd087634e2143c5e31b1e3bbc18680c71cee08541434f0585aa0b2c12b4e4f817a007a194c3291c9d0a1e103820505aa0b2c143825887630ec41c14f039dbe0b541658efa8c2f166430b4f01844a165a30bc6170c32142c77fc44514093bf62b08e469df7095c12c803f02b13be62228d268cf7044433d86be9def0a7c4ef4ef5853e2b4a44ac895113211f2779c50b13fd3bc65988ea914190dde1bb83b89ddf15841868ecd0346031c73b8d5f0415363e2e88d8e9ddb2d246588b2a89fb0e4427e4eeb8446007a772c44b1dc93ba60d182eb089602b469981db1dcf090c0934ee58aae1574186860b1a723b8e1758d331a86089423e4ee18896049a2eece6904b9176e2ee85da8ca3194435f423f9c8e035c31b823e9dbf080c76d8206871f0e341c781ac9c4f350c71382da9dbb00ec7224ecb85f63b2a76dc0611bf13b664a68ea9133d3b460e8825c9d970be45184ec5844a0b6a761ce9704b91d2603286f08e5f34e46e340518e1a369c028466d8032040a11fc23f0cda2c244f782e90a160aac4c58ab71d7228fc17f85ed061e2be431984450a6e1d22336c23f0e5e19b275ac0ed025d1cbe27f82eb0556262c55b80711d7228fc10982ff02c217b4187872f089602b43198127092e03a462580791bd23ace02c82768e5f2c2457786330a6e15ac37e872505661a740f4466d847e2c24155898b156e01c43368213147e058476285091d862bba336c60b061a19b47598aee8cdb068c186898b00e22c24175883d1082182c22385091a66090411e81db011e033c332866d0db21cbc1d283a70ade15ac196838509aa14dc25384fd1d693b1662e8cc71d7f01740bb423f9d8a13fc171829505560c6435b86b90d3a1d2c30d84450bda2cfc11f8e1305c63b2c7688a04847f13fc171829506321ae43a5861b087617b42228e1305d61adc34e82ab0c163b5c05681271596269452b823f061e0be40b082db1d7e18ca76bc4ff0c3611142238b229dab0bac093823f1a653b4e04581ac9d8b0a541558ec51d723b3c17183190d721d2c1e68ec69da3295c565830f05f606740b08ea50c653b3e14a83190d6e1a7450689ad15a6298417c819d02c207a42f685371d9b0c3c3194ecb934a2534764c4450a16186a763ccb113fe142c30d844516453b1615582951d72084c7608ec385d6112c0568127049a075a760c3190d7a1a3c3348ec1133e2b0c527807102c206540a18ea39d46075a760c3190d7a1a3c35c874b05d60b8c2238cb10c3226b45698a610b3201c40b081950286075c0ea82d50236097275fc537033607a2759c1a305d602b4699823d03b5035e06b8e468bb7176c23e40d7954e2a0406b8ebf144213fc54082e31d66360275fc4ff154e0b8c70985d314e20be418b8eb38d721d2c7594eb59bfa384a06bc63701ad3a3e2888e8e81af2a0455280d714420b8c75a8d8081af2a0455282e301ae3afc55289d10a162a041718eb281af3b0454781a3061a182c22582f1015a0b6c0ed8127007e035a760c2e319623afe3aa8653062e0be45388ebd8ba6384a75dc2f91a793ae62f68e129d6f14dc2b54eb58d721d2c65883cd151d076617880ad03b13ace30d8445152d391e7238aa89d530b8c35386f30eaa0aec753c653062d3a8618382da9d3b1a5c6a84e87852a0c6271ec03b1c79) (ReplayFast.packedGroup 6 0x2f640c98be080c3018463e4f1587160f2a789c43707953abe02e8eae9dd3064c6484c89989632240648c769dcf2f645e0818716c53b96175825b04b205447754ed780b60162760c16105423302757c2eb0d8a382403c815104aa0b540e94ead8556332a628c071147e2adc0b085ff18a13aae1e880809d4700044c54679819a19a433c4e9185b610dc0464e8984860b6a742c0710e8d387e0a8825a9afb0bac6be81511e71332e0bb8d0718fb01940974c4d81fa2b3607b82eb1136371c00f82db014210dc094808c91370bac0a880e904a91d1e0b082a118991ce611085d30515121e05384868e6301cc572470580b6040a33ac0c70401169e37086748aaf016c70f44db8016040a26bc1730405121e175811b01423bac12a419798fa31640648c8e8003000426d85570e0a298c17d89af05520c6435b86bd0d3a1a3c1098a63135e01c45a8889f113608bc1558f1f032a065c26b84870c7605fc2f685f7199a3b3466585890a6e169c0f48731034218fa382c4db135e0aa418c86bb0cee01c435ace7701da044a32ec6a90ce5155e26d89af0552000418c80710d6a1ce426d88a1113a3cb456a82f90d7619dc35e86690d6e1aa415480711e422d541868d331cb2085c32e8e89019a02c413b80ed04e616e4766830d0aad197607080e9021a391c32e46b5935e0aa41098c530e0a3c7c75f8cc08c633a9c3aa44db8e8e136c31880011d7218ea26dc6310d6a1d5432984db06311ad631886b509b73cdc26d8d351e5a182c45146b5800208bc14380810c620b8c18c86bb0cee1ad40388b650c760f54175830d1a863ba477385291dca3b3240ac32d07d11f6e22986828c6318c43a3c0010e73189431d465d81da09da318c22f050e020400082130cba3cdc15489b1132e174c039863118b20f0c6b084188cbb0004109865d05561c161108bd90c760c242e98633051a0a2c26580fd0755197600083190d7619dc35c874b045e0a1c040821305c618147658f410cba066c35a807116c219bc31d85fd0bda05fc62d8c61189609ac56984dd157d1ad61758f15132e3a2c0398eaa8cbb000410983190d721d2c171865d1dae3b0232ec2eb1d1602b412681d28b83147c74244db85521e7a000c001096b08341a1c1a3043f0c2c35a41e1814e074a029c0ef01c615c2000c001135e0aa40388a6305f60c6435b86bd0d76348c34786770c6e2d540b18221060e0aac0298b4b02cb1764080828c80a7114c31480530225058e4d78a631e3e2b540de83d1169602047a58c4d1d5e17d479e409f82860652000c001013e058c1558165010201c41548f4282cb0aac17582e305fa0c5c35d86770d7a1a3c35c874b04423c4c12b82590286038403882a9032a04340af80ed060e0a2202cc059025d058e04f800102c618dc532416385d60bec17183170d721aec33b82a90e960aac03886371d223ab204fc00104420b8c175879f0f36258417d83170d721d2c18382ab134a111430c859904ae09640a880e70de204bc07e811b003e371c667400185c615941758ecb1e6e0c4435b86b90d7a1aec691874b0cd21a3c36b867706863d147a3807107a2020400087db0fbe28c452381bd14b63d2c0b28115022603841368e8b14ae189c5278445065e186c30c8369091213c42cd870509690006038874b0c0a0bac0d7822f0b82204440a8abf0e8e2b347a581631d46136c06680cf03ca02cc0f0862b0c4e106c213861b0c3219bc2c485c70e72197410f8dfb0002141404f4ea38bfa17fc638474788a618a408a811301c20fcc7458ac3088e186c067839f06d117060b081950286161c2be8ea28b7b16f42e0863f0e8d3d360328d9e9e9717fc79e8c509e8f0f440408f47132d3d2600381769e8f01cc2ff8d8918b13d1679b8f4500e20f440408f429d5f05847574f138b3218642238f129e8b3cdc1e88081132e01cc7a1cd8918a53cf668a8d5902ee01942094343845e0a1c0408ecb05c63cdc18886bd0d1e362479e80710c6e299456b8b1d02c2065c6258d5902f205dc1e78c5708c6001c1a1836118a93d060408c531e7f01c403989969e7b18dc4d84f2d84423c2c69a860d1e593cee17c8e649e7300cc12a4f3785520a7c4bd4f1f9e3e2b5279ac2e30c313cce2ef86328383070416d46b58aa6357234cc6b50d313cc66dd82009e5f15042b54f2d844234d4182860f1d3118be31781b28aaf15742ab8ee29e570acc18b4f29811e0264093844b16653c9e29181d69e330e2c1dc83cd031935466a882e10d263c620d5c1ab09f93c960a182569e470c342ae8203099e3b320bfc30f092e05fc7664f218c1618245aa4f1f935e05845314f1d865e0e9278dc42d08660ee278cc6b9062d3c5e0a08eea9e2b26b4658899e9e23183c0d382da9e170bac0a985b304ad1ad619786b507493c1e6c981e89ddb19440664cbf85da1814349866f1d1e085c65f8b309dc3142c0ce81b49d1702b47704e8982a616cc12d4cbf84aa112c0a18cbf024d1bc606286f09cb3088c6994e4f89da16cc3014e478186393a664ca3f1316084c0b08cc89b8303a46e04d17854205846458d07198118be0a1825483830bac0e08e888aff076c2bf81d28b9f0bac28f815303b5119617d8d81033a345c35b433b81ce03a400f428781ae18dc72340d7850e08fc06b8e470676173c1088ecd0b7218bc2e885e30ba6)) (q (ReplayFast.packedGroup 6 0xb3c1768329079e219459184450c3216647464c51879e2bba3dece6d05da00043df87bd14220c0c6288221060e27bc6ec8d8104b2281435b80e901ce348c3738f390de203b407e8101003e281c1c9845307b231ce1fb8c730c5509e6350827904a93146736800114220c0c3de87bf13be27bc6ec8d810d6e348c0de8a07079e3a8400089ef1b021aec33b8ef70f7a1efc62880e101d2039c79c80ed021a01cc1e889f698a300044f78d810d6e1aa477b89df05da096410b8ed10162083c6284ed1800204bc076826f02c23b62750c2ed059e3a3612c80e901ce1bc4168812b0236333c00f83591d1a16e42f58627081e14dc2198d469d1b15dc6cf4e6d94c600044df8a3f1d520f3c52746a184aa128c12c469f85c21a7c35086930d7a3a3c7848e789c530c1c6a44b83879e2cd2290c2e1033a050c0da84ff1dc23c6477841b38d260bb429081b31706050c7144e6580ce040a70cc44307a22c6c039832f019e199436c86e1074610a41f3462f85da023c08d862e9bb316644f78a0f05c6360435c874b1dfe18626dac2211d4135f63f087dd05da046c05480a304b20b3c1108a31037a296c719812e8a431a4c290866e8cbf1874222865e9a93095c16d8143033606d2699c74b0c36111452b4d1784ae127c77d4ccb9d1a06d265cc071135d32ce1c782da98a3277c68b894c8f3f13cc73685628e5f127c6a4468d86061a74783461d85fa0c5a2d6cecb1cca28c20b3c16902ce1c2a290c2171e4a06ca243c07102190ece2e9828c858b0c0c2a081ec848f0ba430e8dd91d1d090e17f830315ad09060c78cc4847b28c453281bd14b63ce43788ccf1c6508ee36c8669074e032c1c28db483970c0c2a082c48383383c1e5400183820a54000860905d608ec226823d03460c2c16d8e591a863b5412080a70142188c18c85270a36072c35e866904861e7c7718e471afa007a121c08f1c3908f600082430002121c29585210a4e13fc11d844d03820a5430482eb0b620aac31a85fd0bfe0c6435e864f0d1a08f41d98247024e03a41a38059032235641c183d4848f121c27f80010a4208ec2d8863503820a5418c86bd0c9e0ecc304844d0d1a08f41758d430cd217f415580a70b5a088c12343b392c226b479789b0848f091c0c8817902ee11c40328f388323064465c83b318b51a3617582cf05a216b40e9824d024d16b6175811b1da1121e000844d05d616c431141919996062c0c88cb2848f023c03680ce848b03f407b872e84770704000860905d6210441e823b034611341858e591a663b542d88225014e188c72385270a36072c7988206847700041218a3f13160704000829505d616c431c82ab1a7e2c2455b844d00e22bbc17f81610c4618d427f8b0d0a8215ac1a687250e4e1ca4212841b0d3a1b6434683a703d20654047823a8383000412281c1048e0bac2d8844d0c46072412d80e9000218241758d430346396469982250b62188c293851b039634e423e8e47199e157c00f825382ea082a123c00104860702122c00103820c2c121c6390425070612980010c120bac6288d331a8611341218247048a049c69c8609089a070428d81a303c2396472384870b5a35f60ba820098a30c2c129cc510002182422682430c3e0706175825303820b5412281d484a70bac0eb8253024d090e226860905d6188c70c82d504863b6c12d424385d6090c6be4e1985d60b6c0e1825698a30c1c00082eb089a0c3c70c85b10c4613fc628898b12c225ec4d889ad1a3a3ae62a0872b8e561af2628c2eb059e386400085b1089a188c12b81d109fe04b475c8ee502f23afc62884c51e6e30fc63c8efd8192314a772cec11e6e3bf418c8c8b19821af40f2872a9d833b0455b4eb9947e3cdc0388eaf98a602041bf8cd49c3318e40004d7d83a2049a566c071189901666f4805900f108f6175823d1599332e62481851895311e0768e7683c30bac0a881e08757132c2b14061802205da000c0610616000213dc0a101190006030830f00c200046238ccb04f6356455b8b0d1316386424b8d0702ee3afc03280710755332e6238001161a0184728898b059e35f40388307025a04ac55b84971a2a0eae1d58d9f160131464c58eaf00e20c1c62982a1156d311e000806119960c1c623821313160f440408c509d0b03840864ccb988e000451f80610426262c1838ab71d563a12623c00100c20c1c55b8a3f131601c4626808107a218ea33ac3df0b9616ac78044fd8a2e13f423e43ab8b8603d4623406180c219d466583ab199601840d1821f0c75332e33a806103ea07dc77282771abe3b3233ac061034619d40308ccb1d723b927a3c5ed1d993b96030820d0c75332e0308ee519953d16063820a9dcb0004030820d0c7620f442085610c1639640d1820b1d9a030c05e8e470bc603a47724edb8236074a1d5c1a30c163c8c69a83ab1db6019413b4f4380ca39da7a0c3c908253ace11082889997068c33a406180c23ab46654ea3882a10b40934ccb800236240308a3f1d460aac55b80711995016e02d8eb29daf01c476b8c4c99970584626808106fe330a626c16118952b360e182da80c300046268ccb00c2088441e884102f6133c566828c989b00047a08ab704420a2441e884118993d060008a3f1b123b044c54f398de204ba790c1271dd310bc1e54c3f987e3ba46454c7d96c6) (ReplayFast.packedGroup 6 0x17b410782430c4e023c04c812701c203a43798ab715ae2b4c75c84648de7090c37984650d7619dc08a46f393162c345848aef01de150428c8f3d1992158c62684c91bd2104a313c0d705de11342d8862309fe000404a820f0436354455b898b0c4e058461e8ebf18ed189e08d8e6904ba0b3c4c58ead1dae382462645ad89fe28444f78a0d0ad33ae418c421b81ae18d404a82ab14ca28c404a8295000226fc51f82e105fa0c4435e864f0d6e348c06b844d05de083c4b085b100e2188c2ff85ed0c7213fc0de8a6114b6086c1a88de3082610cc0948eb70795035e04a82ab01ad016e02d807a82c7112c1768dc081af058c0bf830f00020bb410780d7141e298c4d78f1f15aa01c476b8c4b0d8a38247948c7681af000404a820f02c605fc3128295045e181411f80810ad2035c1718ecb06221adc35c86930b5a067479f8c4b16c21ab42f685fd0c6e318462d8ecf04d63b840c2897a8b5b02044ef894d1e7e313206bc0d7156d15a614a89bf147e258452382e91d960c4435e864f0c6e3d1c53085370a1613742b441638002025414a8627048618ec2ff86f30b5a2d5458589af05c20c4403886b70d7a1aec691868f0cee058a2d6c0010b5a262c1e78ed88b5b000410780710b591bce1218295141e28444f789df129a0b8c188807102c21adc69181bd07a2281c0408f4a8d471b1470481268c4f000404a820f12c201c42ebc63b0bfe16b61e8821b8102316206bcacd1315025604a863501ad06ce1f0843882873bdc4f740d7812a0bb422685b10c4600042eb80d70b5a067404a82ed089a16c431184ff000218e4108824302862c3456b82e108ca0a7c35b86b917ae2f543498ccb0d59050e0ce809505da11342d8862309fe000431c82110c12181c0d9814305c2119435b86b91a461a4c6a482170cde109c5ea86831de9050e17686091a8611342d886231612210455b8143024e03bc07480e70de23ce47198ccf05aa345a0a1c54109fe023c08d825b028606dc34987270ad506ce0ce809505da11342d8862309fe18e41678257028606cc1708e6308c906ce17682cf04b2038404a844d0002188c27f821116122adc57c854104362bbc1e6856b0e621c9439387291a461a4c33b86270366099c087469f8a821a3435b45ad81ae0254176844d0b62188c000863913de16b42ebc2211a2d16b65088a0d0a8213fc4ef872b1a39035e04a82ed089a16c431184ff000218244df8a65147e0bf417084650d721a4c06b823d844238a206bc001147e29944df82e1012a18e4226860905fa119435e86690d721a4c10880d7149e0e2c21c86bb0cee1adc69187e10fba0bb42d8862309fe28c414f81bd14b60f840d98d4905aa16b409380e9047916b63f087dd01521bc46be41b385da0b3c09682590366322c0708c790a43032408a446585c20c5a10dc0990a1a110c0e541b385da023c08d85d681af026470e8960812b000404a81b30436084406b8a0f1616067417d82e1062e1adc34e830f08ca174c39c863302be3a92232c17f15aa0a7c78f8cc081af025418781b30002084410d860b05da16b40ce86f30a42035c11085d302ca0a3416d86330d3e0e3c711844b0dfe345c23240d7812a05fc0d9821b0b5a000410885210a160ba4312822f0d46186c2228af91596035c6c0829f162a1af466080730cd2193c06681e50ad51a8e3aa86531b023b044c5469f9d8e2bba290c5ad0002067437982e90c4a0bb41178b091662035c6c082fb08961ae4349874b1e1a1a7c77a82210c5e148412b469f963201cc1748bd518a632fc02d80e900f516b6000862505da08bc50689ef05c6035c6c089f70d721af435d80730e9619a433b80cf019a32c404780b113fe09dc22580ed024e0384087446588960bb478c83cd1cfa095a10dc001137e298c0d98a610a160ba404a830f147e086c2d685d30c66295c29b8ef8843700044df82e91a661ae20d9c637012b025431d41678276050412b40959cda02545aa800106062c2c50782e1062e1ae434986b70dce348c35f8607033a059c56a8221060e05943178b411696114c1ec862b0c5214dc2dc828d01da04a41fb83cf06922ccc1e580990886161c1c28b7f0d45059e1818b0b0c0e0a7c0b383cf1665059e0008b0b141e0b8418b86b9033a02640d985991c322d0204ace6d0f7a06743798b831cda1ef40ce86f3012a0ba4110816505da3a8412c80e901ce086c06280bf079e059a10dc307025e03b407e83cf06062bbc5958b2302ce360422983d907261adc69186e718e505961838164812b39b43de8dd90129059e4328869003d03be57c8b0108a6170c0de83d901ea055a04ac19d0de60ba47508e8d18a202c41e78303033a1bcc174860515de218c4338b230d3e3604232829f088a07b435c81b30a861d2c04880950c32167c2cd816701c60f6c077821b0ae13146181819d0de60ba430282ed025e31440768d810d6e1ae435d86a90d1a1d2c33b8543079e218c4338b23053e11140d98619012202542cf859b1a62085c13786ad022e059a698cd3104b13a862cc8c511b021ae43a58ea09bb339b46ec87bc9da334e422588689bb306743798dd91d1a0ba476886b7079e18745774ed19a4606f41e78b2a9d43186422283cf164537660ce86f305d20c0c3028c511b021adc35c8d230e96376429b868d1d1b0f3c5614dd9825a)))) (q (q (ReplayFast.packedGroup 6 0x2c9a6f7c127003e10b406f4de988660f2a64eccad18b2041464e4dd98dba11726ebc2e105c623426e4c07306d1325677683189903113c1fa4c45992a319c0648c808cdb26ec1748a428023004433646278c4e31125b0c30b16c10a0e141812e8d2306740f446278c4e1a42565c08712490a0e14182da8b272b2c55342838506036c2c9822c9b8305144c54daf885a378a6c9cd2f1b59283e274838289b70bc4745419f89b6283a048c19f012206e22b0c30b0ac135f601f81d29abb0b7c17089d09a93040473b4d33999216da035c0ff06b201aa698c2df062d332e171861a9993172c1ef840c997f172c2ea851699730f8406f82d70871322e2668dae991303946b341d98a460762639c009003203aa630c10b1acd2cce20b83d4941b029c09342318d2619bc11881b4850f0a1c5998a0f0a1a2d42143c2870a123bca143c2871419314617982da989b127c2964b838ba618ca0f5c1eb051d09ce14d827296ff11f42ed855b0c652d862ae85610d6d2cc62ca83e1045908e60708238959b0bf436045978bd6165a355c2190d55165e2fa85968d570a5c35541ff8b42111407281fe95970a5c56a4a1185ce32c20f5c0b103d527fe1e1812e937f118c2b141ef81ea07ba453c08f0afd07ae0af81ea90d30be417e8ad68cd719ac18c48638a6e082a40bc3091e6518be261847c8c4f348c34141fd810e2d0a045c1fd011517760af81e88ac31aa4356819b1cee031c076820102be09ba0f7c3010b8637240de41eb83de0aec0f5410d9cee357c086455d85f20c5226dc0871409134e01d8dd6847f0d5c26940ef85c206d206bcc791dfa322a04ac54f09b602ba000c0d7012a000440b821501de16c4155862e81df035c31a80950c120bbc1858d43089a000440b85dd024e039c07485610b62148410a8e77047e016469c819b05aa06a42ae86571c66019412685fd01de08140c88c89063214dc4a689b112f61adc170860705fa364a2eec2ef089a16c431182150616189c08d85dc82eb05d409348178c72035a3dfc3cb0e530d441ea465f85c206e227ac4f50795195e1778d170c45175e12c803f04ad158669c8e4684f3046c13c454f8022001c057452f87160f341a28d4c8a433cdc2a78ab68383070410541f5860a09f40fa812e850f144459842478c76086e0638e770ac2384c78a83cd0815035e06b80010b0e08520f9c1a901461d120a1c6bb0cee044a086c0c70285035e08680950bda384c06b810d1972175a06bc10d000208bc12380d703e6086c3128ea90c763cfc03883d3133d091e08685ed012a384c2eb810c8287154c102410d812a0004176810d04420c143928143113a2284393862e8287043404a830504420bb400081430c5e1664297860b05b6066c14387bf048e3b42143c2210c5e0a1c290462f850e0884134830505da096407480e7023615742348efa8abb007c72381a91d2114be14382e30b32197c110852185da0c143928726850f0c1409e8e3b02523aca0a1c10d012a00041108269107a210417683050e4a1c9c12c825701d2039c723801f0352050a134c0fd0ead050e18282db0402262c722817100f231f2086c0950a4218ec2b080950a42043416a863b1e46218c76f410d82862c2c56a82f90002283c14f8e790d7619dc35c869317aa2f645eb82e11142227443182ed012a0b6c0cd81a90cde18bc63c8f2901c203a40738e47003e322c0648c53021a01741348cc08287218c04a8143050e158416a8d5d01290a1e290863a8287148443182ed012a000411787250cae050c12c8257023e046c395863b0c4a0a1c0c68d9707a9050e000809505da1c942cc852f0286205c16d819b048e18ec76888690aba16cc2d5872890d3178c766481797b22f8c2858ef48caf2adc4f78b090a160bb440b8d170cad205e4f78b090a160bb4392852f0caf33642a7c2a1131514be24d852e8a43148416a821f01290556074815504b5148643182ed012a00042a7889d1142283c56a8b0b05f20b8414f8bd91cf20b6c35c86bb03361a4c33b862f18f23ca407080e901ce391c2908c8a8a9f18dc2a741438b32050a2a7c863012a153c2a9865681df2adc0778b0c8d831b043154657812a000432b846908e23c0a32bc2ed04ae04ec12c80e701d2025472385b5040a3d0c00f454f812a0bb443185b30b56195c2a785f50e52210440b829f19a91ca6392847d1c4e20f4409829f17b1195e2d585b30b3200042f185f502860ba432b88410cbf229c32f88788caf025443187bd05da1c9423e865702eb1ef407481748caf0254176886300020954398800b000e00ec093842d0e5208140978e0f081a040a0a1c9ef0286277c50282f905c6111432b417581ce391c2da820502ea007a431c30b01291f860d48cce8f7b04fc09e82028363336465a81b118f11cc612a86a102b11cae24f852e8e53031c04a4727844216cc2d58e988e4b183c6f745598ab2157c23e46f38336081a34fc0fd01ee007a313c2d5047f031c73b823f00ca08022d6c60d1d89090e01c803b04b508fe1038201099637e20f9ccb9047e3cfa045c08b03e5086e038898a81af01c44a6409581ae18d404a82ab0436090c06b844d00020bbc04a82950b62188c31c85ad033a189c038898b136225ec4d682e108ca181c34f46278002086c06b85b10c72025414a82ef089a188c2ff85ad09fe) (q (ReplayFast.packedGroup 6 0x3ac06886410126046c5c04d0186be102c671462f86be34022c0c60f0c1a0c9c31741c98b0207226b3c60f086e10c46078c01064e322a67bccf718390cde1cf833699cf012c28a41c98c1e18240e4472b8c1e18242b2856716ea07260e4872a976f0efc5bb45e180960c9c307860d0c1604ec673847d08fe359c6b88bb70bc210046d04bb79c6e2eda6d0c04b1c6e2eba6b8c1091761359e306860b1ace30c42f08401183d359e306860b06ce303c6028d1988021782681c36506ce3002680c18d19c533f61b08cfb831a2da267cc4811ca933de2f58c1286c72dc46098363180933be0c68c0099cf183c306813b064a129423e4ce3982a301c1b18b72927712142418c0c80fb017401a807c923f14243af491d923e24ec288891c923f1434285891e8abb093429a44d3875215720f6c2fb062e0acc0f6448f8a823652245c2e90a161d7a0a7c02709160ce2015c02b091e053a127c24f09a51e3e3c78791052e1e32670c1c71db912f625e8dbe99bf0bf42298d190c3906ae22881ab0dd1336e2058707051133660a282a7196922f64cc8073117931be21e844f0c96359a635c2df0a163682632c21903dd318e171850b0b1e119262ec5b1043d30fe2b5864f0df530de6ec86be8d67181c0ce86b30d05217604385a1186d20861818ade8e730aac39c47e181821f82342c0570d091f3e2268e7e8ebf1104735473180ce33f238cc2ed06763c5c12e4687860228a2289c2f91c51059e201816686870bf417d82f9146d0cfe6478e4519850ca61748618838b1a9c463416780ce0d72024c4d108f9011e6af840c804b15dc2c3857d00920f3c012804707a217d42ff81c51ae2054c2fd834305d6059c2f58639065206bc31b8565164e0cfc1e584331e0213f425485130e320de61bc868706ca0d9c66f471992b626744cd898305f61144344c2e3083d144e289868906f11b36631836118c91a26343819306ce3342343cce306c6339a309cd0106c6340a289cc6b187e144c62d8c5f18ba315c028c0510d0d144e0c98cf519f6338c67b8ce719f2162418e848b09e2092436687191bf6144c3e7882110ba184c17d88b2867f0bac0b383290e621062023c5870d1201242c183d1079e0cfc3af804698d7335c66c8c5319b63344669868718ab379c124404798aa33ac6708c59191e33940238dda98ab33ac62c819319a91d7e024802507a21a241a189130b060f3c67747318cea0d5c27e45b58b6616d2344c5fd055617dc012834300920f441e782eb0afa1a2476d817700ca04bc16881d5049a3272344ce8d068116d60a984a689fb11f40d384fc89c334241ddcc6b18de31c21bccc5b18aa0d8462b423f88c60d72012c57d0b0e009210fc2ef0c4506ae1bc875e821b1144374402587a200941e7833f0b0615dc02482ed021a17ac2fa84190356087c1028e77061638ec2da82d505b201947628258835735840d58d591e9a05da0d5c67500d608fc176832903560f2c3448d9f07220e4c0958ea51a86055423e41ab85da0eec6b6812f059e0b4465b82790bae04ec0468cac821b0bb402485770652160c1e883cf004a3824086821f040a39dc0d5830b1c7616d430184e105aa0b64032872702063b1400587309c130bb419f8cef1ca20f2c3448391072606b46da817700ca3aca677c33f1db532de16782c704ad329624b817b060e03f409749139ab2358438344e19ac2383c12fce03079505e622882fd02eb0b8420f40258b0e15dc2ff85ed055617f42fb82ed009215941178329079e0f4427083cb086610bc1c9840d004a05e473b830b012a05d46c5417982ee05e400380650a9e118c62c8ce519d638240cb815904be329448944e1845e383c012cedf032233bc62c8ced19d632dc6788025091212ac71a84e09dbf38fc76dc20519de31646708ceb191e330c1b381e50316256a76cc45d1daf0ea418c4ed58032002c0574ecf86063652763c5ff17bd38ae22686229a230bf46ca4d0b80e6044a344cc7d1c5501261e785870c720f442c183c1009204a406280c70d1134266848d0b06c63442758cd0918d631be1b08c6e9a130d941b38d089d5b10fc21e8aea9c572f745b18be1009a2f6a6f7c441087a220230ec2e30c3901360268dda995b0bb419d8f171bdd22ce228841e80930cfc09480c7018a04b47158049198a0bb4058845d1d8e1c0420c85eb0bea194c20a88b3065610b46fa8eb11d591a2615585ed0bfe05dc6758ce518b232b46798cc31c12062c3444ec799d633946708c591986062c6ed4e2b9a0e38ac0e64917887e10f448b433f9ae20cfc32184a104b53b1608f8d3906753b0e220843d15f93ab60628eac9d83114417e841e9d7f0bf43184e8d80863a3256fc45115bd3ae665b8cc3030631626fec2231bf93ade2fb825c9bfb0b5c1128dfc9d6732b462c810919a93ab605f8ea585da3c5c12c825702760cea750c441087e247a459c8b9117e360445941f985d607e274cc49d067d3a4601a8e209bdb182c1108dec81bf04a406f4e8d85d600f40208ec2998b3a346608cc50326312a746ce8d18b606246294e8d8316061c66b4e8b86ba11bc1f14e7d88823cd273cc441087e2bca736cd431dd60b6a731cd2f063139160f28cee8c630b8c3188f349c530a7c6f84e198e961a9a704cceb18b20d94672427185fe09c223ac47503592c9e220843f087a) (ReplayFast.packedGroup 6 0x1541bf8c1280ab00d429b84371c420f2a022cb7106de0112014c3c1171500860018021182e07245ee40218b020df41df806905a60b5c01481c902d63024619831d00aa308c1b785f5186a059c01085f10802336c68c41678c1626743c984ab0cb21624386863f0a7201f62c3899880ab07240288b7509b2062c5e68e5103ea383a014c2d905a600a402a8bc103161614028c3711bc900a65ed8029090a01a45f384ab09c900a6034870f1aa62f8c7348b81005239bc1cb857d00a1015e16c82d300ab358c72840518c1e1824626404d80520cda001c0690006015403e868b009a30145f98c2900ae064c0c48b7117922f7c26781c90e3e07746118c2500a22e4202bcbf31852120c2578d9d0e1e1c346a987031b4e0a442318ba116e2015c5e48d5f1c962eba068c7a11d2a269a02bc0570d9605b425e8baf04c20fc46bd404d81a20dfc3458055000617ac6078167009a2dea068c68b00aa000c03486090c1603442f5816797fa064c0c48b7b09522f4a068c99b133a265c220845108aa1bd469186e91305020e2bd81f680fb000c101807d183e30bc2f28c3080fb01f4242816680fb0154001807d0e1a1c0c6d383350bea2fec60680d108c62de42a38bb50dde020a231c4af04910ce621b8431086a072425f407d800601f419acc290bc6309a03ec4af00aa01a419a84e500aa000c03e85e517f901f60c9818900fa12a42f28b7a866b01a45fd84e501a3064c0c48b79010712a45e840558bfe015203eccbd16bd015600185ed1851000e101834906c6159403e800300aa307c041838280ab17fc03e400380fa0d8c2b284b9040601a431785f90006301c49d84df0e1a369c02a8bad0a8e03445b440038bf212e403486610a8e1c2424280030c820cd45bc84630e1a369c19c44638aca0d3e03484de867312e40684335890a159425c83e509be1c346d38b5b01a30d3c1f8841880071c2424285650cc2151c2fc84b9063e01a400184dd0e222de45ad8dff0059000e242806908c6127c6c5800316f230d45e88df31a3e3932001c4850b12137c3878d530e66034419c83350b4a000c5ba4709840619842a385f900d230bc5b987090e23264c03889108e130f943208ba28cc316e421a8349082a1062317c3630b0e2f7a25fcc231c7a12fa03ec3630aca12e42dc820306920c7c03484350cc218bc60f840d17e612140be84df17921c346d38055175e1c24388819300fa2dc2388cc1f0aca137c387860b0f2626744ca85bb1bf615f42bb8c2309e23092384ce43070518be317868b86c6080c2c38be08c5f19841b182030d1612142b284b900d21c240be84df0e1a369c02a862f0b0e31f2384c58717b11a2e2b284b900d21d0c3868da700aa1a2c5d4854704922d92345c4b90aca01a43a1870d1b4e0154242817d0c5e161c3458b628c5f151c317468b8972159462a87428cc30d8c2c38bda8c5f12a45d243ab8516061c6d2417d80ae1452041c035180a121425c80690106309c26f870f0e1a354c6d3829100aa2e840be8bae83ef183c30581f7075516165ba81c916c505ae242848102d5151e01a837f1b45137601f866089b32fdc0c98b74895300d41bf874c86fb30ac0e48be0840712a4101837d17bd13260c38df6897f0e7c5c444a98b0a0d8e304860b0c75080e1b184bf0952126404e806d00d20b64169860b0b06363410184c90bfa3b9a264c99d133215044ad44bf893202745f384a98b0a01fc1ea436386c60e0474883490932027478943638bf62dc204ec4bf013901fe21b8431039233841dc406980fe38e4034835f031a17ec1b1407f80fe38e4034862e86c3340c5b6836116d101fe0348e3906be01fc67e8b6c80ff01a41af836706ca33ba034c35f00d2379403f406980d216041af84a9031a301a254c06906be05bc26e84d90326062c0c68c0517b62fbc5e281c90be217e47288e0f0e0e30246078c0d03be07dc13083f10b12302c2e384f10e121cea0b7c18d180a17d460684a9178a383c3838261077e0fc42008c0b181e12ac0b785890e2112a625883bf181605bc38687030c7a1c4a0b7ccf902d730240e48bda82cf30142fa893a80ff01a41af8cfa80d304ec306860f064e01a423e84c9095210c421b8c8b00921cc41b38485063a0d7c6f28b7116be2dec5bb83c116b207940278b63026a1cac0e48b7509e2151c38e87231bf61a2c2c4816b16f206242fc8b6480d31cc41b3835f008b128c24f8485063a0b4c16b83c100fe0114033806900be2d745af8b7116ea2de45ac84b1077e2ddc27881e502ce2dec2f882891a31059e09a858904da1184345816e80ff0b34218807f007e00ec093407f88c60f04169807f16e2059c09747318b021cc45b9835f1bc9160609d84990b011cc6196835f183e1cc439f8b8d176217c46188e0f179609b416c82d3077e0f04616820b1726079403a8956971b17c416982d7052639dc728473f88061062398c06d06be0b6416982d717ea2e3468080671ada100c618873f09a21cc41e08c2d1796082c5c9818704ca07944ab4d198c1a182c2668d189737383c7298706972b0f045ca4b8d9ae22fd2389c3c117190126307860d064e0122001c505000637ea320c03f02f90a461b0802c81a312141b38df280ef12c4025813517b612142fb8be909ca009c18e870f0e26354c1488e6f005a01dc5cd803f049a))) (q (q (ReplayFast.packedGroup 6 0x59c010434f869e007422e87010ca60c6415487ae86c330dc232434f82ce37bc17e84511cea107c38082e30ca60c6415487aa86730bf422884410d110cde2288682866b0c0c247432b9ba6115a126c44106510906390824d03020902144c3030d6501de16c807684ff11141ec80e510b90936660818519ad07261548ed6829f0c046ca409d85f60c5a03ecc3f08b901de00181d4809b14242b5402786c2338a00ec1c90c6e182c00e80d1004e20e420b8288804f027400e81c901a209e429b844f0c16059c1268851105a009c2848c3e803b02740e4830f0c160cac31a824d003a04bc08f80b108ba1c040268653063204240858c98809b1bdc37d874b0cd209fa00ec09d065601f4305824d0c6a013431b801d002e03b408185d31d7a3b3429b845d0dea1bec380869d0dce193c329856b0ada053c03b432b813a09e4026845d0df61064195862d01da0d7c305824d02ce1c04329864f0dea1b9c34e85370c6e15ac2b680771c26053e22784810632053c1ec8db907ee05f419a82fb1e5607a219ac7d30a121f92195c30f13fd09fe06687730f0609fc658429185c632c2026c637009a105c3058289849a0f5204ec637064e0cac424809d0ba2105431a8101115201a440d409d8c6e21240e4843b061e182c2388017111a113c14485d30c6a22a422c82e30dee09343a5887d0c36021c04e87fd1a6a0aac0bd8d82851318dc4468849039210ec40d82f9089e21240b38689115109fe17186350f0509e62f58ecc84e7115c36d86fa829f053c440424f87520c52126c44b1a7107263058d38808b072431c80448407051465a41dd80ea0452022c1dd008907de08a86770d760c520b7c16f0c2631a20fac0eb024d077642088a1054a0c6435c874b010e21e20e4c84103920b7c02241c9808a2104152889910820c6435c874b0392059c31d41c98c1618d44508cb11da1071e17a812683270bbc12c418784420c241d9416f8d9a0d941b38cfe82d70b9c69e808682cf18242268d38829f1f5c4198139986e360209bc2e31e7504d637b874b010d0496184873881a30344226885081a3112c42080d110921844302843b08ee11a4192882d0a5a14246868c210c76013441c844f08aa1bd437b874b1b5220cc1ec83e5085632841cd81251905034603e83d11049027604e886b0a221f0204ec5090a161eda03ec00f06be005c03d835f08e211a4193832500fa34242c184ee810737643a9407f9c2e0fa203ec07d0b060c9c19283ba80fb0d7c19283271d6231c4234847109dd01de430888d0a122242034c29f05c6134c22e40578afa3a7a02ac6f708b9014609b81390cdd0136193832b1cb9012e10c827280930bf418a40458efe00043fd404385d2142c220861a805313cc4df852c804f3ab422c40038006010c2528d768043159431d40038006009c0108029182a01445b94029893216045b68381013a015460c4021804e000c0148c150bfa000c02284e9000601145f884990042183c3068609027611f402487ab0b061e9c28483cd0f31012609d860d0c1e126423e80031802061c5ee8bc700fe380471e8b8f170e0e7c0648772808b01a40228e6717b901165f882d305ae13042628c1d07562f1a014c029005b161c1b140298b022f84013c0030052009c60083bf1815009e0148027000600b45b68cbd182500b60288bb6804f00a4001802718320084240800300d22f740418bc7009600b45f8851519ed00b600185ff1825009e014802100d200b42fb83bf1872009c2b28362804f009c18e84810c12182c0228bcf026a12c40c5804b1c9a1c3c3868c251aa61c0c1b785f11cde38544cd899d187614142de40459c1e098413f8c3b095a162426f870d184a1cdc1b785c707e21c1a016c0290042120402283bf06de135403482d305ae2fe40c9802d1ada2e6c1448bb3179e25dc13385e0808b00a41df8c24805b13442668bcf19ce30ea014c0210902135403484f10956059c0e48029005a2f6c5b18bd918fa0c740228109174e2f7c305836f080626743c9840b132a37ec2dd8bec805b00a40e48167095600842b38069005a01146a9805700920dbc026819300f901260108481000601a409d8bf30326138c386870300ee303425180491ace13245e2407780d2009c7378c2709460ce202bc021039200a42b384ab02ce00b402284f100ae2fcc2408609032601dc2c389b280ef161c3d280d080af00840e480290ace12ac0b3802d008a354c278848100d218241b7804d032605bc4cd87930f2a3a540a7404d8042120403482cd05ae2fbc026816b17090116255856709e21204034870f0e3a138c7268193038e2f0a016c021090201a47128b69004212040348d53009a2d5c0228e3c805307240b384ab0042159c278848100d20774387870d1aa61c0c38d80570bee071c0148b6916f201340168b5700ee2d6a0e3cdc51ca100a62fb8d530042120403480290c7a2f145e8804d005a2df45cc8077838e1572014c0210bee2e540148135031612ac2b384f10bda120403b85891bf6161c3d2407787822e5a02bc06916c6015c5e0818b00ed07760108481069d07260b384ab0042159c240800300d230045ee8b6d039237fc034804d170e071c1278535183609340168b9e839312ac2b3848100d20b3416b8bf103261d0c3878d53009a2e1c0b5c1c704f214d20b3c00300a2) (ReplayFast.packedGroup 6 0x132425985890912150c38b83728d670bc430e86bf0dba1ae43a581410276111c75f84c90b3213fc2f2811b04ba39d435987f68d83200c04388828d67021c43a46ab85d637b22f2c13f02760bc40ed454b8036152c3b6877b060e0c3c3b58785053e11442f283188b4b04f409d85a4808f383c0234285850a0a0416d469f8276007c0d483271c9205ea346c2271a1d1a2e1068d408ce30bd471546618016001c081465185d2398c30d462f8aee18ea316c45105fa0aa4360462188ee39da2b3c3510d9d118e155846285af183416b41c38006070a24cc29b18c90b3601184988033002c00c41878556061a015c237005501de16680768ac70be45b0423185ca08c2297c6070d190256008809488c70c1423144cb85f6354224cc4cb194911ee200849888f30b7c3554471861211c2239c2e91d1d11ae1748ee087570aac1d5406b818a01aa0adc2f51a7e14ac05684db02b63a4a0ecc1a303b1093e127845886bb182462841838ace132200dc60900360bcc0c18d42852f114472b418386160c1c09682f70c72060c14b862f0c5a1f2a14bc6391026060c45180010fee20f416f87dd052e0c4435b8d23037a221c00d82f308f211cc2b1847b085e11243df418380360bcc2db418188660f14206401b8c72006a090c0250001006e2a5801b0616084200dc54b0616003400d8181015e0e2c2a581230242182423c8473027a005409d85b7060e04b403c856307960ed41e6835d07fa188c2f981910b6217dc3c78cd4830306043288661107a11ac2a5862f030511ae235800d0b6e188429746618a9619c4328813d002a04ec1858307025a0c3c10881c70c5e1b143e3878b053e19840c846718ca20604224854b058e0bdc1858307061e11ec3ee4651879e06020c1c30b0f9506060c0820f0616152a0c0c00d002a01e409e813b0a960bdc187812d0ca2060c0c88c870192312c62481810cc317f406b46518f361e443c487970f5a0b8421f88b28c7b0bf417d87e688f711e423981df0ac611ac23d883d112a204c45180010a821fdc16f8297062e1af4327856b09fe188c2fa85f71a0918be2a582f70ca2198431e88ab08a2152c183862f10311986422848f10a9194621e882f10f618f622682fb0c7a106c21e8883066e395c3b084ff0ca6317418b82df0fe118f62a582fb091e18f4401864185be138a31ec30b027a003400a813b0b6232dc2fe821300f206443d6462d860e0c2c3ee87e70f8e18b4228862f88b61c043298d1c8c5b10f43ea46139e823b32307c141027638422acc50b05f2132215cc2e31d7618620ffc559057207fa2f2c6bf0dba36643ba45e181da0fda2edc44108b11736303819d0a821a322dec12d049516de305830f1a8509b61638126838f11340e3426585d2247a131c5b704c60994655426384da098c66045b799ba098c6574183827a04ec63b8c3d030631d22d2ccb518a6060c660452d8a5a076a12fcd7504bd163e14b83188b0b170c0254581843207fa2bec2fd0ab31564043455d80e604522acc7550ca634c22a5c60905ea350a2a4c5df1c25151e48e88c9119e14244684539840e0e0410045358656033228bc0011229145610387bd077513f6110875689df1814222867089c730dc18b44dd89ba1afc36e845d15a5137655c8319055225f226cc5110991134e6e980cc89a3105c6f144cf889e3662266c3e101f2104200cc0190026003a264c2e30b1e0c5a262c38b05ea14ac69f80ad079a373c6a644c188a210f46ad8086897f0d4420744bd85fa34c2060c1a30142030466744b18ca2033a133c32f0741073e2ad855502cd070e0e181cf05b5098e1338263199909966578265194d12be697813689530f6422783f685af0b5c30482cd000609542db403d807a38b41a384a10c45003e0078ea4894b003c38c4499801e13f2242c00f195911f60078e6c8677003c19d4477801e1a7a238c00f16fd11a60078cbe88c7003c393440b801e1562200c00f0a910f960078f3887a7003c37843bb801e391a1d9c00f1c4d0eae0078f2c8753003c2ed4381801e396a1bfc00f0a2d0df600787ce86e3003c2a5436f801e17321b2c00f1c650c9e0078dc68313003c6dd4167801e11f200fc00f003d01761558d82805b059c193805d031218bc16982d70bd617d4145802d17822f6400182d7059a095c1b28967054a25d21b2c26517d90d3e22084511cd50176304860b064a0d3c02e8437086210d41b2434f82ce0c9c31784d500060b34304860b05ae31f42fa8257069e25c44b98969067225ba1b3c44510b90d967068e071ad1063e2228ebe8313000c0c48365177d0626001818f03122ee21b2c18f030a2f0a1b1c36306ca272c28489d286cb14442858a9086c72a4c4ea850d15550c9e01683270bf62f7a1a7c00317b22ef411a8be8864f00b45f043258b0e18ea0b3c02d1d8d04ce70c86b881a30d5c6cf405785aa0b2c12a4045828a06da013c2df083d00760998491005e1c2a00bc5f51a7d003e0228017001e0d3c00e885908a2059c428845d0dea1bdc691874b004e10c4068844b106620b404386c30fde1ed402b841700f600941ea405790b220e420c81bd101a34d43e6868307a22122013cd39069e0d8c424816710a2117437b874b00ae0c9c00b800f064a1ed4353882d07a6160c03d80271049015e69c82d900060bc402b4363803a)) (q (ReplayFast.packedGroup 6 0xfa21bac877107e0bf436287f90efa07fc44f81c710ee039416f831d1a62188435c885b0dc2105c1f68c9f0b3208fe7168670829735e420a4055806e01541ba814b109e20fc41b823f0c6e211a11fc5d11d9a14dc187860b00fa13fc284850b1056192c3d9414b8296227c44785d108ba1bd4380869d0ca63b3429b8e130fc607b40588d611a3a20720a5c23f0efa12740a586370f0112763bc87710ba23b3431b830f0882182c3c0849d0ece136c070863d199613fc325c0ad09b60bc4225838b1e3210e41dc89ff03b60f8402080ff064d18f618e83230e9e1b8c1f48776893b110463182fb1c261da211fc23f0c7a127422e86f70e021d2c32980431b021eec77787d88c7b17447668e13186e0b8c6c0831705f21f24316c3c31ac108fe00087f9047e21da24ec63711150dd602a831d064222c4452844106ea21c43c388570296117475488ad0dee1c043e186d90ca60bc41d083a31b0213fc047868b0fd10dee6c986a686eb00dc4498055116222141ba85a1100a215c0b1837b07ef0f8407c80e70eb10dee4528c371b0204dc3f4881f06e235821bac885114a110418e832307ce1b8c3a788a51cfa215a02ac31d0646015431a837b114a21c4442843d06ea229421e831d064619c469f84ff0f860fdc37b87010d261b8432983e901c2071c04784650576197a1fbc45d11490dee31a885680ab18d44528885087e0c74191832100aa0e8427f867106eb16641f38e1708b9015636c805486db0dac43b844310cd0dae21e843f10bd0afe220860506460c8471782bd083d08fe222862c80bf0c8c1908459057e1bd415b82b5085500de01b805f047e20c407680f506ea0dac220880f10be21fc1838ed9052a0a9409780c5017e1fcc0b185b1001d0dae227880f060e0dac3f9844f06460c7c22c86f50e021b9c3298c810b720db21bac44f06460c7c21f84590dea1c043738653190216e4418880f06d60c1c3f9836d9d0e07321b5c2df054a0afe1918321049e0af415f8e2e84e70c74190843f04e508fe02f831f0646113c1fb864d0df21172082c4650f71017e01b8876807b0bd4226803d038e01047398347093a19c201bc0370c7a017c362883f0ff20bf416f80e5054a07da02fc0370efa01c43ce40378c7a114c1f8831d063e10f4325803718062ffc20c8375020a2d9a01bc63d0c9610f422983f1063e017c20c8c11006e04145b7405f8c7a192c21e8453063e017c082c459063a0c8c18f86f50dee1b9c37083f7020a0fa202fc05f18220dec5b5405f86d60db45b7403780be08fc01b46b38556064a325c43d08a6181c19183211c5d09ce13983a28c7b192c359863d114a113c2228323063e18b436084cf100a16e437a86e707ee03b407a881f060e0aac0e646c186460c7c6408d4f099d18f6222862d063a0c8c31e83e90dc21bdc26786c50ff118f6222862d0c0a0c8c18f83210d821fb43fc82e3089e366471786f50e020af437386530c791b06362844f0d823662362c0010ef91b06191831f06421bd438086e70856194c1fb82bd056a03b407a8107062a061c40546b3863a0c8c18f889f1162113c21e8d990dea1bdc37386e107ee0fa407680f501ca20740c387fe8c970c74191831f0d66113c21e86350c960fa442b8d990dea1c04373865307ee041c18c46b38c6a2292333c0e50c4118f61fb8107062918b618e8323010e16846d9462180e607da307c073063a0c7c06783690daa199a2f2c5990ce1052e1718447029516de110816482970c741908509029632c22d4c5d11bc5169603882a702290fb61f6841d07dd154e08d8d7d01d5152e1b8812e8593000449b41d583460b2411381d50d1600ec00f41938442064a291c4471ce9145e28c810c8847021c1b3875308461b746cc4015805e005227ac43f1ce913ce1d383850795129628b8a88890b0b3c6a2447b88a2176a098c509026111de27984f488e3120c2d4400d801a18820e7c00d039d11a600684a488c7003423d440b801a121219dc00d06751006006847687cb003423843d3801a11a21ddc00d08c50eae006840a87530034200437f801a0f921bec00d07a50dc600683ba86df00341d54365801a0ea2145c00d06fd059e006837c828300341b8413d801a0dba09dc00d06c904360068166803f003400f401b8386056200ace7109221b22006c141003604ec09e810d001a005403c85fd032105062a9813d0282169414585230a9516962a583070a45154e086813d003604ec2f482408a97003400a801b021a01e42d2452380360aa4150880886e7174476642c586061d7200dc7650f220b143d685b700361e6c3d482f105da1e243c68ea9054a1e5c18c86b90e96010c1e787a2858b006c3c8879b06721ea200dc01b0ec904fe0ce82c48263111c264410d821a04c42a9813d027e0c2c7a2430d85c611040e4c50b1a4d04c62a5863b0c160434186813104290436086821282630bc46a1410d8c6e083c2a5810d10aa1f9c457863d1b021ae43a5813110de111c31884c90b3213fc2f2811b0c1e1b02086c54b041e04fc09d810d0eda21343c882f1026220a4223883d1cea01c437d8669114e033a086c54b041e04343d4889d026221b421f81c91ce90436107863d021a04c605685230bc9043630e86b90e961adc69182e3041e15940d781310d661f4443287970ec611040868e7d0c5a) (ReplayFast.packedGroup 6 0x7601b801c8a2b00dc3234005806e0012256c0370d61123601b8dfa88c300dc2304473806e1aba235c0370c7d10ae01b864487b700dc6f0430d834a100216cc073019909ee2a085090dfa15ac15982af1a5109160ce8472846316ac2d983a8844700dc0ff8589019e15b403884ad1a4219620ffc073019d07861748ec88087010c0f0836c80a71d2c3028ccb00a636aa0f0cb4b1602000454f82a503fe2ce20c1c2e305f60c4435c860518c6142c0ce8c6b00a7108411840438b1a010c0c1805283b308340ec418386da11040c18ea902f20f3c31b8b2e8307060c1718441096a3b0431b8a0a830718dc1ed4121860e04bc1228401086e0b6413d40538b1a010c0c1836d088205e40418b4f1d522cb410d844102f2014c2208c63061a0bec17c85370242297a0c1c0430b1a07840c1822308560ce4505442b86722cbc26d80e108562a8c2118b3c88570dbc5688271853e3b62111ceef043627f20c1c2e30882060c13882e319620ce43aa865306320aa44d5418385c63bbc75e8a0913ba349417c81830df907860f0822307b70ce409c8a5e8447088c09c8a1f054a07fc52a4223861e182c09c89bd149a136c225816301ce0df41bf82451db20a7c51741e185c611040f0822304e33b045a742238882142419c84c9040f0bec52f41e180a60b8c22085091a4e132429b82fb05f2048676685d3145d014e09c8a5c80870db42c6844100a6010c1e784b515da27b4353851101321d443a986db0dba328a021c441160602cc4f6848b0086142c2128e1b0ea2086c36d8ca915d902ce777863a80a7163451e8053160602cc53f812113da010c3a8869708d605144c44121816629fc2c6844100a6128451e812115da136c070842315ed04861738b030242247a025c2ff009502ce0298b030b1a02cc041c083008502ce1b6858d0882014c250830f147a27b40598aed03c2048621280371606142441a844115ee117403e86f50dee1bec29b853b0a7e1aa436c874b0c9e3b341d08cb10c2a15bc2dc85d3091a0cbc158859b156a37ec387812109c907862c6805316060db422084a1061e27b40598aed0a1228f422d891f0dea1bec15886a90c9e15ac29b8ecd0b72174c55a898902430a8413840b389b6058c07080e706fe117407686f90cee0f34087807315c5014e31b8a3d0b1a0db458383cf15da148c37b874b00a629fc0438af680a700dc58383031c360f3c57685230dea348c31484411b2a15142a186fb0cd21bdc3a586e1106a07841588121019a033c05980b5012e2bdc0298da90a1e0e7c1f3858b07b61c2a029c0370b12167c35786b10dda19142e383db00a5078601b8b070606348c31483cf15da20d4302861b0c32143c2c486b10242033406780b3016a025c1ce8645022e2bdc1ed842a824301b409040df841a068c178830b0b8216b40f08141040e14540738e59044610d406f464b82c60bb411082ab0d0209a400c833b06e207ca31ec0ad1e4d16365828c370b19091620082450c270e4c13d460f887e05e22c6c319055226a2271ce591a6a040a250cb07147a0cd4581449d85ce247a24aca0b137a0cd450444938a6e349a247c071028a312222fc28b03a90eb62248d3f071614ac21c858d1e3612846bb800b07c50db61d68635125a0eb4498863706da117c46f436d925e24c41b683ad120e106c7778ebd1196156447c445f8272241a1d6c36d12661144496436d86da24b21bac2fd08be1a0a1b6c37509260db44658495120e24bc17e84c5123210fc688848f0a6e237c140c30b034639dc063835d04160a0406d83ac86db0dd41b684958c6a24ca1b6c90705fa0db2249c63906e90db617083170d7e1b741b6437586ea24cc4988441120e0b8c31b892f123e246410d88df076f0bec20f43ad80ca040a1bac9310672241a1b6cd9912450dae2ea85cb02190c8e0d484008643149c311431f811e03840e3431d854a07fa162c45315990afe09d812e847f184c13b410785ea0dac6e7823f038d041605180a9003d01fe24a84930ce1017e285865080ab06741624037806e01541ba805f0c0e110403f8451063a0c8c18f83211c5e116437d86d706721dbc6e48823082e0d44608407f8c0e11442208323064238bc15a82bf106d017e01b805f06ea0154228860706460c84439843d1c5e0af415a841f106d017e02a837500be213c17e84510c0e21fc1918321087a36647178701056a3a9a02fc05506ea114402f80e1020a041c03f84c509390dae0208d2b0cb619c2139c5f50ce1041e07084510c0e0c741918321020e10fc22a86f50dee10ac36c83a109fe19c473985f51805041e03f885e820b017c070805506ea114403f883080bf01541ba8451038e023c02f827310561dbc30783cd1045017e1ba805500be136c17e81c7089a18242288607063a0c8c190836d08b238bc37b87010dc2194c08386710b320f9c0824107863a0c7c1db83ad18060ff45ff405f80aa0dd42288607063a0c8c18f832106d600f4717805f18062ffc5ce8403020e2eaa1b6c43d06da136c24ec7b905c20bf4271407f863a0c8c21e807f1b310dd602a803711120dd441f82a90f390dd641f837501c20c7419182fd093a1b143fc88771a621adc35c86bb1a461b8433b863907d2044444b841b01da1a0c73b87de893b0bf41ba80e1113e0b8c18a86b90dc221dc18e8323088a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a434d80a70c760f441928081032d184e31c84e596661a5c178855306b20d5c2e584cd0822184c1ef860d0ce216bc08680a7034e13940e345cb8b96178c2e0469781f203fc3098697007a18e41ea8351070633242f984e90b81152e185854a8d830a7c1528a768d5b2a1c57f8b130c7b0394211460f88ba374c0674553882633242f185d50b8100de01b852b898a11e61e7863a88c718ec192863c884303fc094813b04f70c9c3a240179a7e14ac00b85e3099a10446bf8f1a83c7136c29580ad089603e46bf8d96806f11443038037084210f421f8ead164e2a2c17e82df054a34c456686b70a6e09ec0768101025604a4560821908f21ab40af819b03c6082c525427b88a239dc52583750c722c9201bc3f10aa609ec080812905ee00dc73a858d0dea1be46918677066e118c3078a8288c71a6c0538451060618ac29b80ed07a2118c0708659080602042c381968d3703fc07c83270d35196617883cb1dd20e4c0938629814e04ea231c10f00e629e4573842315c10bde25a863a84f7154c22883f11cee09ec6b0812f006e0bdc73a858d08c61bd437d86f906a2356469186d70cee18ac31485370b72196404082ad0d82169403880e50e8e2aca360c98f130e12544ba427b9cee154c05886c11cea163437a86f70df6348c3a58669066e09ec1e880cd00e201cc4c1427b84f62c3c0438afa8d83154c17e845108b20ce420f870105be194c358ce9b12e1183e3078b0e8d3703e4178813b01d60284093842f0119154e1788609089a00f431c855301f203fc30980a70d2e071c01f8e930a4e146c6ba83d50d36105c50745538c72154c09782f70e52118e2288e750dea348c31584630c51154e31c8e770426113417886b107be0f841be80a7038e154c01f81a71d26149c2da810c8d631824357cd79081e17ac0a5469b821a2ccc6644697814e197e01981c68c2703ac00f80a1038d170630686708b6b17541ab8b33082500de309803683b337a4207415b83b2056a081c0a10205153621e85c088c716e429b8d9e81a319d423185d50a9a0342231c28b08c613ac2da465994fa29ec6cf8351069229e41978dc88b1b2c9c5218a190b1a28ea259caf315d6021c53d43a385c610fc17d8d81083e1ae421283a2806f2c9c01b85a7153500de17e84511b3206ac6ca86f70e0212cc3a586530ca2289401b8a1a8ca3360468e8a74806f0b8c30c861b026e167c2cd85050f8a00da309cb2705be0bf422882a5049d183e26e849515f5170621f8b288b4f0b8c760458d810e1bac73a458182c209ba2a8c5511b1d14f61a8838289cb00fc0ed449585361602248c37d01fe0fb609d8361864e184a13dca7b15062a1413d8a18840f004c00380ea832714dc03e41499b2216920a3c3ed0b4e1572033c0670c72010a081c0a7003d02ee0a381490b15019e0338103140e2d242e08b4d16020db40008a9f05ca0a9418c86bb0cee1af432786690d721b6434980bb16562ce4072855d079a2c5a05dc0990a1a0e9474181ff0196033c2658091036e15ac2b7849100de02ec29e871509c9019e08181930b82019c5048b4f02f210f459d406786da010c08181930b821634103844d0c1239dc1c580c70872037437f867109fe0d8422882fd069a14dc78a8067079a3a2a1b0ced9054a0a7c551864b15a1081e0218495040e0d8224aca0b092a11343048e7707161bfc501843d1d823b6416f829f139e192c4ee4495892a10f4501458d8b1a28245a7860f1659163632882e10576163421e8b208ca327f450584f50e02194c18c82a91295128613b81f308010aee170843f013214342508e7b084a0e9c36f86530d360aea250c2e10dee1c0434986530577094c15d846483270db42e081031c362c0c58384a1032629fc22e86f90cee2bdc07285a5131113ce07281108327010c22682f50c1216c462e84ff09e60aac6da8221032609a40d4833a89e7010c2268609156a0c041a68537018e39dc279838b0c8f3c5421c80dd1cc913ce4f6804306da2bb404a843f013213d40e386f701ce1b6473284f28943128421e8af6875b06a4134800e84a7026428681b88207010c1d6815b089a094c081807f85e60c2c0d185230c1203040638e77001a0a14053820b007a071c1d5803f00fe16bc29384a68207068c185835d089a18240638e7701b6040c11680650b2a082c1de843884a70c2c0d182f30c1231742d685270a36043418581a3018e39dc1d5825309c518fe03882a702251836293851b02190eb6021836d04260eb45808b4914b6000454f82fb054a34c435e864f098a2cac2e08b4d0a8215ac27f86710bee00f459c8cd101ca0e7c64d811b18f10eb62e083ad00861134179860d0c7e191c18382ab044216c43288c5c8c1b010c3068a5f0cb2287c16f8ec1087e131452646598b6234fc52684f50e02194c18c82a912bd18360218659098a183232cc043089a0bcc2d88c5d09fe0a5c1388ad1060e0aac11086518386095a1d6c0430c6a0eb2323c207169e2a8422882df083e10fc2628b2c8c1b1834322c2a51db11836551860d151918fe5a78acf1a3a1afc26286dd09ea2cb2306c43f06690eb6250843f098a2bb2055c0ab0759171e4ff8ecc8b8318d402145018a7614042b5420785fa081a2c6cec1165d162e21584ac87471b641d144738e6a11ca291c60d1b0900de2e386ed08e5) (q (ReplayFast.packedGroup 6 0xe443df438d871a2ca21cac28306b6103207dc0fb0d190e3654a863d166d05de6ac8d07092e05dc68a8f4c870325744b1808712a90dae4b5899d133613044c9435b886a2cc416d4343803e040c0464321888210fc52842f3882a17ac207427b8c06128c13d429387be2cc4788810c84f734cc301414981ca052422b424b87a22c7a0c4c1891b6d08c617c82fb11ad075e2ef823e831b06340eb40a586fa02920e9c2f30b5e0c8206ac2f309d217cc3068622814b09ec052801e806b063432d81da8017002c12581d3046200d431b8292806b174401a84070c163b341e28d6e806b18dc2e88cc9081a00d405683d4806b03541878ecd006a156c02083d506863c6a0e9c00b049608c431b81d30527136c1ea41d38496002c08d823101aa0ffc68d86370ba20bc41878ecd006a156c01f82131d26074c16a859706860f52118c351082e174418782308497002c2e8830f0b8d08c6080814b099a0bc42068e03085a049c094816501d2332434d822d046108ae1158d0e806b12441bf402380460a4a005c00b006a11743808653121e092c01b88f28497018c68e88fe80af17542e54035801614ac02b824b05fa245c6ca8e750e02194c01a85370c720bf41ad854106d6068c73b80c7061603e407f820b06ba01fc116846f1bf10dae17e8d3111a90d6e69888ee806b14ac02b8639089a317433a860d05e216d40a58129006a049a125c00b049623a4482852b120610fc22880570c72242c73d86f9066a19dc46c80e506b601fc47a435b85360d5662381108497002c482852b120610fc2288057089a366437a8d230c72317433a80631216183447a8337060223642da80c701820d5c07f833b0495015e0058057068a0d5417e845100ae002c1ad89291b321c0432982d086b70ce41aac00b00ae11442958ea108b61bdc1a9c74b0375015e02b863b004b02040124063855616da02bc00b00ae3584031890f127e01a447f406380ae3584005852b1d4211441a984590b721bdc380874b0ca6018c0dd82fd0c3a0b4669888f083772414486808711d1018e20b806302960bc401a8daf024d018e26682f1025e104c0dd834705a20d540818127011a0cea02bc41700ae04042b340578016015c1a284170a563a841a985b902523a0202bc00b0a563a8402b85b90bb20d4c487893f124223fc17c829f1be214241e8893c80af0fdc20b82f1025a04a4209834700c6040c09380570c750d4e56f81ab060223d21a3c42d08210d1649588f301ca24fc495842311e5078e68881e28527088414943438a521474086427b84f6007a118cf110d2d07d6220843d1251005e46088b9067222fa005c017015a002c1fb81630842152c26d844b05e219d40fa812f05a208c43a2833b06860d541ad83451b8614741c683b88687005c26d800b015a07d41fb8163084204bc168874506760bc42a5823105a619d4225838b079a3c5421c83451e360e04040806a83eb002c00b816307ee0df2014c5b11a7d005e00583f705e2005c014812302360284053801f06fa0d1c1a181f4868f19d42d88c5d0a4e146c30681d106d60d6c12d83258bfe104a0fcc4d308b9015e07482f100c60d4c19385ad05ee0a2c0ed4029802e002c1fb82f103f200a41928057068704bc16785f50bfe0962192c2f10052002c00b81f907ee0c9402bc05702a20df2192c2f1024e10b4208840f085e04bc16782d1011a0c941ac840a864b0bc40a8889b0bce0972068c5e30bda0962014c00b07ee03a41be80170052105c321800b03f2034431d402980160fdc074837d00510bde0018e888053005c00583f701d2152c0fc82f1025e0b44118834705ee102c0688359081e37a40148d2c85ef02340dd839506d508c616881530b9e084c0e941f98c722ccc2268c5d0a36149c1b586750c1a071c07485b10c120fdc2a981bb06b6130c19d83270c0616f40464017802e100c0a5812900160fdc178841705ee049c217816502a219641ea82310af615cc0fc42f7801604a401a401780160fdc07f812b0252052c00b82f1006a049c217816502a2015a147c2fd03c5092e32c82278a6e36520f1c3030d0d015e31d857f05aa3adc02b416581fe04ec193808c806b03a401a414b814218a200bc44d18ba146c293836b0cea18342d88609038e03a419d8327011a092c70184c30c05002e00584db015a052c00b84788297002c26d80ad01f2078c210803f08c501ee54a8037854a0c6201ac0ff01f20fb2005c0370c261ab40058417005a1174380865300f639dc01a85d91ac2052c1be80a70bb20bc431d85ff02ca0a3c16a857f1ca200fc751414b87c2089c0a5811f1a1d01ee08082f7006b0d0c6988651144d002e01b82f10c261ab4192807b014e002c01a863b07a6049c2168e410822103c2f680810d910f4e17880a70016190c01f857f034e0f0420985e90bc60f4c253836a806b01ec19280370c2600d4356400b80160d4425f8413085a17a434d8126806b04bc1688d61014e0bc431d857f006a0ab4362407b864a184c03d812302360284317802d03ea1b2e1be83e11af2103a0fac12f059e343c00f835903ea103a317c351097e0f841be81f58c5e37a203dc325006e184c35682f103ea390420884bf081e0d6403d85ed0d930f04362c6c1188907d621683e103e90c9630983248d3735fc01983828d2f13a4276810c864b) (ReplayFast.packedGroup 6 0x3474005845108b61c043298e9b1289012631c8049029e002c00b8d4904be10d47548add05f205ca21ac25f002e002c0a78d49142a01a44f2425f829e10fc0bc8049029e13d438086530df219dc21f82fd08a2005c0058d491cee0f44076825f053e04dc68589f884bf1a244f14049829e005c31c8048848723fc170815585f20a7c61b83148093002c6a4804911a624fc47f85110a2501266eb843f08a2116c37b87010e96194c0aa80490d4e0a7c47e414f8486005c23c825f029e026422f8b110a1a1174588843f0869117e00b824308f2097c0a78099087e13d437b86fb0db219a43278e8308be26320a7c25f087e243c48584510a1a116c37b86d91a9223d40a783010a6e2b7c2dc80c70f7e24141c2843307420cbc268890084bf1134304800b087e27d427a86f70df21b6433b8d4913b2053c180853715be16e473b80c701da03fc3df83850726125c04783a709fe09cc12f449785ea1134093806101c2272414d811088f318ec121c01708c618e4121446f818e0d5c1e5424388f211bc21f845108b61b0c12186fb092302643348e1d131d0d56072835488f3002c4ec89f50016231c21f845108b61be433b84790542251a23cc6b500e2251a237cb13121e026404d44639a92005a21ac6f70df61b64334864f0869117e2868435874e032c2b58385016214dc3df44259d06263a0e2c1c51219108e1828dbc88432b7436189e48823310c0e342398472071a1e9c6c313e212744e443a39b322a621c1c32d07050e5617f81610d210cae19581fe813710fc04d4343918a1b0c47e40fb820203ec1bf42f7864e0d0a00dc49f0035075e08081d684a3094417b438d882e16a21bdc30106f50e06005806686f703d42c24175887a05d21a2c2fb05fa239a199c5091995090e005824286630ccc198858a864328d40c38a248487090c4814229961e08a44f9406d95761a9c4ec401786f601b4005801706420dac1c083450b4e294c75489c4868b230c46d834511cd0dae1908a5111ca270c15d817914ce18dc535401780da04e403682fb00160dec1c0801700c62c9c2088641155d0d4e12e84ff1d2d01b61bd8e7900da28e4521800b11b226ec0ae809b8d861a9c2888425013501b61bd8e7900160e040368451066a116c1a986f70df61d2c33483d106d60e34361832915d6168400b806314f50e361bd800b1cf20e04036845108b61bec334833506a60f441b589eb002e18f403189c886d72bcc48689f306d62b9a1c0c30f06e6005c08089fe86a739e412083531216344c587406d80da243a1bdc0170202176431c861707a90dae04c81fe847708ec543435395ea0cd4578434795720cd455e434588a21b0a168c2e11e7509ee09b84dc84db0bec2324243921a1b0c463424193e20cd44fa423b866a2a0a114c50d0ad5087e1708dac83b30b8c1bd41918dee08ec37d41738c6e2cdc50a8add05c2026414f83110d7a19a40ff824a82bb26ec04c8a3882ab09b446840c98cea16cc086406d962629144fa8d1315e9018619d81c68077057401f803b038d0096018865e802f00941e88025002e018406280bf06a204a409682ed07ee0cec17983250c2e0dfc21685e30486049a030c025002e01841a8841705e6185c13b81d9085a178c31d84c7043d018600b8025082e0d4433a800b025601b42d8867100c200f423b85310d2e055402c838280db03fc00b82ed004a105c1a8835f0cea108400583f10c7614cc2e885a906e605fc0e7842d08fe13b472782950d460e0c1968e3f032208a4120806d023603241a5817280db049c047806c848314cc2a38cec80db01b476c817d930a263c689895880db25244a0894707462542012c017004a0f5200bc06d0016005c31c82f507aa05f4094812d05e6185c1ad85e31da613dc338417d8c720f5420b863502fa076430b8dd11b0e178c338417d85ea182409580f901fe0e540be8009035a13ec27c87be82fb007c0758089038d018622686350c7218242f685f704be1e7c338401780da108400b83d10c76105c664835f0ba20dcc0bf823f039e372c07f847f09da0ab413d824100c233946758cc302fa33ca030ccc119ae1a14669401780160f5431b801701622c9c22e86f70e960e341a2401780da0f542c185770c6e10841e58de905a20bcc0958061002d0d161a28411037509b609b88c483c711440f1862a802f002c0408cc506d6005c22e807304da0e32192c5ed06490b462f685ff1c0501b61e083511ab210841df837307aa18e42c1806d01020b44662801706d61174039826d8dee317c625874b03ca0e02036c35107aa18e459383bf06e6108400582950bda17fc03683d3068a117418184510dee09b41a9406d86a200b41ac806d0246046c7038d75193909b66ee824e80db117437c8677052a065c0368e0d022603b4097834704d90b460058351164e0e341e9834506060b421c6c38d1bea07e403989e6871b2c9c20886c1164e104464a866b071a01cc04c89fa85a3114422c86f70e021d2c32981bb1b020b42210c00b041d10466ee8ec082e3068c0b843ff86b60ffa1e9c8e511ba18f446a40619ac201841e9440b8206046c6874229991a324c64884810695032662b80c918f505ce6488c5b019231fa0b8c17105b608a40b9845e87ff182c21c43ed80e207e20b2c12f01f20afc1c9816487a735847a482be878b))) (q (q (ReplayFast.packedGroup 6 0x1ac204dc39d0732033c08583e8805f00bc0024015800a10fc00a8e7500ef1c043298e9b116900be21f8ec0802b0bf4228843f004d001621f801700ce386c03b890f10a6115c37b86fb0d261b64334864f01822c440b8822f02ba27d404c8e830a1a0e9c1d2856f00fa06dc067832b1aaa10a41c3838909560054017814d00de19fc235800501c6087404d415d887e019c70d890f08ae1be433b815c82e3005c03b80c10c762a1c21f8e1b121e115c37c86770df619a40ea8990818318e421f801700ce386c03b890f08ae1be433b8b130d8627d4060815d82e2057455e4171846e26420aec255132103065898a8704fe2bfa04dc0f10ae101de00b80671c3610fc03b809b018208bc0ae860905de05c427a86f50dee1bec69186e70d261b64334864f037a16c433884ff0326065455c89d90ade026474183a7074a06dc73b84291ae617820cac5b10ce20bbc304817c8327064c0becdb5055613dc6b28f0482e30bbc30480171c36019c21f88c71216143472b845511b21bd469181bd11ea108c73b81a901fa0cec16b415d813618ea060c09b00ee005c0338e1b018205c427a86f50df6348c33481bd02ba3a0c0be897502e213d437d86691d061bdc3498305013208544b4898d05ca1434129807d1bea066c34a417d9d0610fc0be4193868e28a20bec959066a26320aec4f50df219dc21f89c9048205744dd4171887e231c48588e90a1a115437b86930d4a011602288b88183030427a83d30df612444f940c1918e242c132890c813718e40b882ed002e019c06084f50dea348c0de86f70e9601dc036830704420aac04d872504d20eec2eb825904ae090c007409b887e13d437b86f90cee1bec33486e101360c0c4108d950b7616fc2a181931d0605f20c9c7b113e627ac0ca894682e3005c03380c100ee386c31c84f50df619a40b8819303761b0c21241bb89ea1be433b815d928e01c415386b481370574521809b1375064e0c9817d13e609fc4f5419389ea1bec334843f1d0626ec20489f282e327243618a84818301dc00b8e1b0181036e1a484a8818310fc22c86f70e9618e40e24077887e005c0338e1b05e201dc27a86f51a4606f406080db15720d1c51481a30616031c73b85ad01be14dc1d58d95055e247c55d844d03a5037e0d1820b0382019421b84e281b70bc4155822111363c2c1838f11027a360c0e6806501ee040c1938db506ba000c29640c1802e019c70d843f00ee13d437a8d23037a1bdc3a580df157229b41a38a1114522aec0d1830b018e39dc060835d0cc2036c00f857900ca19c4105814189fe064a06fc01700ce386c03b80df028205c403f81ba83ab01c418f85a48377005c70d807700ce037c0a0817109ea1bdc3a581bb131a25a4508898e8377068c00b807700ce037c18384f50df219dc1788071018e39dc07680fd01ee043c089810301c20a9c0938a83150a10c4284828510c601f20b8c43f143228ec0a48958828310fc19a823b15f605244c640df887e242c22a86f50dee348c3a581bd066e23d446c836f00fe06ea03bc43f002e019c31c817109ea1bd437b86fb0df2348c37086690cee06f403b8141100e2aec06f8a2903c620842a185450b762acc4ba819587b210fc03880cf03f2024c04b80b5032a038c28a833108c2167c1f3419587b20fa408780f10661050603b82f10556088444d8f0b060e3c4409e8e3101fa03dc1938db5086e04a417b4077802e019c0b884f50dea348c0de863900ee2aec53684b509ea10fc37a8d231452078c0ca897480ef0bc418381d50346083403b85230a3e0a2c0a084d683ab18e42c68017087e019c0b884f50df219dc37a83070df619a437382f1060636540ea8a7d12d214dc03880cf03f2023c058812f01da12a4087834901c23c820eac01700ce05c421f863903aa2bf40a4898e86c335ac07541d58606365413f8195130d05c631c843f121a05c447480df11b20c0c56f85b90b8623d41558221060e073444d80fd01ee10041be836082e309fc4824077841a068c18382f10d1601dc050817105b6080406181d4863f0c7c06742d78b621aca12ac3070556088478582eb1e2204f40e680f701fa03b46c18071021e0384340825505ae054434f8db4881306547674405936a1b0c4a943ed8542160211bc0f5029d055e2e1815683cb02fc200419588b21bdc3a582e70c32115437c86770df61a3c03885a5054e14d411b81e5032908e600b8066808b0b941538145008a06d404782c1047105ce4e086a714cd011e15585b11e16175c09e84010399005e00b8d1b02e6011c23183ed08120b84202827115911026005827113b51016228841f087a09c456043ed85fa0be4564425f85520a944b64155854a0552121c1a904a1082621e8ac082e7011c00b89031a922ac4104863515ea3ab473a86f90cee05cc73b4209808e002c4f4801715e60824578848b1a36114457a4209808e005c6a48ab10aa22bd42288e791206116c37c8677041202c41f6898484130c2c097817381da053c4c24155853e29ba0a7c0710542044a03cc02500f1012614d84f2808f005c024800b0c6e39dc2a48e13018e10142048047042a0822024c14f002e01240b98d4904be0b8412182bb02aa2b6a121cd490486097e005827113c905ce0a7843f08a20bf422d87010ca61194231814f087e114422d87010ca6) (ReplayFast.packedGroup 6 0x1400b8067009a1bd437b86f91a461d2c33b81bd104e2bcc558822105560c1c575890301a627a41748329069e1664244859b0a0e1a0412b80e104a2175c08783ad1471043e1ec804d0dee1b841f486f90cee1bd437388210b7216fc0e684ad01da1b442548249021d034e12a89848137001400b8067009a1bdc3a584b280970c6415489a2805f1684644401585d60c1c15582210d02175c12b8f111e16094409e802e800b10fc00b80d3002e001400a804b0c6e10fc31a8067089e013437a86a90dce05b40ef8e771c263af407685b90136054c1fd8e9b07aa0d7c396817113c60aec1a14171853e09d20b6c005002a012c00b86370c6a019c21f804d0dee1d2c37a869d089e0c6468e82a502da05c41b582fb076e0acc0b9826d13c505ce2e98ecd0a6e01f41b185dd024905c60b9826d142505b61998d8102e5054e50982d109b9012e21f80170096034e35f86dd009a019a025c017000a012c00a40a784e228d2025c63700ce012c31a844f087e116437b874b014e3a6c68e897e809718d4777844f087e116437b874b014e191437d864f0dea1a7413085d300da3b3429b8a2515362aac4788e9b07b20edc0f6807d0ada0adc15a80b5009638bc1ce832a814f3bbc21f809b066636040368a59063a288a036c5d3030e04947878ecc809b113c22c404b85f6107c159856b03d212040b640478d560aac0238f0480330bec6984015800a10fc00b80150032019c22784570dea1bdc37d86f90dce1d2c32786770c6a18dc0258e771c263af407685b900da36e411b8986809714cc108804d0d4e2c3c114850d009501364f989f10a120134025c0d319d9006600286350031001e0048007014e018200cc43f002a0e0422784570df219dc002818b00322aec11b898e8033001400a8381089e10fc22b86f50dce1be433b86370316005c02586f70db2006429b815309ba08dc4c64019861e3b347a382790b7217a42f1801902e214240be837f01da1c1473283f908520f541c183a082fb03a470f417189ba03d469b8afa80973bbc1c0804b0b723b3429b8170809710fc22784570dea1aa40be8a431576012c542417d887e113c22b86fb0c9e1bdc3a586f50d5205f40c88193009a2a0a0bec17d1481064e21f844f08ae1bec32786f70e961bd437386a903221fac5368a8301ea142429f850107f234dc30a856f07ba120c23984708323113c24e804b09b9062e77783810c6e174c766853702e20b340924171887e113c22b86fb0c9e19a437b86e10dea1b9c0b8884b14862c3c57e8a850a020f6464480e50b460fa40a4856d0ad60e7c6fa8223016a376c1fa4171809a05c20beca11143105c6541827f15f5012e07a804a82a7142403e415181ea012200ac005087e005c00a806711ea113c07a84590dea1bdc37d86f90d521d2c32786770c6e242c31a890d0a1232c415782b111720a84089826f031615ba085c2ff07d9034e29b8278802b001400a83090c6e242c284807d0a6e2e0a023c60b05d636d40d2830904423c440a9815106ca1004766802304ed005631a890c800b005c0028015008e019c22e844f0e02194c069810b06320a7c4f28421057618e426e414d9a3a057a085c0d3000a005c033845d0e02194c74d844f002a0534085840482bb06a4211414d800a117438086531d3600540b882a512e5042e226860905da057201bc14d006e289a069c005002a034c22e87010ca63a6c18c829f1301034e002845d0e02194c74d801501a60dbc322897281a7001422e87010ca63a6c00a80d312ca3604084c01b1369034e0028017008e019c22e87010ca61bec32786f70dc21bd4373844f087e00540b882a51002289c04e8d81056e0ac415a8aaf0c722ab42808a9d07b238bc1c480c11bea183c05a8109021631842548d3701a60fa425c8589066105c676c800482bf27941368a36808f00540028017008d053617d826d1a62275a023c36d087e113c22c87010ca63a6c460401b84420c1c1ae81a505d63c440234015800a10fc00b801509ea019c0d581790e02170c3298e9b0036251400b8005002a006c27a87010ca63a6c21f817902be0884176843f035616e415583071c62360c07b80fd029a25020afc2ed09ea1c043298e9b087e05e46c089510c1211340aec63901c5006e27a87010ca63a6c21f8d110a6e019c0d585c3003605744ab80df8616031c06f8e7682bb13d43808653087e019c0d585c3066a360426e863912fd006e176822102ba113415585b118ba226c12b83070035057627a87010ca63a6c0ae836f0c3a258a0aec4f50e02194c37a869d087e06ac2dc82fd013a0acc18c82950442226c17683071c62360c07b80fd02be0c9c0f38db5016210dc17b414d8e4a0eec12b86810bae1a7c12840e38b6205f462e40db864636d204dc2e3123e09ea017c30d1c610056002843f09ea05e43808653097a005474d8942802b00bc002801509ea1c0432984bd087e005c03381ab0b8618ec04d8e9b12cd026e03f843f1a2214dc27a87010ca612f404d8ec1056a1bdc37086f50dce11443038ed9143a0f6471783850182183c6fa81090162313c254409b89ea1c0432984bd0dee1bec33486e10dea1b9c21f8d110a6e1144303809d066a0ad418c8a9907b238bc04d80c10c1e064408480da8183023c1cd8410805f18e4002802f05c613d43808653097a)) (q (ReplayFast.packedGroup 6 0xdfc04580e701a1004606e801108ea0f8a027c63704220c3c305862507e2005c011837307ee0f342e881630716112c0bf85550ab60df402d837f1bd6032415f8c8f198633cc67880850146013c25d85890b8a065c05b86630e81042605882be808f00840e0804701be058c22482ef0c1218e40148c5d1622084427f8519021201f409c80bf018a04b4769847c827314dc05383cd08320cfa084c44918ba146429284ff0c722c440b1867507ee043403e80ab8a6e0df41ab8f14808f037c0e0810900ce058c31c804701c602ac21e8afa8213058c2248c5d0a32149431c867507ee0434181804715f60df41ab843d044e3c52055c303066a20846ca84dd0b7214dc18382ab00ba38c40f280a79e2a0f34489409d886e32ca011c30f1ac2205c2ef8101004501a6070811b07b201a2028c6090155011e19a8297087613fc62e40378d7e1b746cc88dc8043008406f8037008e0e0469f80290b32287463780e109b5011e01b8021008e26dc31a8a2702f210f450e404781be112430482ef0b6218d462e84ff08ba3b6437b8701052a0aa43498653008e27140a682e10479011e17e8465128100de01080df098a01440108047013a18d461b8036813b114419a8375087a0b844e6404781be11242d8863518ba13fc2928519052e011c22e8ed90df61c0414a829f0c9e194c2b7815f09aa04f43018083879a1062023c63500c630dc0a6402180420b8c220805101be3b0402380830702002c22781c508ba366c3af8ed90dee1bec15e84ff052a0aa43a5864f1cfa166404e80a7142e174c0be85370ada1354301844b015a287420c83d909de0e141bb40a7802a255a04eca37002a289a041c04700a2008422082e31d82020c06f89c5136e182c176844b013a010c22781c50ebe26e427f82ab0442061c0be8ded071e388c37f8f1904ad027603182711371011e09c802180a2037c0108a2505f60e2c02383810016113c22e8ed90dea0a5414f8d230d3a29d422584db05e21a0c1838aaf0c16174c0be84390a6e03640c5852307c5011e5128ddf186e0272010c051021200840b48047014d05a602880210c16042406f82ed08963b6422e8295053e1bec51a83210c9e08840318ded02fa0e3c71185370dfe15ac12b84ff1e3104260108109008e3b6414f82a912fd042601082fb05da117437a87010d3a194c2328d1d0632278c14a8ded0ba605f429b818a80a305a40dd80df00a218d40848a23155a0bec22884c513a605d454c410988920aac11085b10052195a028c0df00a205a40dd8aab14ce0aac03182fb0086113c0b18b45087a366420f870105c2194c5098e9b02e6011c084417384420c1c56f85b9051a360c07b8065014905a602881bb02d22aac539829f06321afc36e81730c6a2ab20b9c451074505a60b480df005218d40b98a3314d2347422886bf0dba366452c4173986e347413689e082d309c456c405180a206ec0d08a23055605a42e9817283430bec22086111b021adc35f869d0dba013423d80430702018c6b089d3155a02c40be85371ba905a6220861100c6010c02687010ca63a6c6cd82fd12c901a640a83b880a306ec26e80df037601a4308829f026e071435d8043070219dc10881cb0c4a0c3c0bf83730ba214dc02888e307ee058c1e6837f149203b46854051826e0be414f8df108820ae424481c50d720b8c30280510bfe04dc35b869d038a0e0406f8169129e05846614169872a058c1e68059117a3162028cbd519823374028816904d6162433781a107b5072e308863a838b113c17c82e308820a7c127406980d229cc31b833914ed070631d81bb879e037a0d2c5e91d99055610c81a48183055406041b78162100413b41ab92de08644bd41a7816202e2077c19d04da398407740c188863c741338429018106961528d3b1a6100ee17a844d190a00ea0cac2d50327089429c4145828a32ea0c8c61f1a2d062e0cd85dd1b6d05f61848b8282e70c246c181cd1e1e18ca0b8c5110d4e3a743a8416d885616fc2dd84ac821f111c0874153813214340a9862682af358408081ea82ab110c19784ff0bca0fba0a9c41b0395053e095835a821f0bec26c40df809618d406f8005002e010c087814f04e22bca0a7c00501be005c021810f0882013437c86770e02194c09b8903046e2612087c44f158e2ac42ed87010ca63a6c4bc40d181a23b3206fc04b00f60bb43058db50ba6061c0928ecd03f63c3a03dc04b0c6a001400b8043164e013437b87010e96194c259825f0631011e1558221008e1aac0d38f0b0b560f92025c0050036005c5978af50a9a013438086530095006e03d801b000a005c03380e3158a2ac4104800501c6043c17e8017009a365438085370a82194c516846501bd043e0aa8ed881bf037c4ed40e388a20c042e1810f083a2b7a00dc07b029e182422682f502a6006c071415380f6001411c815304be3b620a9cead000a29ec578804d0dea1be46918677066e28e44818e7701da18fc4c2414f8c7601ee31c8b2700f5043e0de80f502ad026e32e814e80f718e400280170136043c5978b37009a0b8c37b87010e96194c73e8f3b0b322b24183807b05da0aac11080150d02175c12b8a0104a209b41d68a5280f7001403d410f8136001400b8067009a1c0432983391d36268204dc00501362bd2069c75b0c9a34da04dc09b05da) (ReplayFast.packedGroup 6 0x4c76c82a912e5006e00c80110026005c47988eb08a201dc6cc4019802e18ec0098005002e012c00c80270026004400280170096006c03380e3006e29b2013c011002623a200dc017150d00666a4801c802319140dd801908a2004422084590dee1b84173834f09fe18f43088013002e012c0028afb091627ac1c082f1034602b426d81db093200bc01f8003060a0d82008c01908a2004457e80e51b321be433b890d0b4a263a008c6390022006422880050036019c0228abb1d862bf4013845a808b004c00b804b000a007618582f50c12112c1c583cd1cee029c0d98439020e03fc0b38579020a0f7c78d849b0765006e0088019002e012c225800507e2126455d84dd1566182400e85990ce213fc03e85370716031c3238e7680230014008801b002e18ec1f88005002e012c01bc15b018e39dc0f980fd01ee10040828025042a020c0cb401b80360064228800511ea24140138d988037006c0028d4906d9006e00b804b000a241400e84cf0b321bdc34986a5121a056c33888c709fe011200cc019002e001400d8abd15fe1174013c6f90cee311c024401b800a004400b8aff089e005c04289908033005c48740119a92019a002c01100360064228800508ba1c0432984bd147602144ac401b80321144002801111b200dc25e4019800a004400b86451489001622e801700960f3c00c845106061bd4691862b0a86151400887010ca612f419b86f90cee1bdc3708693002e012c225838b003600144218afb087a18f40728b0f0c12131421c89f107ae067417283eb07d216642ce85a30ce212b427f86c7036a08d42ae84b68037006c31c801906061144008806903ea009a00dc01906061144008801b087a009c19a890a8037249c05e89048033004400c863d002e006c57f401980b6004400b80190c722c4c5a382fb05be0a940728621049500760728c6e8033016c00880170032191458940198c12005c025844b00220e2c262843907ae007403383cd002e004422e86fb0df21c0433486770ca6006457f8ae901ca157416c829b0162358455e401d802e007421e864515fd007600b804d0dee1bec37c87010d261b8432786770ca6006457f8b1113ea039463783e9033a0b942cc859d00de19c427f8091036a15ac036853b0a7e0444078801c80b7005c008890f00370bec3204017802e004410d80de802f191402d801708960dcc31b8635061e08bc305838b003606cc1ef81cf00d2029406e8afa814b112c29b845d00fa1bec27f866901923c6c1e18d7f067a049c15f82cb0e8901a6486863d1209016e033863501a2113c117863700d2037c225838b00360f5c05280c300b6122c4f540c38c6a113c03480df1d86116437c86770df6193c33486f70dc22bf407283e9065a030c0a88aba8187112c0be85370ad613fc1dc80a901950296225801b061e182c17884db015a081c06c80a507c616446bf80330b2a3b3478d82db079a0f0c0df80c281bb18f458740d1921a016c48240cb811e028c0db80ca8193023c05480a30212032a037c06f016a07e204dc09b0215030e20c8196805f2aec0178ab2817b0b7c1ba40b78e962842055c2df0da5013e222804e814f157c237402f888a00ba04ec30701f5021e0088a20810b10f40a4407f8d3603aa03dc4c500fd01b611a823318dd01a657d805b161d01764ea833913ad016e09a84ce80b3168475f404f8b42021c6d883ee808f0a8c1014029837a0c6c2c7401381be0f3c1178011002600a40c3812902c61282014c64b0b6218ea009c22f0022004c0148246802708541178011043608bc008844b02c618ec2d88c5d0052149402c863b089631742928013005216c40b1804f045e0044185822f0022065417683f10832020402d8159052a097408d81c7032e038422e86f50df2348c33b80470222045407a807511ed016605e80c302b211a2009c22f0022031c02783f1045e0044185844b02c607cc31d85b118ba00a4292805d0bfe17f40ac84690026016473b8e65076101762d882ed00b705640c88f050325013e11780110042019a023c8b7037a2302010c30b07ee058c1b881f3057d006e305873c800b0e5c0024011837600440108a190036001451c401b8036011c5208067089e0c3c30586351486122c4dd806d02fe013a023ca4100160dcc31a89bb0cda14dc5218ec30391006e522804b11b2290402d806708ba1be433b86f70e961b840718a29060e0bb422580470036182462e8db509fe149428c8ed300fa04f429b80a700b9016e5208451001619d403189bb051e122c521844918ba058c1fb84ff0a4a14641a680ab0219011e12a895880370aac1108307148611044dd866d049a0d3c2cc84ff05da112c340809d00d228ea008c0470022008400d807b089602b426d800b0c6e2a0c1c5860b087203641f18d7f0b920ee40a08ecc808f0044010801b0c6a27246ef8a85088218dc541848b0a16113c6938a7f0a6e0dca00dc01100422a1c00d8a83066a10f453e401b950e0f3c00d4011808e0084187860b0022002c036817f01be013e17681630716112c05684db0872039c6fe837d07c60dfc16d84670e0a0f346bb84190772070c0df8eb9032e22e2008c0df009e18d431b801108960e2c176860b030e0aac6f6817d0dfe3c14711872f1e3100461c5860b089610e40b182ed061e37f416d801104ee)))) (q (q (ReplayFast.packedGroup 6 0x40f481e3019605242ac84450375008631b8012800f004c31b8007017e031401083f702060182010c007018a02fc0098eef00460034000833b0462078c06584db02620752003c00103c6004c777800103ce008c0f482ff04ee0c3c006814b02ca058c00381d50262032a009c0131cee352401080ff0002076c03781e903aa0a7c0fc8607006a015c047814b02920b8403a81e3062a143435c869303720b0416182150ac501d6009800103b600840ea8d4903d20a7c0fc8e7701fe00d402b814b0292018c035c6390195018e17081330629015e00081d505da049c0e3843b00220b8c18a86b90e96186c35384ff04121a2c0a4403582361f8419d4013800200d40f381db0cea004c22681c70b62317404784ff099605242e081d102960d5c192825a8027079c01a81bb03b60bb403181e9068a01bc008813705c6111435b86b90e96186c02b8127011e01ac0a480130b9a0f3c0f1406b87ee018c26d810302ee0824755806a80af00440dd844503b60b8c03181e9026e1ae43a5861b053e1af434781e70896048c0ea820903b20f440a4805b01b208340b08075013d00d603181e903b60a7c03781e7006a113431c8c5d03c613fc2b4403581d206ec17680e100c607a4008813705c6111435b86b90e96186c27f805703c608242a085cd08960f342978149033602b401a8d9680af018c0f48137053e1aec33b83d100b6077406c40558a4a145a012c0990a221a64122400d801a18dc0ba400d801a0dcc31681c4801b076c004813d0aca0094000815b001a139431d402f80ae113430b8351082e03e40a58cc9038e035403f4025898a062c0da8001092a056a004c1db0002056c1728009038a0a6c0128085036a039401780bd02a617340bf8673079a15740bc402f83b600040ad8565004a18ec00481c5010a126403381b501ca00740bf80990a1a0a6408440258012076c000815b038a00360f68495036900262b280090c7600341128d60801b076c004818b0002056c10e80668013076c000815b035e159401d8635010a00240068025042202f42a08145021100960d78e77018e009410a8204804b07c413e8cd90211003600482f50c120c1c16d800d1cee031c1428484801b0bd4183860905b6085c0048635010a181c0ed800102b60b940d78565042202f40ce854106062f940d380b4801318d4042860705ea182418381db0002056c17281af0a6e002405880c7011602f416d819d0606015410b8427017100262b281af042a0c1c097853703b606bc000803b016a00240d4800d004a04240178d4a801313e400440b58c6a02146b0806708a60c1c09781af03b6000401d82f50c12056c1728191050a0b6c1418201042e02f4144830300aa045c08c8beb17760ebc05a85bb0b7e140c05d4009835e388c0d681c700123732112c3c302f9088e17d84c8843b09fc0da420d85d618c4264859906a503ae1f080ea831b3a640c640d388a6034c37441e182b205440f0815e841707940e98495010d08260f180cb0a120752090c6b90d761d2c33b811101c2136c0e381d50522032a028c0010316056c10481c50c72039410580510241082e000820d02b5082624c820a824305d40c5844d0002056c262812102fe031c22180bd1912166431a867104460212028c00102b606d41f88209031601440bf8443043a32242cc807b0c6a18e433880bd010a05d4111c4ff08a6395a10ec1b50002056c072820d8dca19f42d28108841707b40424209800209fc0ad420382f2012c068829d039106ae1718654800b00140d541fd800a12920fdc005050d07e6002886883eb001429041f3800a3b2a0f6c0051aad07ae002881083d3001447d41e7800a23820f2c00514c5078e002893483bf00145a841db800a24220eac0051235074e0028a30839b001453841cb800a2b0a0e4c005157d07160028ab68387001456a41c1800a2b5a0dfc005162906ee0028924836f001459141b5800a2be20d1c00514ad06860028b40833f00145a14197800a2c5a0cac0051601064e0028b4a8323001441d418b800a2c2a0bfc00515dd05e60028ae482eb00145844173800a1fd20b8c00513a105a60028a8e82cf0014476415f800a2a5a0adc005150105660028aa482a30014553414d800a2aa20a4c0051199050600289de827b00144f74139800a281209ac00512dd04b60028960822b00144a6410b800a25ea084c005131503ee00289ae81ef00144d840e3800a269206fc005133d037600289ac81b3001445d40d1800a265a065c005126d03260028a4e8187001453040bd800a28fa052c005167d02460028b1a810b00145864083800a2d4a03ec005166901de0028b5480df001449c406d800a2992034c005163101760028b1c80b7001448a404d800a2a22025c005148d012600289f6808f0f1c1fe4037800a00da022c005155207f45aa4037833e2742017c00513de37045404027800a357200dc00515ca27dc5448047132d00660028592802f00144768acb126d004e0028909123605c44664011800a0b22000c0050001002e0e9810c800b005c02583cf003200440098005004e0bf422e87010ca6119400d800b1a9234744e3401b804e006417e801b08ba1c0432984651d36004400980170096001403380e3005e017401b89c6805f00440098017009600140ad833912e1009e00c80170022) (q (ReplayFast.packedGroup 6 0x1af406686d70162313c1b44023801a001c009800b0c6e0f4402b803500460a9401b802f034100de006800b0c6e00d421d8037036e016403e4037801a001c009800b0c6e0f4402b8035054a0b7c039843b085e008c01b81a30caa360464a80210d7a02c40ff86d707960e7c1a48368806f039419785a1028d00d6003800b0c6e0f4402b815b031606d40bf80e5065e013a011c023017a0c0c042402581160094011c2fd05f601b200ec00d001618dc1e88013000e007421c80370046040402b808b03e6009601a8151010e057c0b4802502e100d60458d31054a1ae401c869301ca00d2011c00d0026002c31b83d1000e00f404780570116008c0ff403d80260034005863707a2006c0038127058e04bc058805700e6022c01180cc806f0e4c00d82f10032049c09d82f306b20f1c20582cf057d00c604080b4803b006c21983e1003a0bc400c812706fa351c081401d80260034003800b0c6e0f4402b80730116008c06680b11bd2101c00e4023804e008633486bd0cca1d2c18b82fd008900760068013000e002c31b83d100ae022c013807300360f046b0812f03e60b1c093808f019e19a435e831680330bc4506400d879e002e0098007001618ec305830f001a17441b98d1b0a6e008c00e85ff00320e2c2258deb13fd006601082a500320c6417d86b90186079405b80c88033008469886b70d721a743a5803103ca055c00c402182a205a40ac82e30df900760118013001618ec68d800d0c160dcc2e8800703ae08fc0c081f3004203b400e84070872112c00c8d810d721aec3a58677006207340fe829f1a1500c6152816b014a28440db4019812205440d08019005f0b7c333401d801618ec2e8823f01fe001c68d81d7004200340f983730302133429b801b199210340e7842d003a0b7416582f1005e04140948317011a1ae435e813b0e96193c19e80371e3607840ce84ff00a615ac0ef402f87aa008e005863b06e6155468d800d0ba20c3c00d800707e20d7c1a88417079a185c1c68cc91c0604043a4842d039e1a5c0f9802108fe007416e82f1062e14cc0fd82110d7233d46748cc70e960d2c01b818501dd0076080830f07fe049c0a58e228017006c003860905ea071c005830b1cee352407c814b003a00f40118351082e332411682db0e4a022434b80af006214f2011c0070016352400e83d48017006c0e3844d0c12002c1c580a3015206cc09d810506b20ed413986710bc6104a005c00b07aa1754236801b038e0bd40038417005e185c6f18e050202053a005c01b038e0bd4304800700160f541a88417005e33242a78211004604040958129045a0b6c7028e230789008e20b80791939002e00d81c7089a03e465c822b1daa0e44005401b80460c1c00382ad003500e604580270c4100d60d081a3036e091409c401b80460c2c183801b1ab2004c0038207006a38346c4803383ea314c03982028037008c00d85fb0bd204ac209401b800e081c01a8e0d00460c1c187830b01c2006c31d83cf0c86011c31d858706f1006e011812b004600d4083830b000e18e4179832501d600cc01f83d5098a084400d40358046001c1a8841702560bcc20983e10bd201fa011c0230066010401a803906a20f4429e8cc909da1a5c2f985e90c2e031431d81cf034900e605c8007007218dc0304039817205e4003809f00d20c6435e864f009a06fc18e80910c6a01740168035004600e402083d501760e2c6a68cc909fe01542b580a70a82012a05cc03500460104019835f005a02e405d84e081730d7c00980b9006a008c01c8033000e17cc06083571cbe02fc33883c9034a18ea060c0130bd217f420981010181031609484770ce1030603981f518cd02e601a8023008200cc05c858309c102e60098023006600d405c80ba817f358415681f5188902ee1e0812f023e35d205cc07316e100d620b802d082e008c0708007006a358409780ed080602e40268179013e072408886770d76163a05ccd61008200cc00385fb016b0ab40fa816e8117062c05e81b502fe009409e4035823e00d2023c04d02f206fc0e48a2b01220b7c2d08154806b011c20b8023008200cc0708013000e00d42fd80c70426022a04fc04d054a05e2045c379009a05e402580d1054a0b7c17d807103ed00d608e8129018e008c01c803f000e081c01a84e70c0217bc275817b082a382c1ef835b03ea0a4c086820f09ee098c0d88140806b18dc05884170046010401980e10026001c01a83d7079e18e4045401b86f2006a045c0570116056c0c583670369022e039809f011605340cf807d054a1684197816f0bf231b204fc07302a20a9433c855c81170bf41718621055201d6152813480af01340bc81bf00ae0172030c04d02f206fc02e863900af15f4048403582520bca011c00718e6373407582bf023e008c35784170059008e00380eb1b9a12fc01686ca8043082c0d1401383b6004c065800702ce0c740dd4013800e059c0ed82a505be18d403782fd037603940098e7703ce0c4c35b86b91a46008c0ea80350042016a01ac6390c2e078c2dc8c968047001c0b381db054a18d40098e7700de0bf416f83130d6e1a740f384c50c7205240f1813f0b9a02c46b081e880431b6437080c08027001c0b380ed037603940ed863500de0bf4152867b1a61001e00986350042001c0098023001a) (ReplayFast.packedGroup 5 0x6ec00185990b62063c065400383b601bc00181e7003e002c00b801502920b841ba801b0c72032c08783cf03a9000e00580170556088417683050e4a0eec2eb800b002e0aac176822104ae000c0ae800f01fa13f200bc00706da06ec00b80cb088a07a400e81db0c6e006c2ac8149004207542578290804307a40ed829f002e032c17180f5004602b40908314803b01bc00e801b002e032c010800a803b07a42b280250d6e348c0de801c804b005c06581db026e07a200bc1e90c6a076c037800d0b8603d406981ba8017076c0b381bb0016006c18e806a8017076c0b382a505be00cc03782fd062a00cc037801f03b60bf42b280250d6e1ae4691874b0c5600d400b853703ce002c140403380661ae43a58635002d00ce0ed8e9b01b100960ed816705be0a94012806f05fa00cc18a86bb0cee0d540dd4025804a18d406540258c6e006c019814903b6059c152805f088e0092019c14903b6059c15281e70066006c0c180cb03b6059c152821f0d6e348c00d80350c6a01ba01ac01f0d0500ce0ed8167054a079c10f86b90e9618e400b402982f207f4019805d006a07240148007032d00d602d8001006601840fe805b000200cc02e82fd1a621adc691801b0c76002c03387db009601ec024803b042a0344040848e806718d404881fd063a06fa018c03105520a9c0ad403180ea0422017c4f9031100b674281c6804f0bf4031402584360752011c2f903b50086308800103b607a4171829f05f20c4435b8d230c6e01bc0de80070085007e229801e8023004431c801a8023070c00881510042006c24c863700ed00860038192803f001c1b6401d8016019a00dc01d0036020c0ba81e302b20bf469886bb0cee037400980a4803b05d40f1800102b218d40ef831d0149006e00081e2801305d4004813d03b6007430881b500a2006a00ec175001202cc09e401b800e065200cc18b019600040a88e9b0d7619dc0d0801381ca1692006c067000f001c31c800a800f002c31b83d10036004c003800d1cee352425a80ed00ae01cc04082ad03ea310400c815b01ca06d200cc02703f20c4435d86771a150036005863707a2004c003800d003a006402b8025077e004c006842d00160f44003801f0202052c2bd8575031a00c200fc40f082a17c42ec8d15010215ec019401980160074006863707a2006c009800700ae00941788019024e02741a080a100420ef40d98439003e0f7c1ac83a909d600c2010c01b05e2049c16984370045007600583d1004200b400e4023803600640a58cb906fd00860038013001618dc00683d100ae01cc2178035004605440af814d02d20b8c197861d0042))) (q (q (ReplayFast.packedGroup 4 0x5a006c067000a0c1c0018031021204d406f82df001a006c18c86b70d72348c349874b052203ec31a80f70fb6114c0968acd018e01ec29b8115042a1bcc129400d801a18e407d400d802a0422002c005001a042409a810b0b1e1adc354800700ce0dec31b80f6801b001c002806700060ab4018800d096a39dc0638557012a161c06b400d80060044006815b038a02f410c809a802301c42b2801101da03cc07a80f11cee07140e681eb0396074c22380ab0d721af431b874b0cd2070466580cf19be143c2828093012e05b2006c0710aca0044308803103e6050c011400580620ab4001800500e23abc0018071042a00a41098319004239dc77786bb011e03b431d86770059001600d8031021204d406f810b000a0c6416f82f90d6e04c407d802f042a084c0068eef01ed00360f7800c805f348c08482f900362f5c5ea80070ac2019c09687db0c6a03da014c009042500960058112804734c418882e302a100862588318803f0d7c26f401d86d200a200bc2a9090d0056071831d0269003e00c80fa801701cc01440018002000e0ed801700160bb40dd80030c1637b431a8637030e0494065801b00ca111400780e901ce0c9c06d814903ce142c111400f8016005c15580030ba60bb46f682210d021a842d5802f1d99000e0ed806f0016) (ReplayFast.packedGroup 3 0x6ac35e84f10a1e1a3c230848d0c921c3c00f81f700560662007c169000601c41ea86390c6e05440a6844705fa337c30e81ab00421af435d839f0dae19dc00e83f300490026001800d006200240bf83190d7619dc00981b68013003403380050012000c31c800f00620c6435d867700e232540588307025e03b41e88024801f08740c54009801a019c00280310036002431d800f02fa142422382e709250026183844d05ea002431a82f5089a006c0018011017a02143ed875b0cee004c0da4011800601c418c8c9500421aec058808f0cee049c0708eb5002d0026001807100120c6401086bb011e19dc09380e1188e)) (q (ReplayFast.packedGroup 2 0x204006821b1b120022006c0050006002c040863b098a0854004c03118a617fc62c4007879a00160008007000600340388067000a0c1c018800902b605a4007801300360c6401086b901321d2c0b8829105e200642268010802705cc2b286390c6e05440a6844705c60bf466f861d004e16ec2df82c51d7e) (ReplayFast.packedGroup 0 0x8005079e001400180070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25472 : (runProg 6 (evenMask 217) (s25472,get4 s25472 0) p25472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s25472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,Z5480,Z1195,Z1195⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4668 u106 106),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1400,(R (R Z5603 u96 96) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2523 49),(R Z6985 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨(R u79 Z557 79),(R (R Z4849 u72 72) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1566 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2737,Z7691,Z2737,Z2737⟩,Z3764⟩,⟨⟨Z991,(R Z5362 u84 84),Z991,Z991⟩,⟨(R u104 Z1863 104),(R Z6056 u24 24),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2882 104),(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4513 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z5516 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2301 45),(R Z6633 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u78 Z281 78),(R Z4704 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u12 Z1421 12),Z5639,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2556 113),(R Z7273 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4875 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2775,Z3823⟩,⟨⟨(R u29 Z1057 29),(R Z5388 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),(R Z6208 u44 44),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2965,(R Z4297 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4536 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1337,(R Z5538 u96 96),Z1337,Z1337⟩,⟨(R u45 Z2332 45),Z6753,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319⟩,⟨⟨(R u103 Z342 103),(R (R Z4798 u72 72) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1477 29),(R Z5673 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2603 113),(R Z7567 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5313 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z5845 u106 106) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2796,Z3857⟩,⟨⟨Z1127,Z5427,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6404 u24 24),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3017,Z4356⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4600,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z5577 u112 112),Z1360,Z1360⟩,⟨(R u49 Z2505 49),(R Z6827 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨Z459,(R (R Z4821 u72 72) u112 112),Z459,Z459⟩,⟨(R u29 Z1502 29),(R (R Z5710 u96 96) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2650 u60 60),(R (R Z7645 u24 24) u44 44),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3708⟩,⟨⟨Z941,(R (R Z5335 u84 84) u112 112),Z941,Z941⟩,⟨Z1821,(R Z5981 u24 24),Z1821,Z1821⟩,(R u103 Z2833 103),Z3886⟩,⟨⟨Z1160,Z5450,Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R Z6472 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3051,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4470 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1199,Z5495,Z1199,Z1199⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z226 65),(R Z4675 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,(R Z5612 u112 112),Z1407,Z1407⟩,⟨(R u49 Z2527 49),(R Z7095 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1592 93),(R (R Z5743 u96 96) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2748,(R Z7734 u44 44),Z2748,Z2748⟩,Z3773⟩,⟨⟨Z998,(R (R Z5367 u84 84) u96 96),Z998,Z998⟩,⟨(R u45 Z1880 45),(R Z6076 u44 44),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u49 Z2895 49),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4518 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R Z5521 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2306 45),(R Z6648 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z291 78),Z4716,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u12 Z1430 12),(R Z5646 u112 112),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2575,Z7323,Z2575,Z2575⟩,Z3572⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4887 u72 72) u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5801 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2779,Z3828⟩,⟨⟨(R u93 Z1082 93),(R Z5406 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z6252,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2970 u60 60),(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4540 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,Z5547,Z1344,Z1344⟩,⟨(R u109 Z2363 109),(R Z6794 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3328⟩,⟨⟨Z354,(R Z4804 u72 72),Z354,Z354⟩,⟨(R u93 Z1485 93),Z5679,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2613 113),(R Z7574 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨Z901,(R Z5318 u84 84),Z901,Z901⟩,⟨Z1765,(R Z5853 u112 112),Z1765,Z1765⟩,(R u103 Z2816 103),Z3873⟩,⟨⟨Z1134,(R Z5432 u96 96),Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R Z6424 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3026 124),Z4375⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4604 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1374,Z5583,Z1374,Z1374⟩,⟨(R u113 Z2509 113),Z6833,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u78 Z502 78),(R (R Z4827 u72 72) u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1509 29),(R Z5716 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u124 Z2662 124),(R Z7655 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3719⟩,⟨⟨Z954,(R (R Z5341 u84 84) u96 96),Z954,Z954⟩,⟨(R (R Z1840 u40 40) u44 44),Z5992,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R (R Z2862 u24 24) u64 64),(R Z3995 u72 72)⟩,⟨⟨(R Z1170 u24 24),(R Z5455 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2158 u44 44),(R Z6484 u24 24),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u128 (R u124 Z3083 124) 128),Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4493 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5502 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2238 u111 111),(R Z6573 u44 44),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3158⟩,⟨⟨Z250,Z4688,Z250,Z250⟩,⟨Z1411,Z5621,Z1411,Z1411⟩,⟨(R u49 Z2532 49),(R Z7112 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3527⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4861 u72 72) u106 106),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5749 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2754,(R Z7776 u44 44),Z2754,Z2754⟩,Z3797⟩,⟨⟨Z1005,(R (R Z5372 u84 84) u96 96),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6144 u44 44),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113),(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4527 u96 96) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1316,(R Z5527 u112 112),Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3246 128)⟩,⟨⟨Z300,Z4731,Z300,Z300⟩,⟨(R u29 Z1469 29),(R Z5654 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2579 49),Z7390,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩,⟨⟨Z830,(R Z4892 u72 72),Z830,Z830⟩,⟨Z1729,(R Z5807 u112 112),Z1729,Z1729⟩,Z2783,Z3842⟩,⟨⟨Z1114,(R (R Z5411 u84 84) u112 112),Z1114,Z1114⟩,⟨(R u104 Z1962 104),Z6272,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u124 Z2985 124),(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4548 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,Z5557,Z1350,Z1350⟩,⟨(R u45 Z2385 45),(R Z6811 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3337⟩,⟨⟨Z406,(R Z4811 u72 72),Z406,Z406⟩,⟨(R u93 Z1490 93),Z5697,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2617 113),(R Z7633 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨Z926,(R Z5325 u84 84),Z926,Z926⟩,⟨(R u103 Z1796 103),(R Z5864 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2822,Z3877⟩,⟨⟨Z1140,(R Z5438 u112 112),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6440,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u124 Z3031 124),Z4386⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4619,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1382,(R Z5593 u112 112),Z1382,Z1382⟩,⟨(R u113 Z2513 113),(R Z6863 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3410⟩,⟨⟨(R u12 Z516 12),(R Z4836 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5721 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2682 49),(R (R Z7670 u24 24) u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩,⟨⟨Z979,(R Z5350 u84 84),Z979,Z979⟩,⟨(R u104 Z1851 104),(R Z6004 u44 44),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u128 Z2868 128),(R Z4015 u72 72)⟩,⟨⟨Z1175,(R Z5460 u96 96),Z1175,Z1175⟩,⟨Z2189,Z6500,Z2189,Z2189⟩,(R u124 Z3088 124),(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z5510 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6588,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R Z3181 u64 64)⟩,⟨⟨Z263,(R Z4696 u112 112),Z263,Z263⟩,⟨Z1415,(R Z5634 u106 106),Z1415,Z1415⟩,⟨(R u113 Z2552 113),(R Z7181 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4870 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5779 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2768,Z7844,Z2768,Z2768⟩,Z3811⟩,⟨⟨(R Z1015 u24 24),(R Z5378 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1930,Z6184,Z1930,Z1930⟩,Z2946,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4532 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,(R Z5533 u96 96),Z1328,Z1328⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6692,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4788 u72 72) u84 84) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1473 29),(R Z5659 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2589 49),(R Z7506 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4897 u72 72) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z5838 u106 106) u112 112),Z1736,Z1736⟩,Z2789,Z3852⟩,⟨⟨(R Z1119 u24 24),Z5419,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,Z2999,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4552 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R Z5568 u106 106),Z1356,Z1356⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6822 u24 24) u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨(R u65 Z441 65),(R (R Z4815 u72 72) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5703,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2638,(R Z7638 u24 24),Z2638,Z2638⟩,Z3672⟩,⟨⟨(R Z932 u84 84),(R (R Z5329 u84 84) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1809 103),Z5960,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2829 103),Z3881⟩,⟨⟨Z1145,(R Z5443 u96 96),Z1145,Z1145⟩,⟨(R u45 Z2084 45),(R Z6452 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3035 124),Z4399⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4656 u106 106) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1388,(R Z5598 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2517 113),(R Z6971 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3436⟩,⟨⟨(R u79 Z551 79),(R Z4843 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1554 29),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2720 113),(R Z7675 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩,⟨⟨(R Z984 u84 84),(R Z5354 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1858,Z6020,Z1858,Z1858⟩,(R u128 Z2875 128),(R Z4027 u72 72)⟩,⟨⟨Z1184,Z5471,Z1184,Z1184⟩,⟨(R Z2212 u44 44),Z6520,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3094 124),(R Z4451 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4466,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1196,(R Z5488 u106 106),Z1196,Z1196⟩,⟨Z2224,(R Z6541 u44 44),Z2224,Z2224⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4670 u106 106),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1402,(R Z5604 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2524 49),(R Z7017 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R Z562 u76 76),(R (R Z4850 u72 72) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5739 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2738,Z7699,Z2738,Z2738⟩,Z3765⟩,⟨⟨Z992,(R (R Z5363 u84 84) u96 96),Z992,Z992⟩,⟨Z1868,Z6057,Z1868,Z1868⟩,(R u128 (R u104 Z2883 104) 128),(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4515 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),Z5517,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),(R Z6636 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3209⟩,⟨⟨(R u78 Z282 78),(R Z4706 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1424,Z5642,Z1424,Z1424⟩,⟨(R u113 Z2557 113),Z7285,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3555⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4883 u72 72) u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5797 u106 106) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2776,Z3825⟩,⟨⟨(R u93 Z1070 93),(R Z5389 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),Z6212,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2966,(R Z4298 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4537 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z5540 u96 96),Z1341,Z1341⟩,⟨(R u45 Z2334 45),Z6766,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3320⟩,⟨⟨(R u79 Z343 79),(R Z4799 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1480 29),(R Z5675 u112 112),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2604 113),(R (R Z7571 u24 24) u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z883,(R Z5314 u84 84),Z883,Z883⟩,⟨Z1761,(R (R Z5846 u106 106) u112 112),Z1761,Z1761⟩,Z2802,Z3861⟩,⟨⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6408,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3018,Z4367⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4601 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1368,(R Z5579 u112 112),Z1368,Z1368⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩,⟨⟨(R u12 Z463 12),(R Z4822 u72 72),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1504 29),(R Z5711 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2651,(R Z7646 u24 24),Z2651,Z2651⟩,Z3710⟩,⟨⟨Z943,(R Z5338 u84 84),Z943,Z943⟩,⟨Z1822,(R Z5984 u24 24),Z1822,Z1822⟩,Z2835,Z3939⟩,⟨⟨Z1161,Z5452,Z1161,Z1161⟩,⟨(R Z2133 u106 106),(R Z6476 u24 24),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u128 (R u124 Z3079 124) 128),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4471 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z232 65),Z4679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,(R Z5618 u106 106),Z1408,Z1408⟩,⟨(R u49 Z2528 49),(R Z7107 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R u12 Z579 12),(R (R Z4855 u72 72) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5745 u96 96) u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2749,(R Z7748 u44 44),Z2749,Z2749⟩,Z3774⟩,⟨⟨Z999,(R (R (R Z5368 u84 84) u96 96) u112 112),Z999,Z999⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6120,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u49 Z2907 49),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4519 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),Z5522,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2312 45),Z6656,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z292,Z4718,Z292,Z292⟩,⟨(R u124 Z1443 124),Z5648,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2576 49),(R Z7332 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4888 u72 72) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5802 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2780,Z3829⟩,⟨⟨(R u93 Z1083 93),(R Z5407 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1951 104),Z6253,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u124 Z2976 124),(R Z4308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4545 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1345,(R Z5552 u106 106),Z1345,Z1345⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6806 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3331⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4807 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1486 93),(R (R Z5688 u106 106) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2614 113),(R Z7575 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩,⟨⟨Z906,(R Z5321 u84 84),Z906,Z906⟩,⟨(R Z1786 u39 39),(R Z5855 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2817,Z3874⟩,⟨⟨Z1137,Z5434,Z1137,Z1137⟩,⟨(R (R u103 Z2029 103) u111 111),Z6428,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u124 Z3028 124),(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z139,Z4608,Z139,Z139⟩,⟨Z1375,Z5586,Z1375,Z1375⟩,⟨(R u113 Z2510 113),(R Z6841 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3397⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4831 u72 72) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1531 93),(R (R Z5718 u96 96) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2665 124),(R (R Z7667 u24 24) u44 44),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3722⟩,⟨⟨Z959,(R Z5342 u84 84),Z959,Z959⟩,⟨Z1846,Z5993,Z1846,Z1846⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4002 u72 72)⟩,⟨⟨(R Z1171 u24 24),(R (R Z5457 u96 96) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2159 u44 44),(R Z6485 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u128 (R u124 Z3084 124) 128),(R Z4425 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4494 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z5504,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R Z2240 u111 111),(R Z6576 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3176⟩,⟨⟨Z251,Z4691,Z251,Z251⟩,⟨Z1412,Z5623,Z1412,Z1412⟩,⟨(R u113 Z2549 113),(R Z7113 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3528⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4862 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5752 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2756,Z7789,Z2756,Z2756⟩,Z3799⟩,⟨⟨Z1009,(R (R Z5375 u84 84) u106 106),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6148,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),(R Z4273 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4528 u96 96) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1321,Z5528,Z1321,Z1321⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3263 u111 111)⟩,⟨⟨Z303,(R (R Z4785 u72 72) u84 84),Z303,Z303⟩,⟨(R u29 Z1470 29),(R (R Z5656 u96 96) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2586 49),(R Z7489 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R Z5809 u112 112),Z1730,Z1730⟩,Z2784,Z3843⟩,⟨⟨(R Z1116 u24 24),(R Z5413 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1963 104),Z6280,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u124 Z2987 124),(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4549 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,Z5558,Z1353,Z1353⟩,⟨(R u45 Z2394 45),(R Z6818 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3339⟩,⟨⟨Z429,(R Z4812 u72 72),Z429,Z429⟩,⟨(R u93 Z1492 93),(R Z5698 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2626,(R Z7634 u24 24),Z2626,Z2626⟩,Z3651⟩,⟨⟨Z927,(R Z5326 u84 84),Z927,Z927⟩,⟨Z1799,(R Z5865 u112 112),Z1799,Z1799⟩,(R u103 Z2823 103),Z3878⟩,⟨⟨Z1142,Z5439,Z1142,Z1142⟩,⟨(R u104 Z2068 104),Z6444,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u124 Z3032 124),Z4388⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4651 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1383,Z5594,Z1383,Z1383⟩,⟨(R u113 Z2514 113),Z6876,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3432⟩,⟨⟨(R u12 Z521 12),(R Z4837 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1535 93),(R Z5723 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2708 113),(R (R Z7671 u24 24) u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩,⟨⟨Z980,(R Z5351 u84 84),Z980,Z980⟩,⟨Z1852,Z6008,Z1852,Z1852⟩,(R u104 Z2869 104),(R Z4016 u72 72)⟩,⟨⟨Z1179,(R Z5462 u96 96),Z1179,Z1179⟩,⟨Z2209,(R Z6508 u44 44),Z2209,Z2209⟩,(R u128 (R u124 Z3089 124) 128),(R Z4443 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1266 29),Z5512,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2297 45),Z6592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z268 u14 14),(R Z4701 u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u12 Z1416 12),(R Z5636 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2553 113),(R Z7227 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3534⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4871 u72 72) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5781 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2769,Z7846,Z2769,Z2769⟩,Z3818⟩,⟨⟨Z1042,(R Z5380 u84 84),Z1042,Z1042⟩,⟨Z1931,(R Z6188 u24 24),Z1931,Z1931⟩,Z2952,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4533 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,(R (R Z5535 u96 96) u106 106),Z1330,Z1330⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1474 29),(R Z5661 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2590 49),(R Z7508 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4899 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,(R Z5839 u106 106),Z1750,Z1750⟩,Z2791,Z3853⟩,⟨⟨(R Z1121 u24 24),(R Z5420 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6353 u24 24),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3011,Z4347⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4571 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,(R Z5572 u112 112),Z1357,Z1357⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6823 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3359⟩,⟨⟨(R u65 Z446 65),(R Z4817 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5704,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2644,(R Z7639 u24 24),Z2644,Z2644⟩,Z3675⟩,⟨⟨(R Z933 u84 84),(R Z5330 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1811,Z5964,Z1811,Z1811⟩,(R u103 Z2830 103),Z3883⟩,⟨⟨Z1146,Z5445,Z1146,Z1146⟩,⟨(R u45 Z2090 45),(R Z6456 u24 24),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3038,(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4658 u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1391,(R Z5599 u96 96),Z1391,Z1391⟩,⟨(R u113 Z2519 113),(R Z6973 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3437⟩,⟨⟨Z554,(R (R Z4844 u72 72) u112 112),Z554,Z554⟩,⟨(R u29 Z1555 29),(R (R Z5734 u96 96) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2726 113),(R Z7676 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3761⟩,⟨⟨(R Z985 u84 84),(R (R Z5358 u84 84) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1859,Z6024,Z1859,Z1859⟩,(R u104 Z2876 104),(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1187,Z5472,Z1187,Z1187⟩,⟨(R Z2214 u44 44),Z6524,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u128 (R u124 Z3095 124) 128),(R Z4452 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,(R (R Z5489 u106 106) u112 112),Z1197,Z1197⟩,⟨Z2225,(R Z6544 u44 44),Z2225,Z2225⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z194,(R Z4671 u106 106),Z194,Z194⟩,⟨Z1403,(R Z5606 u96 96),Z1403,Z1403⟩,⟨(R u49 Z2525 49),Z7029,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1590 93),(R Z5741 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2742,(R Z7714 u44 44),Z2742,Z2742⟩,Z3767⟩,⟨⟨Z993,(R (R Z5364 u84 84) u96 96),Z993,Z993⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,(R u104 Z2885 104),(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4516 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1287 93),Z5519,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R Z6640 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3211⟩,⟨⟨Z283,(R Z4707 u112 112),Z283,Z283⟩,⟨(R u12 Z1425 12),(R Z5643 u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2558 113),(R Z7313 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5798 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2777,Z3826⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5398 u84 84) u106 106) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),Z6244,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R Z2967 u60 60),(R Z4299 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4538 u96 96),Z88,Z88⟩,⟨Z1342,(R Z5541 u96 96),Z1342,Z1342⟩,⟨(R u45 Z2335 45),Z6770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4801 u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1483 29),Z5676,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2605 113),(R Z7572 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩,⟨⟨Z894,(R Z5315 u84 84),Z894,Z894⟩,⟨(R Z1762 u106 106),(R Z5848 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2805,Z3866⟩,⟨⟨Z1132,Z5430,Z1132,Z1132⟩,⟨(R u103 Z2015 103),Z6412,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z3020 u60 60),Z4373⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4602 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,(R Z5580 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2507 113),Z6830,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R u12 Z475 12),(R Z4824 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1505 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2652 u60 60),(R (R Z7653 u24 24) u44 44),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3715⟩,⟨⟨Z945,(R Z5339 u84 84),Z945,Z945⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,Z2840,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z1167,Z5453,Z1167,Z1167⟩,⟨Z2156,(R Z6477 u24 24),Z2156,Z2156⟩,(R u124 Z3081 124),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4472 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1231,(R Z5499 u112 112),Z1231,Z1231⟩,⟨(R Z2236 u111 111),Z6560,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z244 u77 77),Z4680,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1409,Z5619,Z1409,Z1409⟩,⟨(R u49 Z2530 49),(R Z7109 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3510⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4857 u72 72) u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5746 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2750,(R Z7749 u44 44),Z2750,Z2750⟩,Z3793⟩,⟨⟨Z1003,(R (R Z5369 u84 84) u96 96),Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z6132,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2927 113),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4520 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,Z5523,Z1304,Z1304⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u78 Z293 78),Z4719,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5649,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2577 49),(R (R Z7336 u24 24) u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4889 u72 72) u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,Z2781,Z3830⟩,⟨⟨Z1091,(R (R Z5408 u84 84) u112 112),Z1091,Z1091⟩,⟨Z1960,Z6256,Z1960,Z1960⟩,Z2979,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4546 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,Z5553,Z1347,Z1347⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6807,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3333⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4808 u72 72) u112 112),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1488 93),(R Z5693 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2615 113),(R Z7576 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩,⟨⟨Z907,(R (R Z5322 u84 84) u112 112),Z907,Z907⟩,⟨(R Z1788 u39 39),(R Z5856 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2819 103),Z3875⟩,⟨⟨Z1138,(R Z5436 u106 106),Z1138,Z1138⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6432,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u124 Z3029 124),(R Z4380 u96 96)⟩⟩,⟨⟨⟨Z141,Z4614,Z141,Z141⟩,⟨Z1380,(R Z5587 u96 96),Z1380,Z1380⟩,⟨(R u113 Z2511 113),Z6845,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨Z512,(R (R Z4833 u72 72) u112 112),Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5719 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u124 Z2668 124),(R (R Z7668 u24 24) u44 44),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3733⟩,⟨⟨Z960,(R Z5343 u84 84),Z960,Z960⟩,⟨Z1848,Z5996,Z1848,Z1848⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z1172 u24 24),(R Z5458 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2160 u44 44),(R Z6488 u24 24),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u128 (R u124 Z3085 124) 128),(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4495 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z5508,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2241 u111 111),Z6580,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨Z259,(R Z4694 u112 112),Z259,Z259⟩,⟨Z1413,Z5624,Z1413,Z1413⟩,⟨(R u113 Z2550 113),(R Z7121 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3530⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4863 u72 72) u112 112),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5769 u106 106) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2757,(R Z7825 u44 44),Z2757,Z2757⟩,Z3800⟩,⟨⟨(R Z1010 u24 24),(R Z5376 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1917 109),Z6160,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2939 113),(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4529 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,Z5530,Z1322,Z1322⟩,⟨(R u109 Z2323 109),Z6680,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z306,(R (R Z4786 u72 72) u84 84),Z306,Z306⟩,⟨(R u29 Z1471 29),(R Z5657 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2587 49),(R Z7501 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R Z5810 u112 112),Z1733,Z1733⟩,Z2786,Z3847⟩,⟨⟨(R Z1117 u24 24),(R Z5417 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1966 104),Z6284,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2990,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4550 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,(R Z5566 u106 106),Z1354,Z1354⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6819 u24 24),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3351⟩,⟨⟨(R u65 Z434 65),(R Z4813 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z5700 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2628,(R (R Z7636 u24 24) u44 44),Z2628,Z2628⟩,Z3654⟩,⟨⟨Z929,(R Z5327 u84 84),Z929,Z929⟩,⟨Z1800,(R Z5868 u112 112),Z1800,Z1800⟩,(R u103 Z2827 103),Z3879⟩,⟨⟨Z1143,Z5441,Z1143,Z1143⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u112 112),(R Z6449 u24 24),(R (R u104 (R Z2082 u72 72) 104) u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112)⟩,(R u124 Z3033 124),(R Z4394 u106 106)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4654 u106 106) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1384,Z5596,Z1384,Z1384⟩,⟨(R u113 Z2515 113),(R Z6947 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3433⟩,⟨⟨(R u12 Z522 12),(R (R Z4838 u72 72) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5724 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2713 113),(R Z7673 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨Z981,(R (R Z5352 u84 84) u96 96),Z981,Z981⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,(R u104 Z2872 104),(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z1180,(R Z5463 u96 96),Z1180,Z1180⟩,⟨(R Z2210 u44 44),Z6512,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u128 (R u124 Z3090 124) 128),(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4507,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1273 29),(R Z5514 u106 106),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3183⟩,⟨⟨(R Z269 u14 14),(R Z4702 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1418,(R Z5637 u106 106),Z1418,Z1418⟩,⟨(R u113 Z2554 113),(R (R Z7231 u24 24) u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4872 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5782 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2770,Z3820⟩,⟨⟨(R u29 Z1044 29),(R Z5381 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1934,Z6193,Z1934,Z1934⟩,Z2956,(R (R Z4295 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4534 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,(R Z5536 u96 96),Z1335,Z1335⟩,⟨(R u45 Z2330 45),(R Z6719 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u79 Z340 79),(R (R Z4795 u72 72) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1475 29),(R Z5662 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2591 49),(R Z7550 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4900 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,(R Z5842 u106 106),Z1757,Z1757⟩,Z2792,Z3854⟩,⟨⟨Z1122,Z5425,Z1122,Z1122⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6356 u24 24),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z3012,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4585,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,Z5573,Z1358,Z1358⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z6824 u24 24),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3373⟩,⟨⟨(R u65 Z447 65),(R (R Z4819 u72 72) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨Z2647,(R Z7641 u24 24),Z2647,Z2647⟩,Z3677⟩,⟨⟨Z934,(R (R Z5333 u84 84) u106 106),Z934,Z934⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,Z2831,Z3884⟩,⟨⟨Z1147,Z5448,Z1147,Z1147⟩,⟨(R u45 Z2095 45),(R Z6460 u24 24),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3043,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4660 u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,(R (R Z5601 u96 96) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2521 113),(R (R Z6975 u24 24) u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3439⟩,⟨⟨(R u79 Z555 79),(R Z4847 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1557 29),(R (R Z5736 u96 96) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2731,(R Z7680 u24 24),Z2731,Z2731⟩,Z3762⟩,⟨⟨(R Z986 u84 84),(R Z5359 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u104 Z1861 104),Z6052,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u128 (R u104 Z2880 104) 128),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z1190,Z5475,Z1190,Z1190⟩,⟨Z2217,Z6528,Z2217,Z2217⟩,(R u128 (R u124 Z3096 124) 128),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4469 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1198,(R Z5494 u112 112),Z1198,Z1198⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z195 1),(R Z4674 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R Z5607 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2526 49),(R Z7083 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨(R u12 Z568 12),(R (R Z4853 u72 72) u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5742 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2743,Z7725,Z2743,Z2743⟩,Z3771⟩,⟨⟨Z997,(R (R (R Z5366 u84 84) u96 96) u106 106),Z997,Z997⟩,⟨(R u45 Z1879 45),Z6068,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u128 (R u104 Z2886 104) 128),(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4517 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),Z5520,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2305 45),(R Z6644 u44 44),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z290 78),(R Z4708 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u12 Z1427 12),(R Z5645 u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2574,(R Z7320 u24 24),Z2574,Z2574⟩,Z3566⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4885 u72 72) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5800 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2778,Z3827⟩,⟨⟨(R u93 Z1077 93),(R (R Z5399 u84 84) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),(R Z6248 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2968 u60 60),(R Z4300 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4539 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1343,(R Z5546 u112 112),Z1343,Z1343⟩,⟨(R u45 Z2337 45),Z6777,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3327⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4802 u72 72) u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1484 93),Z5678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2612 113),(R Z7573 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨Z900,(R (R Z5316 u84 84) u96 96),Z900,Z900⟩,⟨(R Z1763 u106 106),(R Z5852 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2810 u39 39),Z3868⟩,⟨⟨Z1133,Z5431,Z1133,Z1133⟩,⟨(R u103 Z2016 103),Z6416,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z3023 u60 60),Z4374⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4603 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,Z5582,Z1370,Z1370⟩,⟨(R u113 Z2508 113),(R Z6832 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3394⟩,⟨⟨(R u78 Z491 78),(R Z4825 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1507 29),(R Z5715 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u124 Z2659 124),(R Z7654 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3716⟩,⟨⟨Z953,(R Z5340 u84 84),Z953,Z953⟩,⟨Z1834,Z5989,Z1834,Z1834⟩,Z2841,(R Z3991 u72 72)⟩,⟨⟨(R Z1169 u24 24),(R Z5454 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2157 u44 44),(R Z6480 u24 24),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3082 124),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4487 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5501 u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2237 u111 111),Z6564,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z247,Z4687,Z247,Z247⟩,⟨Z1410,(R Z5620 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2531 49),(R (R Z7111 u24 24) u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4858 u72 72) u96 96),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5748 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2751,Z7761,Z2751,Z2751⟩,Z3794⟩,⟨⟨Z1004,(R (R Z5371 u84 84) u96 96),Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z6136,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4526 u96 96) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z296 u72 72),Z4730,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1468 29),Z5652,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2578 49),(R Z7341 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4890 u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1723,Z5806,Z1723,Z1723⟩,Z2782,Z3832⟩,⟨⟨Z1095,(R (R Z5410 u84 84) u112 112),Z1095,Z1095⟩,⟨(R u104 Z1961 104),(R Z6268 u44 44),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u124 Z2983 124),(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4547 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R Z5554 u112 112),Z1348,Z1348⟩,⟨(R u45 Z2383 45),Z6809,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3335⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4809 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1489 93),Z5694,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2616 113),Z7625,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩,⟨⟨Z908,(R Z5323 u84 84),Z908,Z908⟩,⟨Z1789,Z5859,Z1789,Z1789⟩,Z2820,Z3876⟩,⟨⟨Z1139,Z5437,Z1139,Z1139⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6436,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u124 Z3030 124),Z4381⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4618,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1381,Z5589,Z1381,Z1381⟩,⟨(R u113 Z2512 113),(R Z6849 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3403⟩,⟨⟨(R u12 Z515 12),(R Z4834 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1533 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2677 u84 84),(R (R Z7669 u24 24) u44 44),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3735⟩,⟨⟨Z962,(R (R Z5347 u84 84) u112 112),Z962,Z962⟩,⟨(R u104 Z1849 104),(R Z6001 u44 44),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R Z1173 u24 24),(R (R Z5459 u96 96) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2162 u44 44),Z6496,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u124 Z3086 124),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4496 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z5509,Z1254,Z1254⟩,⟨(R u124 Z2276 124),Z6584,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3180 u64 64)⟩,⟨⟨Z260,(R Z4695 u112 112),Z260,Z260⟩,⟨Z1414,(R (R Z5633 u106 106) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4869 u72 72) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5774 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2764,Z7835,Z2764,Z2764⟩,Z3810⟩,⟨⟨(R Z1014 u24 24),(R (R Z5377 u84 84) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,Z2942,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4531 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,Z5531,Z1327,Z1327⟩,⟨(R u109 Z2325 109),Z6684,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4787 u72 72) u84 84),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u29 Z1472 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2588 49),(R (R Z7505 u24 24) u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4896 u72 72) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,Z2787,Z3850⟩,⟨⟨(R Z1118 u24 24),Z5418,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1969,Z6288,Z1969,Z1969⟩,(R Z2997 u106 106),Z4336⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4551 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R (R Z5567 u106 106) u112 112),Z1355,Z1355⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6820 u24 24),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),(R Z4814 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R Z5701 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2635,(R Z7637 u24 24),Z2635,Z2635⟩,Z3656⟩,⟨⟨(R Z930 u84 84),(R Z5328 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1808 103),Z5956,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2828,Z3880⟩,⟨⟨Z1144,Z5442,Z1144,Z1144⟩,⟨Z2083,(R Z6451 u24 24),Z2083,Z2083⟩,(R u124 Z3034 124),(R Z4396 u106 106)⟩⟩,⟨⟨⟨Z164,(R (R Z4655 u106 106) u112 112),Z164,Z164⟩,⟨Z1385,Z5597,Z1385,Z1385⟩,⟨(R u113 Z2516 113),(R Z6959 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨(R u79 Z550 79),(R Z4839 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R (R Z5732 u96 96) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2714 113),(R Z7674 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨(R Z983 u84 84),(R Z5353 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u104 Z1855 104),Z6016,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u128 (R u104 Z2874 104) 128),(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z1181,(R Z5468 u112 112),Z1181,Z1181⟩,⟨(R Z2211 u44 44),Z6516,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u128 (R u124 Z3091 124) 128),(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4511,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1278,Z5515,Z1278,Z1278⟩,⟨(R u45 Z2299 45),(R Z6632 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z272 u14 14),(R Z4703 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u12 Z1419 12),(R Z5638 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2555 113),(R Z7250 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3538⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4874 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5788,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2773,Z3821⟩,⟨⟨(R u29 Z1050 29),(R (R Z5385 u84 84) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,Z2963,(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4535 u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1336,(R (R Z5537 u96 96) u112 112),Z1336,Z1336⟩,⟨(R u45 Z2331 45),(R Z6736 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4797 u72 72) u84 84),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1476 29),(R Z5667 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2602 113),Z7559,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u106 106),(R (R Z5843 u106 106) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2794,Z3855⟩,⟨⟨Z1125,(R Z5426 u112 112),Z1125,Z1125⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6360,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3016,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4595 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1359,Z5576,Z1359,Z1359⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6825 u24 24),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3382⟩,⟨⟨(R Z455 u77 77),(R Z4820 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1501 29),(R Z5708 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2649 u60 60),(R Z7643 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3679⟩,⟨⟨Z936,(R Z5334 u84 84),Z936,Z936⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,(R u103 Z2832 103),Z3885⟩,⟨⟨Z1148,(R Z5449 u112 112),Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z6468 u24 24) u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3044,(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4667 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,(R Z5602 u96 96),Z1395,Z1395⟩,⟨Z2522,(R Z6976 u24 24),Z2522,Z2522⟩,Z3488⟩,⟨⟨(R u79 Z556 79),(R Z4848 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1564 29),(R (R Z5737 u96 96) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2734,Z7688,Z2734,Z2734⟩,Z3763⟩,⟨⟨Z988,(R Z5361 u84 84),Z988,Z988⟩,⟨(R u104 Z1862 104),(R Z6053 u24 24),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u128 Z2881 128),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1193,(R Z5476 u112 112),Z1193,Z1193⟩,⟨Z2219,Z6533,Z2219,Z2219⟩,(R u128 (R u124 Z3097 124) 128),Z4463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25472 ok25472)
