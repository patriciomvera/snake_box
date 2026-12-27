import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 107761535320076) (lf 57349)) (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 954849988058873886) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214564909264) (lf 882790748645785614) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13356032135) (lf 3359063) (lf 130853024677926) (lf 13356032135)) (node (lf 24741897609229) (lf 1008922871206674499) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 7822239238048180518958) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 14496235547) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 7969741127546529169444) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 12214992950) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 954863182198456374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 130852286480432) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 10940039198) (lf 9002947965552190685254) (lf 14429642887)) (node (lf 11584834534455200006170) (lf 7896026204447548293148) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 698140414741495816) (lf 1810643) (lf 1810643)) (node (lf 141304224555201) (lf 1130534362850115672) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335435) (lf 3473717) (lf 7674737324360576057356) (lf 1335435)) (node (lf 8412526040113556504708) (lf 13087719478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 138549069316126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1130494775867523092) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3473761) (lf 108863999754296) (lf 1006739467)) (node (lf 846771849111306380) (lf 16912769148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523139655) (lf 11677564974) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 1130494776941264932) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 10939924556) (lf 7969876236634862157862) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1179726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 963875879145537600) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 1130512371275055172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416360585) (lf 94568939323436) (lf 9076843038133824847960) (lf 12416360585)) (node (lf 9224227824150015983770) (lf 963856087936237596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1130517864806744072) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1130537662861443182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 78582687194285503361908741) (lf 3522881) (lf 6125057700878335901710) (lf 78582687194285503361908741)) (node (lf 12416508069) (lf 10939367496) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 819749695416352812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130493676490096662) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3178861) (lf 118760544075846) (lf 9887797121270128132100)) (node (lf 91276186993368266130636814) (lf 864777999537930270) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 864790089602433076) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 1130537657895387172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10537312403) (lf 878297595318222876) (lf 1153055653616320560) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 7895918118056491204636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 639048) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 1153029267149291588) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 7084324430306089467934) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 10403020812) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 140746616209416) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 127553416003606) (lf 1543626759)) (node (lf 1400875) (lf 123158389325900) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 954857684640301100) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3309943) (lf 130856380121176) (lf 43432789794827)) (node (lf 1466419) (lf 95667175931950) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 17248936145) (lf 1130533259983028262) (lf 17248936145) (lf 17248936145))) (node (node (lf 30238650327059) (lf 774706001822973982) (lf 8707800059272789360708) (lf 30238650327059)) (node (lf 35737953558581) (lf 783712102304301084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937160) (lf 14227767374) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445872513900345131196) (lf 972891879123910736) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613777399830) (lf 11677491246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516127) (lf 8264952079822667284510) (lf 516127) (lf 516127)) (node (lf 106390194929471084095537232) (lf 1062934733606715404) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3440927) (lf 9076689871766028861448) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 129751768203276) (lf 286739)) (node (lf 10773132750418740527108) (lf 1135006073083625524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922744) (lf 954849988058906654) (lf 140750441922744) (lf 140750441922744)) (node (lf 942183) (lf 1130517865209397262) (lf 942183) (lf 942183))) (node (node (lf 1188989884648439812) (lf 3490135) (lf 12348489776) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 14228676692) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 864786790799114286) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 16846225512) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908614) (lf 85771571191836) (lf 972867685371478052) (lf 783713206245908614)) (node (lf 64325255864341) (lf 954868683783176256) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 7896161326730020814902) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 882806692436803640) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 1134993975838007326) (lf 9445705852119044259910) (lf 118209782145171)) (node (lf 1548443) (lf 864776895462899740) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 1062977065811017832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 8707800028486463782924) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 107215269232704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 783720898263105580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 891797948303196180) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3162467) (lf 135252279214136) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 774704907478728732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 7896161322331974303790) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429645) (lf 882795697320525860) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 82814444134824463330082835) (lf 117660831580246) (lf 9076897053841562697766) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 14362476630) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 954868679756595264) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 1130522266879852612) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165137297544) (lf 94563100811308) (lf 9445804941206451241048) (lf 101165137297544)) (node (lf 4362575901) (lf 954848888547295260) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 1130531058946473992) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 1153055655428358260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 9445804900524521013262) (lf 13221568645)) (node (lf 15637880999) (lf 13086867528) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575395639430) (lf 100067101294636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678076773038304034852) (lf 882790749182656534) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 86321394720901) (lf 3162479) (lf 134153707094086) (lf 86321394720901)) (node (lf 105015105872015) (lf 10604380190) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 9298023803242437673012) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 1153059504323035172) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670547) (lf 85767007789084) (lf 8707836081472738623544) (lf 117108525670547)) (node (lf 135802102669479) (lf 6420241642551826022428) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1135024762163740744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 972886381565771846) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10478164998020038606868) (lf 95668450951214) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 7822194193255813709854) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 747682759690207244) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 11006246948) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 138546787221539) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 954857684640317484) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 16845684774) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3219847) (lf 129757942218856) (lf 43433863667727)) (node (lf 3691405331) (lf 819754097892048948) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369477) (lf 138550545711156) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248886993) (lf 1107976778201088038) (lf 17248886993) (lf 17248886993))) (node (node (lf 47830836371463) (lf 864777994370547742) (lf 8560262135479863541828) (lf 47830836371463)) (node (lf 12416639157) (lf 6715425576528734748700) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 16912449614) (lf 15101272279) (lf 15101272279)) (node (lf 8658018415) (lf 1062963871671484496) (lf 8658018415) (lf 8658018415))) (node (node (lf 999886538786652302) (lf 1135014320159031342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450662480) (lf 1107970729880502284) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3178789) (lf 9002947931467330224136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7674584201973245181964) (lf 1204357)) (node (lf 12148121765) (lf 100060658950198) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 1008893184392675358) (lf 614467) (lf 614467)) (node (lf 942115) (lf 1130533258372415502) (lf 942115) (lf 942115))) (node (node (lf 9731907719) (lf 3391835) (lf 14496235568) (lf 9731907719)) (node (lf 90671650296583557193433100) (lf 14362894422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760200) (lf 16846274670) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059465) (lf 94567664214060) (lf 7969885242734605287460) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 9664315464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 123157516910646) (lf 134704470204565) (lf 134704470204565)) (node (lf 64328208916533) (lf 1130522266074546232) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 118209782145159) (lf 810742494416699427) (lf 9076897071433748742214) (lf 118209782145159)) (node (lf 1564827) (lf 8265006121918684200988) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 137997836484616) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 1099005862830047336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 108861181181966) (lf 2483101701)) (node (lf 15503581351) (lf 1008911880586788928) (lf 15503581351) (lf 15503581351)) (node (lf 116561454579844) (lf 810742496027377708) (lf 116561454579844) (lf 116561454579844)) (node (lf 8929278100447367282850) (lf 1044920335634071572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 118760409858116) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 864776900026302492) (lf 61026184060971) (lf 61026184060971)) (node (lf 61029271330887) (lf 123156980039726) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429720636300764741676) (lf 1130522264732368932) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 1179715) (lf 1153029265336860720) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 7896161332227578953792) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 1130533261996294212) (lf 7986896983) (lf 7986896983))) (node (node (lf 118759605059720) (lf 107213927071788) (lf 118759605059720) (lf 118759605059720)) (node (lf 8389107765) (lf 7896161312436369653788) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1130534357481406472) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 107761266884616) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 118757188632596) (lf 11074183301)) (node (lf 15637717129) (lf 1597512) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 936833944711200790) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 127557308317776) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 94567664255020) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 98961281613876) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 891803996086911014) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 954848888547205148) (lf 7969885260326791331908) (lf 12147925125)) (node (lf 135801968320663) (lf 774704903049543708) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 963886874261880908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 1062958374113345606) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 107214061273134) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 783713201681711134) (lf 4362592311) (lf 4362592311)) (node (lf 778319) (lf 891797947766325260) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 8781532959386884407304) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 129753378816036) (lf 10134560903)) (node (lf 11745452171) (lf 117653516173379) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 16845832248) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 134156257230956) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 98965710815284) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 7822284278442500816950) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753462165712) (lf 108862053597232) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10256777044239291965446) (lf 89620801486878) (lf 9445705851019532632132) (lf 10256777044239291965446)) (node (lf 12953526453) (lf 7822230220953321111580) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 123159664394326) (lf 761939) (lf 761939)) (node (lf 1720439936224313406) (lf 1098992668690514000) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1335331) (lf 107214463893556) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 864777995108745246) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 10403037198) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 9445705818034183798792) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 972854491231944716) (lf 1204359)) (node (lf 15369412773) (lf 1008906383028650038) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1107970730014720014) (lf 1990885) (lf 1990885))) (node (node (lf 9731907717) (lf 3539291) (lf 16375513136) (lf 9731907717)) (node (lf 130303739125925) (lf 15033983072) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 963865983540854830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908965) (lf 17180917787) (lf 1908965) (lf 1908965))) (node (node (lf 936828446616682632) (lf 100065222352950) (lf 9445705833427346587684) (lf 936828446616682632)) (node (lf 134702591025301) (lf 116557896908876) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 954868679756546112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 1130537659237564472) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563860629) (lf 819749694678155308) (lf 8781623070961850581072) (lf 14563860629)) (node (lf 2056371) (lf 85767142047772) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130511267736879112) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 1130534364192292972) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 130851414065166) (lf 4630618117)) (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3228009) (lf 134153572876356) (lf 24740957888517)) (node (lf 25841409253391) (lf 10470162460) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 819754093328646196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 1130533259848810532) (lf 16980484325) (lf 16980484325))) (node (node (lf 29139004465157) (lf 138551552508028) (lf 1062963868517138480) (lf 29139004465157)) (node (lf 65424633258023) (lf 711654507863588892) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 138551351017536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 1130537660042870852) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 11543085091) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9298122869240100470812) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1153006725885853704) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 140747421515796) (lf 1006706695)) (node (lf 127554490237064) (lf 116553870311491) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120453641) (lf 94563100852268) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1071941933532561430) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 3211639) (lf 135253889826896) (lf 774704907278172292)) (node (lf 1369129474381430828) (lf 11543904300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102158438002440724053245970) (lf 12080218164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248936173) (lf 1130522264866586662) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108525670533) (lf 10469531676) (lf 9076689904751377694788) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 9297933718055750565916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 14362001484) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020102025498824769596) (lf 1098987171132375110) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 990895282651873420) (lf 1008901984982138926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 6715425577628246376478) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 972862741059141644) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 7969885227341442498568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11140464678) (lf 11208351879)) (node (lf 1417261) (lf 138549404860494) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 138550008840236) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 13288824902) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3359103) (lf 140753461313646) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 100065222393910) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 12214403126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 138003205521456) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546503) (lf 86866653634590) (lf 9445804930211334963268) (lf 10671546503)) (node (lf 499739) (lf 819740898920677404) (lf 499739) (lf 499739)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 8657838145) (lf 1044953871208480856) (lf 8657838145) (lf 8657838145))) (node (node (lf 417827) (lf 98966985883700) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 105563719991326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345441489) (lf 747682759824424974) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 9445804897225986129928) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 114358605185036) (lf 90119)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 10603790366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214430691536) (lf 891797947900542990) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1122313) (lf 3408215) (lf 134151559610406) (lf 1122313)) (node (lf 59926403964965) (lf 14227767331) (lf 59926403964965) (lf 59926403964965)) (node (lf 128656485138570) (lf 7896026214343152943150) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040911015) (lf 14496784472) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 3506559) (lf 8781397866791225835556) (lf 711647915559436422)) (node (lf 64324987412501) (lf 1135007171320184886) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 963870381587415094) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 138004682096688) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 10603749406) (lf 9445669823322025230406) (lf 14429905047)) (node (lf 1564861) (lf 8264961085922410414108) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 10402988040) (lf 1810635) (lf 1810635)) (node (lf 17248821441) (lf 1130537661385048152) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3522869) (lf 7969885229540465754124) (lf 1597579)) (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 6641611587432091074604) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 137998641790996) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3490145) (lf 114361557975096) (lf 5033287691)) (node (lf 1062952877763674276) (lf 16912449603) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806795) (lf 1135002771931103278) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224444023324234301610) (lf 90170355744804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 9664299075) (lf 8707836071577133973542) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 138548129792078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 1008911876090331200) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980628) (lf 936856485035114564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14563844233) (lf 94562832375852) (lf 9445777919608686968920) (lf 14563844233)) (node (lf 1548349) (lf 1008892084881031196) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 972862740790706184) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1108016360619688046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8781388847497343172622) (lf 9463472261)) (node (lf 11208532105) (lf 5100863555) (lf 11208532105) (lf 11208532105)) (node (lf 126458200121538) (lf 7822239236948668891180) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3195245) (lf 127556637229126) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 86871082860574) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 864790089736650804) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1107975678689460260) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 864776894858919964) (lf 7969876246530466807864) (lf 12147925139)) (node (lf 135802102669491) (lf 8264852999531353325596) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 138546787237960) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259766) (lf 1153059506470518852) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 810743601377476654) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 774706002158518302) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 16845471756) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 8707601867903835865096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 134150485868566) (lf 2617368583)) (node (lf 3154485291) (lf 1335372) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1008900880974053420) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 11007123492) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863536651) (lf 3342711) (lf 134154915053656) (lf 43433863536651)) (node (lf 3691421747) (lf 954858788178526254) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 116560312827956) (lf 14430134419) (lf 14430134419)) (node (lf 17248919785) (lf 1071947981182058534) (lf 17248919785) (lf 17248919785))) (node (node (lf 47830836371475) (lf 878296495940796446) (lf 8781587035567761784900) (lf 47830836371475)) (node (lf 171527639580724) (lf 7822203199355556839452) (lf 171527639580724) (lf 171527639580724)) (node (lf 1549291054346977352) (lf 14362001486) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9445872513900345000124) (lf 1130522267685158992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613777399822) (lf 13087653934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 98966650126366) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1130533258238197772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 9445624753240890982408) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 135249326424076) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 878307492667850806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441906360) (lf 1008893184392658974) (lf 140750441906360) (lf 140750441906360)) (node (lf 843843) (lf 1044920335231418382) (lf 843843) (lf 843843))) (node (node (lf 1188989884648439812) (lf 3277145) (lf 13153894448) (lf 1188989884648439812)) (node (lf 59926672416805) (lf 1135023662652096579) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 864786791067549742) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 15838961772) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 86871082819614) (lf 7969822192339821985828) (lf 783713206178758790)) (node (lf 64324987297813) (lf 12886081600) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 116560447045686) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 1130511270958104632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 8781695123058330501190) (lf 100615985488007)) (node (lf 2056381) (lf 864776895597117468) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 1130533264412213352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3211577) (lf 8707836057283482812428) (lf 1089541)) (node (lf 10847144912192639614982) (lf 107215269249088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 783720898397323308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1130512368053829652) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3195235) (lf 140749837434936) (lf 13624254603)) (node (lf 1062952877763625100) (lf 783712106733486108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 116559910174766) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792429613) (lf 1130511269615927332) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 123156242235488) (lf 891813885987192880) (lf 10134659219)) (node (lf 31339772796967) (lf 15033565280) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 963875879145553984) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 1044942876092203076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118757323341960) (lf 107213927055404) (lf 9076897081329353392216) (lf 118757323341960)) (node (lf 8389140541) (lf 963856087936253980) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 1062934733338279944) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 1153059509691744372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 9076897040647423164430) (lf 10000375941)) (node (lf 15637733513) (lf 117660831105096) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 864785691555921964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3211631) (lf 135253218738246) (lf 95117487743109)) (node (lf 131403384938639) (lf 783720902826508332) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513254010252525640) (lf 98961147363380) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7449927727) (lf 91269867372582) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 107212853313564) (lf 8781623057767711047736) (lf 10537312389)) (node (lf 135802102669463) (lf 6641602571436743295004) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 15033172040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 1130522267014070342) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020038606860) (lf 107214061240366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 8264916051025648255006) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 85221546786828) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 7969876220142187741192) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 107763145932836) (lf 4765048839)) (node (lf 11745468587) (lf 138546787221571) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 11543363628) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1269808) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 130857453863016) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 864790094165835828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 864791188845625398) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753462198504) (lf 1130538757541249062) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 47832447049751) (lf 878307491057238046) (lf 8707836088069808390212) (lf 47832447049751)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 117661971955796) (lf 15101272277) (lf 15101272277)) (node (lf 1720445434319454302) (lf 1130533262801600592) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 999903581552459926) (lf 864790088998453300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 100066161770526) (lf 12819292319) (lf 12819292319)) (node (lf 12987084341976316444752) (lf 1153006726154289164) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3195173) (lf 9445669789237164769288) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 7969732107153134878732) (lf 1335429)) (node (lf 11611185285) (lf 100060793167926) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 10603839518) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1071941932995690510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907719) (lf 3440987) (lf 15570108464) (lf 9731907719)) (node (lf 90673421238059478307651620) (lf 1135024762163740739) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140266056) (lf 16846323828) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 114908697043081) (lf 95668451541038) (lf 8707755005684329529380) (lf 114908697043081)) (node (lf 93091568025196665124454420) (lf 1179720) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 138550679928886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 1130531062167699512) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551422750854) (lf 810742501865848876) (lf 9445831952908610863174) (lf 7896026205551422750854)) (node (lf 2056383) (lf 105563585773596) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 828747552714588168) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 1108013062084804712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 114358739402766) (lf 4630585349)) (node (lf 12282290311) (lf 1008911876090257472) (lf 12282290311) (lf 12282290311)) (node (lf 125357547602052) (lf 810742496161595436) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 1062934734143586324) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3539301) (lf 127556503011396) (lf 1155085)) (node (lf 26941189316623) (lf 85771571232796) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 138550143057966) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484331) (lf 1044925283906158628) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 1597584) (lf 1062958370958917680) (lf 1220629)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 116561118134336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 1071964473856475204) (lf 7986896951) (lf 7986896951))) (node (node (lf 118759605043336) (lf 954857684640227372) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130537656016338952) (lf 15101305045) (lf 15101305045)) (node (lf 3358987) (lf 108860778528776) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 127553281785876) (lf 13221666949)) (node (lf 15637880969) (lf 138546787188803) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130522263792844822) (lf 16443613413) (lf 16443613413))) (node (node (lf 702640716170477700) (lf 3482023) (lf 129756331606096) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 94567664287788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 954862082686812212) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1130512369261789222) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408773) (lf 954870333855924252) (lf 8560181070686570725444) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7822194192156302082076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 14227767372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1130533262130511942) (lf 2072701) (lf 2072701))) (node (node (lf 846763051944411276) (lf 95668451000366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 783713201815928862) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1130512367516958732) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9002893888271801679880) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 134151425392676) (lf 11208302727)) (node (lf 15772016811) (lf 117660831105102) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 9298113870836938735660) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 13153894427) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365067) (lf 3473789) (lf 135255768875116) (lf 87420906365067)) (node (lf 12282388627) (lf 12080775220) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 7896071254737473241142) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753327947984) (lf 138001997414448) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10671546515) (lf 86866519416862) (lf 8781695121958818873412) (lf 10671546515)) (node (lf 12953526453) (lf 7896017197248293535772) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 2105473) (lf 1130537660848177232) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 98961147199523) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 7822284265248361283614) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709890961617) (lf 16845488142) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326245) (lf 8781695088973470040072) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 7305793435686459179020) (lf 1335431)) (node (lf 99517413499013) (lf 1008906378532118582) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 117658348077086) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 738675560972320788) (lf 1876163) (lf 1876163))) (node (node (lf 1122437) (lf 3318163) (lf 16509747248) (lf 1122437)) (node (lf 130304812884133) (lf 1135030262339436640) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 11677532206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 17181139072) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237388) (lf 107214598701110) (lf 1153012772662280230) (lf 114358941237388)) (node (lf 134702859460757) (lf 1179724) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 12885491776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1130538758749208632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376969) (lf 864785697394393132) (lf 9076770976141740277840) (lf 12416376969)) (node (lf 1400987) (lf 10469572636) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 891797947497889800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424517) (lf 1099008061853302892) (lf 3424517) (lf 3424517)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 134149948997646) (lf 2483200005)) (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 9297969755648862617644) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1130538756333289492) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3260777) (lf 135253084520516) (lf 42333143932933)) (node (lf 61026049810447) (lf 1134992877669023772) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 819754093462863924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 1071946881670430756) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 711654507528044572) (lf 1098992666072973360) (lf 46731190509573)) (node (lf 65424633258007) (lf 711654508132024348) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 5235114056) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798700558169410289718) (lf 1107993268392067099) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 221203) (lf 11544059948) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 123155772080156) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 698136016963354636) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 129751499767816) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 107762206408726) (lf 1543577607)) (node (lf 1044936279761125512) (lf 116561319460940) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745223) (lf 94563235069996) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130534358420930582) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907479523460) (lf 3228023) (lf 140751448047696) (lf 774704907479523460)) (node (lf 167129056133164) (lf 864786795630952494) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430150867) (lf 954862082686828596) (lf 14430150867) (lf 14430150867)) (node (lf 16040960209) (lf 1044926383417786406) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136348821) (lf 13087506460) (lf 9445624786226239815748) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 6715398554930970476572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 15033172044) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020102025498287898684) (lf 1130537660177088582) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8117414155484147122316) (lf 1008901980485607470) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516151) (lf 810734799177547806) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 1130522263121756172) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 8560181037701221892104) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 107763280150566) (lf 13355835527)) (node (lf 26941055131685) (lf 138546787237955) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181295691) (lf 98967723868206) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 16845946950) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3383707) (lf 135256305746036) (lf 96217938927759)) (node (lf 1482805) (lf 100065222426678) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 963870381587398710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 127553751547952) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282224791) (lf 107212987547678) (lf 9445831951809099235396) (lf 12282224791)) (node (lf 516139) (lf 819740899189112860) (lf 516139) (lf 516139)) (node (lf 680011) (lf 698136016694919176) (lf 680011) (lf 680011)) (node (lf 70926889394241) (lf 1130531064315183192) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1351843) (lf 954862082686615587) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 9298023791147809767454) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764496) (lf 1130494775464869902) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 9445831918823750402056) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 118756651761676) (lf 155655)) (node (lf 29140078338053) (lf 12080144436) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151800) (lf 1134993975838048286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1130512367651176462) (lf 843877) (lf 843877))) (node (node (lf 145136138895364) (lf 3424599) (lf 135251071254566) (lf 145136138895364)) (node (lf 59926403964941) (lf 14228414548) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 8264961095818015064110) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 16846094424) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 3539327) (lf 9445480653445977653284) (lf 783705509597364358)) (node (lf 31339638464533) (lf 105562780565568) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1008906378532208694) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 134150821412912) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 13087522846) (lf 8560262136579375169606) (lf 100615985488019)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 141304157438144) (lf 1130538760896692312) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8707754992490189996044) (lf 1335443)) (node (lf 10846928735012479320070) (lf 107215269199936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 7084333445201925619756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1130504671472320532) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3514795) (lf 127555697705016) (lf 5033517067)) (node (lf 1062944631225090188) (lf 16913031292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 963865983540903982) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 828752501791981604) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 9664315459) (lf 9445705834526858215462) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 14228258900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 12885524544) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 1130517868833275972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14564139157) (lf 107213927022636) (lf 8781713147352444665944) (lf 14564139157)) (node (lf 4362575925) (lf 10469605404) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1130522262853320712) (lf 6510321693) (lf 6510321693)) (node (lf 3408135) (lf 1108019656671526939) (lf 3408135) (lf 3408135)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 9445480641351349747726) (lf 10000343173)) (node (lf 15637733541) (lf 13086851144) (lf 15637733541) (lf 15637733541)) (node (lf 117661100425350) (lf 7896026213243641315372) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564517) (lf 85222217875478) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3244397) (lf 129755660517446) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 86871082893342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 7896071253637961613364) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960527) (lf 1130538757407031332) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 85766739353628) (lf 9076689898154307928120) (lf 14295408787)) (node (lf 135802505339063) (lf 86871887822876) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 14227767368) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928128694) (lf 936857584546742342) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 864786796906020910) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 774706002426953758) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 738675560435449868) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 1152996279987863560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 135249997512726) (lf 4764852231)) (node (lf 3020251147) (lf 622659) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 11543347244) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 16845668388) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750407) (lf 3449251) (lf 135254426697816) (lf 25840603750407)) (node (lf 3557187603) (lf 11678122030) (lf 3557187603) (lf 3557187603)) (node (lf 16309182611) (lf 117659824472116) (lf 16309182611) (lf 16309182611)) (node (lf 15906709713) (lf 1098969578946330662) (lf 15906709713) (lf 15906709713))) (node (node (lf 47832446984211) (lf 810734798842003486) (lf 9002947964452679057476) (lf 47832446984211)) (node (lf 106115288719541) (lf 7895990175650529263644) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 1135024762163740750) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 1044949473161969744) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572064459407374) (lf 1135002774548742190) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 9297969747952281223198) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695256) (lf 1071941932861472780) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490079) (lf 7969930263337716285448) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 140746884644876) (lf 1106053)) (node (lf 10773348923200854310916) (lf 100060390514742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 10603823134) (lf 565315) (lf 565315)) (node (lf 876611) (lf 1130531059349127182) (lf 876611) (lf 876611))) (node (node (lf 145140366778374) (lf 3293529) (lf 13288128560) (lf 145140366778374)) (node (lf 59926672416781) (lf 14362632278) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 864786791201767470) (lf 59928820162629) (lf 59928820162629)) (node (lf 197919140266084) (lf 16846258284) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 79724190736521) (lf 107212988088350) (lf 7305793448880598712356) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 1135012668878323776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 117659958689846) (lf 134705007206597) (lf 134705007206597)) (node (lf 64329148440629) (lf 1130512370469748792) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532423) (lf 783720897659125804) (lf 9076843028238220197958) (lf 118208171532423)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 1071984265065775208) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3359035) (lf 91268994875406) (lf 872488965)) (node (lf 12282355879) (lf 954868679756505152) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943859833552900) (lf 95669054717996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 936833944576983060) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3228003) (lf 108864805060676) (lf 13624270987)) (node (lf 1433647) (lf 810733704497758236) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9298113871936450363438) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 891802896575283236) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 123158389719136) (lf 936856480001851440) (lf 12013707411)) (node (lf 31339772796951) (lf 16912613500) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 1008911876090347584) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041811574325428) (lf 1130531062973005892) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118759605059732) (lf 94568939372588) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074925) (lf 10469621788) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1130533257969762312) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 8707529810309797806088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 107762072190996) (lf 11074117765)) (node (lf 12416491657) (lf 1335368) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 864785691690139692) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3260783) (lf 140750776959046) (lf 95118293082253)) (node (lf 855780147877691534) (lf 810742500590780460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 963869282075738164) (lf 15101206673) (lf 15101206673)) (node (lf 7449731119) (lf 882796796832153638) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147990677) (lf 85767142006812) (lf 9076897063737167347768) (lf 12147990677)) (node (lf 135801968418983) (lf 7084324429206577840156) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 16912449608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1044943975603830854) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663780156267462668) (lf 95668450983982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 94568603549726) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 778327) (lf 828747552983023628) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 8560172030501967134728) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79187223900077411688054791) (lf 3178833) (lf 108862657576996) (lf 79187223900077411688054791)) (node (lf 11611234443) (lf 138551552344140) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 1135001672419491884) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 2056240) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 135255500439656) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 98965710766132) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 864791189114060854) (lf 64327135158293) (lf 64327135158293)) (node (lf 130857723298000) (lf 107762541953072) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777044239291965458) (lf 86866250981406) (lf 8781623064364780814404) (lf 10256777044239291965458)) (node (lf 12953526455) (lf 810733699934355484) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687700) (lf 123159530176596) (lf 123159866687700) (lf 123159866687700)) (node (lf 1720445434319323198) (lf 1071971070926241872) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 999903581552459918) (lf 98966985834548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 864777994706092062) (lf 12819226783) (lf 12819226783)) (node (lf 123710025179345) (lf 698140415144149006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 8560262102494514708488) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 891789696731316236) (lf 1597573)) (node (lf 15369347237) (lf 107214598160438) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 1134993975838097438) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1130534357884059662) (lf 1892581) (lf 1892581))) (node (node (lf 1122439) (lf 3473755) (lf 15838576688) (lf 1122439)) (node (lf 90673421238059478307651596) (lf 15033720928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 105564793733166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 197919140249672) (lf 16509747227) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 79724123619464) (lf 95667175841838) (lf 8707836070477622345764) (lf 79724123619464)) (node (lf 101716973625493) (lf 138548129792072) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 105558217130048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 1071957876786708536) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 810742495423397932) (lf 8560262142076933308496) (lf 10134659209)) (node (lf 1466539) (lf 9298023790048298139676) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1130504670667014152) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1130538761970434152) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 118756785979406) (lf 1409392645)) (node (lf 15503646887) (lf 1008913531800387648) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 7822230229749414133804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3178857) (lf 129755526299716) (lf 24740957888523)) (node (lf 61026184060967) (lf 85771571265564) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 7084369478396991160372) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726061) (lf 1130531060825522212) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 138549405024380) (lf 1153030364848504880) (lf 29139004465171)) (node (lf 65424767508503) (lf 6715326497336932417564) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 117660629778496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 1130534361507938372) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9298113862040845713436) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1107970729612066824) (lf 16980386013) (lf 16980386013)) (node (lf 3457291) (lf 114358336749576) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 134150351650836) (lf 13221798021)) (node (lf 101166211170440) (lf 138551552344136) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852103) (lf 105564659515436) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1044920335768289302) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3277173) (lf 130855843250256) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 94567664304172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718215763) (lf 963869282075770932) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 936839992360697894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295670933) (lf 10469269532) (lf 8781541999571487998020) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 7895981168451274506268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1135023662652096588) (lf 1777753) (lf 1777753)) (node (lf 70926889558125) (lf 1071965573368102982) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990878240020267148) (lf 107214061289518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 936833944040112140) (lf 778271) (lf 778271)) (node (lf 3440925) (lf 9445615746041636225032) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 135250937036836) (lf 13355786375)) (node (lf 15771984011) (lf 639043) (lf 15771984011) (lf 15771984011)) (node (lf 99135164195684672269221896) (lf 117659287601196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 13154607172) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 3506557) (lf 140753327095916) (lf 96216999387275)) (node (lf 16308953267) (lf 1135006071808557108) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 105565330604086) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 114359611818032) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 107212987531294) (lf 9076843027138708570180) (lf 12282159251)) (node (lf 1515701) (lf 98966515908636) (lf 1515701) (lf 1515701)) (node (lf 761883) (lf 138553498501216) (lf 761883) (lf 761883)) (node (lf 8658067553) (lf 1107999867945271376) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 98966985867316) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 7896071241543333707806) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474265) (lf 738675560569667598) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162407) (lf 9076842994153359736840) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 7674728317161321299980) (lf 1597575)) (node (lf 125906229502117) (lf 12215148598) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130493676355878932) (lf 1876131) (lf 1876131))) (node (node (lf 1187977) (lf 3375457) (lf 17180917808) (lf 1187977)) (node (lf 130303739076749) (lf 1135030259721961539) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 95662746730542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960523) (lf 17181925504) (lf 7449960523) (lf 7449960523))) (node (node (lf 114358941237384) (lf 9664266307) (lf 7969822193439333613606) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 138548129792076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 105558351380544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 1153059505665212472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563860617) (lf 864785690951942188) (lf 9445705857616602398800) (lf 14563860617)) (node (lf 2056363) (lf 85767142080540) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130512367248523272) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1130537662727225452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 135249460641806) (lf 4630683653)) (node (lf 127005338427527) (lf 1135012667535679552) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768226848834) (lf 7084369473998944649260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1153059503249293332) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217674757) (lf 3309929) (lf 140750642741316) (lf 42334217674757)) (node (lf 34637770711055) (lf 774706006990356510) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 7822239241346715402292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 1130534359360454692) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 774704902311346204) (lf 1062968266563715120) (lf 46732801187861)) (node (lf 34638307581975) (lf 711654508266242076) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 622664) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1107993270875504708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 221195) (lf 11543273516) (lf 221195) (lf 221195)) (node (lf 12953559197) (lf 138548935098396) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 698139315498287116) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 134149546344456) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 108861718052886) (lf 2617319431)) (node (lf 127555698213000) (lf 123156241842252) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933166964745) (lf 11543314476) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1130537656955863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3252619) (lf 127557845188696) (lf 1171471)) (node (lf 167130062790702) (lf 95667175882798) (lf 167130062790702) (lf 167130062790702)) (node (lf 16309199059) (lf 963869282075787316) (lf 16309199059) (lf 16309199059)) (node (lf 17248936169) (lf 1130531060959739942) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822230220957683957892) (lf 1134992876326379548) (lf 7969930296323065118788) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 7084333436405832597532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 16912449612) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088509751603462204) (lf 1107994370387132486) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1302559) (lf 11677319203) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 810734799445983262) (lf 4228243487) (lf 4228243487)) (node (lf 123160269340830) (lf 1044920335097200652) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359007) (lf 8781541966586139164680) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 114360350015526) (lf 11208417415)) (node (lf 26941055131661) (lf 138551552344142) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 7084369475098456277038) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 13959913552) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3408255) (lf 140753863966836) (lf 96217938911371)) (node (lf 31339638579237) (lf 100065222443062) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1008906378532192310) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896947) (lf 138004279394352) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429708439) (lf 954849988058832926) (lf 7969930297422576746566) (lf 14429708439)) (node (lf 516123) (lf 819740899323330588) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 1130481580922486792) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249050849) (lf 1130533263338471512) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 954862082686738484) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 86866519457822) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1153045214564942040) (lf 85221681004558) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 90169349013516) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155659) (lf 3506477) (lf 127552744914956) (lf 155659)) (node (lf 55528894341157) (lf 13087703092) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922748) (lf 86866653708318) (lf 140750441922748) (lf 140750441922748)) (node (lf 876645) (lf 936833944174329870) (lf 876645) (lf 876645))) (node (node (lf 1188989884648439812) (lf 3473751) (lf 140748629475366) (lf 1188989884648439812)) (node (lf 33538393350181) (lf 14227767363) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710789) (lf 100067235512366) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 15570526312) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908618) (lf 1335363) (lf 891802890870849572) (lf 783713206245908618)) (node (lf 64325255864357) (lf 105562780581952) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 12214452278) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 135250333057072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 1134996726899245086) (lf 9076770970644182138950) (lf 118208171532435)) (node (lf 1548459) (lf 9297978754052024352796) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 738675560167014408) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 1153059507812696152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3424567) (lf 7969930265536739541004) (lf 1597587)) (node (lf 10847144912193109418018) (lf 105558217089088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926090784102505085681668) (lf 783720897994670124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 882790749048438804) (lf 1990891) (lf 1990891))) (node (node (lf 80396297311661228071944203) (lf 3539297) (lf 129754720993336) (lf 80396297311661228071944203)) (node (lf 1062952877763674252) (lf 711654512695427100) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 11677581358) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 1130504672546062372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570224147) (lf 116557896908867) (lf 9445804913718660546598) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 1135023663994601556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1135012667535753280) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 972885282054144068) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14564139145) (lf 94568939356204) (lf 9445795934007196483672) (lf 14564139145)) (node (lf 4362575917) (lf 1134992876326453276) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1044920334828765192) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 1153055653616320539) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1152999578522746894) (lf 11074084997)) (node (lf 12416508041) (lf 10939383880) (lf 12416508041) (lf 12416508041)) (node (lf 126457193447558) (lf 8264961094718503436332) (lf 126457193447558) (lf 126457193447558)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3309933) (lf 130855172161606) (lf 95118293049483)) (node (lf 96218744414351) (lf 86871082909726) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 105565196386356) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960495) (lf 1153011674963247140) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 107212853280796) (lf 7969930289725995352120) (lf 99516339626131)) (node (lf 101717107859607) (lf 9297870667660967264284) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 14362001480) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1130517868967493702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 878307492130979886) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 774706002561171486) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 1130493675819008012) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 7305793433487435923464) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 9076897045045469675542) (lf 2617434119)) (node (lf 7181017131) (lf 1597516) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 1135001672419475500) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 11141341222) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3187075) (lf 140751984918616) (lf 43432789794823)) (node (lf 7717953587) (lf 1135002773273673774) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 123157382692916) (lf 1744981) (lf 1744981)) (node (lf 17248919761) (lf 1130537658029604902) (lf 17248919761) (lf 17248919761))) (node (node (lf 30238650327047) (lf 819741998096760862) (lf 9445669822222513602628) (lf 30238650327047)) (node (lf 12416639157) (lf 95667980976156) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 15033172046) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 1130531063778312272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771350710796430) (lf 1135002771931029550) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 819741998834958366) (lf 12953575583) (lf 12953575583)) (node (lf 12987084341976450695248) (lf 1098963530625744908) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522847) (lf 8560226073697495678984) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 7305649320498383061004) (lf 1138821)) (node (lf 10773348927598900822020) (lf 107214598111286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 954849988058923038) (lf 581699) (lf 581699)) (node (lf 942147) (lf 1062934733740933134) (lf 942147) (lf 942147))) (node (node (lf 145140366778372) (lf 3359067) (lf 13959299120) (lf 145140366778372)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 15973179502) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059469) (lf 94568939913260) (lf 7969876235535350530084) (lf 114908697059469)) (node (lf 93091568025198314593337380) (lf 9664299080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9298122883533751631926) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 936849887965347896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 9445804931310846591046) (lf 118209782210711)) (node (lf 1564843) (lf 7896071240443822080028) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 85221278351368) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 1130534363923857512) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 9529851918) (lf 1409359877)) (node (lf 11745419399) (lf 963877535526600768) (lf 11745419399) (lf 11745419399)) (node (lf 125358554259650) (lf 7084360466799689891884) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990819) (lf 1130522263658627092) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3309923) (lf 114362363281476) (lf 13624500363)) (node (lf 26941189349415) (lf 819740903752515612) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 117659421818926) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845590572) (lf 1130512369127571492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161191059) (lf 1335440) (lf 972885277557686320) (lf 14161191059)) (node (lf 65424767508531) (lf 6346391615862070296604) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 12885540928) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1062957274601717828) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 94563235029036) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094074909) (lf 1134992876326469660) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1071941932593037320) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 9127198728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 108861583835156) (lf 13221601413)) (node (lf 15637880997) (lf 589891) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964805) (lf 7822284272944942678060) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1130512368188047382) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3285391) (lf 118761215164496) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 864785696119324716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097808) (lf 12080185396) (lf 15034097808) (lf 15034097808)) (node (lf 13503516619794991923246) (lf 1130511269750145062) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295474325) (lf 107212853329948) (lf 7674737355146901635140) (lf 14295474325)) (node (lf 135802505322663) (lf 774704902915325980) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 639052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435))) (node (node (lf 103914386137229) (lf 95662612439086) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 783713201413275678) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 882790748511567884) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 8707745983091911983112) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 114360215797796) (lf 9597689991)) (node (lf 15772000427) (lf 116553870327875) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 7896161321232462676012) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 12349300792) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 140753058660456) (lf 9961593105864873598986)) (node (lf 12148170899) (lf 98965710798900) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 864791189248278582) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753462198480) (lf 138001863180336) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10256777044238822162438) (lf 107212987498526) (lf 9076770969544670511172) (lf 10256777044238822162438)) (node (lf 1515703) (lf 810733700068573212) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 138552693194836) (lf 778333) (lf 778333)) (node (lf 1720445433782452286) (lf 1130534362313244752) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 8191210140077751713934) (lf 98960878886964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 864777994974527518) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490649) (lf 1130485979371716622) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260709) (lf 9076770936559321677832) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 936825693676109836) (lf 1138823)) (node (lf 12148056197) (lf 954863182198366262) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1098963530759962638) (lf 1925349) (lf 1925349))) (node (node (lf 9731907717) (lf 3490139) (lf 15972810800) (lf 9731907717)) (node (lf 90673421238057828838834188) (lf 15033172035) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 95662612480046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908967) (lf 16846340214) (lf 1908967) (lf 1908967))) (node (node (lf 936828446616682632) (lf 98965710725172) (lf 8781623046772594769956) (lf 936828446616682632)) (node (lf 134702591025317) (lf 9664315468) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 105558351347776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 1130534360702631992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416376981) (lf 878300894926897196) (lf 8707836094666878156880) (lf 12416376981)) (node (lf 1466523) (lf 85767007830044) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1071986464089030764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 129751902421006) (lf 2483134469)) (node (lf 15503515783) (lf 12886237248) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 7896017206044386557996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 1071941933398343700) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3211625) (lf 130855037943876) (lf 42333143932939)) (node (lf 61026184060943) (lf 85771571281948) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 819754093060210740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 138548129792067) (lf 972891874627551280) (lf 46731190509587)) (node (lf 30239992635415) (lf 7084261378811794538524) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 123158187999296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 1098986071620747332) (lf 7986798647) (lf 7986798647))) (node (node (lf 237595) (lf 1008900880973979692) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 117658213859356) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1130538755527983112) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 118756383326216) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3375433) (lf 135249863294996) (lf 1105927)) (node (lf 127555698213028) (lf 5235114051) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729796874311) (lf 9298023798844391161900) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901))) (node (node (lf 774704907479523466) (lf 3162487) (lf 134154378182736) (lf 774704907479523466)) (node (lf 35737416622125) (lf 954857688666898476) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 1008905279020564532) (lf 5704933395) (lf 5704933395)) (node (lf 16040960233) (lf 1130517866820010022) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516339626117) (lf 10940022812) (lf 9002902928456405270596) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1008923970718318668) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025498824900668) (lf 1130534361642156102) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 990895282651873428) (lf 954858784151855150) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532543) (lf 95668115193886) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 1130517865075179532) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 7674737322161552801800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 140748495257636) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1597518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 123156845821996) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 16845930564) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 3539325) (lf 135255903092846) (lf 87420906365063)) (node (lf 16308920467) (lf 864791193677463606) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9298023804341949300790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 138002668585008) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 89620801503262) (lf 9003074065242245660740) (lf 14429642899)) (node (lf 1581241) (lf 7084369465202851627036) (lf 1581241) (lf 1581241)) (node (lf 778323) (lf 698134917183275016) (lf 778323) (lf 778323)) (node (lf 8658067521) (lf 1130538760359821392) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 98961147322420) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 8265006123018195828766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 1130493675953225742) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 9003074032256896827400) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 7969876222341210996748) (lf 1204363)) (node (lf 125905692565637) (lf 12214362166) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 9298167906335885885470) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 747682760227078164) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3408225) (lf 107764488110136) (lf 1138699)) (node (lf 130304812884109) (lf 16912449571) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 963865983540887598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 747687708499165220) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941221000) (lf 9664299043) (lf 7674728331454972461094) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 116557896908878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 954868679756578880) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 891820488761327684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139159) (lf 878307491996762156) (lf 9445840965605423759440) (lf 14564139159)) (node (lf 2056347) (lf 954848888547278876) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 936833943771676680) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1099009161364930670) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 140747018862606) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 5100863523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 819749695282135084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 16845553686) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3342697) (lf 114362497499206) (lf 42334217805837)) (node (lf 61026049777679) (lf 810734804009386014) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 100067638165556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 1098968479434702884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645083369476) (lf 783715955829489692) (lf 1153052355081388080) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 7822131141761518780444) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 116553870327880) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 1130538759554515012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286299) (lf 13087637548) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 6641602572536254922782) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232471708) (lf 698140415009931276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326223) (lf 135249057988616) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 118757322850326) (lf 4764803079)) (node (lf 127555698196616) (lf 123151745384515) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259986953) (lf 94563235102764) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1107970730551590934) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 3277175) (lf 129756868477016) (lf 25840603750411)) (node (lf 167130062790700) (lf 95667175915566) (lf 167130062790700) (lf 167130062790700)) (node (lf 14295916691) (lf 12080234548) (lf 14295916691) (lf 14295916691)) (node (lf 16040927441) (lf 1062940781927301158) (lf 16040927441) (lf 16040927441))) (node (node (lf 1237015) (lf 774708756708950046) (lf 8560226106682844512324) (lf 1237015)) (node (lf 1515577) (lf 783712102170083356) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 963886874261880910) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131228) (lf 1130538759688732742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960965571011592206) (lf 11678277678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516143) (lf 810734799580200990) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1130531059214909452) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9002902895471056437256) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 129753513033766) (lf 13355901063)) (node (lf 59926672416811) (lf 963886874261880899) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291179273090748661770) (lf 819750794927980590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 16846028880) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3441023) (lf 140753998184566) (lf 96217938911367)) (node (lf 31339638579221) (lf 954863186225037366) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 12214435894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 129752774836272) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 1008893184392585246) (lf 8560226107782356140102) (lf 12282159239)) (node (lf 417835) (lf 7822239228152575868956) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 698139315229851656) (lf 1827037) (lf 1827037)) (node (lf 17249050817) (lf 1071975468972752984) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 954870335466537012) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 86866653675550) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 828747553117241358) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 9395634188) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p34817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc1145315855a042a989c853262208a2976c40f0ce2149422048bf917e1ff2414c331061220a4976531191361fea987c6350d214c3633f874b2617189c36a53098d224c1e94388b4a60b0ad41144551881a190c277842a8a9f153c2c48550a607020492053018ace4bfe26d854ca5fb1bfc32c8630a5f713c421552f98cb2141c94451d9882a476297bc33f25d922fe41b88bf0d194046018802d20214bd6338853108814bce96c805f117a4bc6045844991361eba1adc68500ea11221acc359071a0d6a977c043021a4b22940c1f325014bb60fa92ec8f7b23743de52ed8cd2019c1154443882e110a975c8cf0f990c9e03d844686470c9c1c28322a5d316cc2eb85faa5cf05f42ed854ca5cb053c2dd8516a5c714f42214cc9987633241da8c2e98770eac1d283a718754b8687e90770616416296fc3d50b9249c2396c70f17651c9e39686190e4d4b763be85fea5b723cc402c8d3100920264218808a5b3199c34852d78cba0882282c5050b354b5637f8724868b1bfc32c872486870d141a183a0a5a70fa41a951d1a3a20b0a968c837117d08360f98037051e0832967c15b06414b360548104a59702a408052c9815203523a4c74d0f091d163a286210e914b1e0fe823f8d0e08fa962c3e52475180e1c3838f080d1806301857f0c014b0e48288358702210c41a52c1868223fc413c8e5104d10de20a8659086e16ec28891b0a57f1d0c3a083510a950d2e1a5854a83b306fc0ec52bd8bb217ea95dc0a901a54ae60e281bf01a5137626e8706a56f02a408152b583fe09b4014529580be4a52959c33304554ac61f28400a55f006c31852ad8cea10fe207843ea557103c0358440a5531fbc46ac8cf11a94a9e17683a0a54b07f43418630a54708ac950c1090f4d4a7e04487eb8fd64a7647487a8917322e440ac8dd10294a6e34782292533042445a529791ce204294ac40f087e213e044884f11ce1e9a949c47108ae3672948c26b05994a3e78c83051c714a3627b928b91e221ee472887aa513105402484348e0b18c43a787050b3523b61e983f88f3323b43cc889f0bc910a62068428a50f239c427528583e60832380c74f0e014a0e206863908c610a2380c7010b354a06182863b0076083a93fc63908ce1a42414c3630fea239c414527d8e3e1d8a93dc4770b42125a06dc17d0bb607ba06bc0d7001e036a8edc3eb23b549c693885e4a4f306e41ee80e903c549761e9925ca4ef1c6c38a8630a4eb0ed4356875aa4e7179c938c3fd093f228c452883e83d707040f54499893215cc24f526f8b3e15742f0440b836e179427981c88813102c1c18408a4db014c218478d80161e343c5526b81560352225c07f089549a62f392678ede499647c889c8897105c2a386850895498e327842ea4c3198c34947f38c760832286c4170fe5140e281850d0b35497e17a83a0a4bb0eac1fe4445882e111292dc41503f6015401452598caa10ba92bd2550d21232647388c89c2b3854709859aa4ab494445b52538cba0154219484b9136212a928c8e90fd51d1e37f8746888b14fc222524f8cf6492a3f9c53f08911e5e3cb87f28f8f1e5c3e340b1838a02c2445c8cf1115493620b8444a497105c22352478d120b3a920c417248d1e8e3f385e70f46229a3eed2410fb9492636182d2a3ab12e43f1c79f0fc521a68ea8868a48f1a24223524583fa08fa8dbc5b7236d490e1e381d6a48323ec44e523f82b20524014523d828a054c014523b84d60b4a0ebc5bb03ad48e620b844aa46f105c344844aa46b07f4344823e908f211c3dcc8dd0f7148ce1df8406a44f06fc913486591f62192424c13f10921f1646787c4918b237446252318dfe1c8a411c7a310451d963a68764a45f23a4422522d913a220647d8880a42b4854440522b8fa6227a3cfc79f10d1200e4778802a453472c44f4889910223ec4754885914a22223cec79d110948660df9218a44f0ef40ec52259096226c3f8522387764802910c81f11ca1f5290cc5bd2431487e348921d908a23a445b521b8382071408152198796076290bc81f11ca23c290ac8fb1035484e13582cea42318543a1520f8f4223d2906c0b30d4a4802905c67f0e85482647c88eaa40f0eec200520586ee1002901c1ff04020e82900c26b054d47fe1c382cea3fb01dc08151e387a2478a8fdd1e707f547e641d87d391de1f4a8fbc21107820a8240ec8ef103947d620c841b0b3547ce26984faa3e3134c29b51ef82661c2428b51ed85da47ae13583c1074147a60db85b10391479e8e5883aa3cb0f0c0a691b095872c440748ac2a3c70b8c1a051e186de06c28efc5b10eb147760aa81b2a3b707040bd81eaa3b3196421a51d78fd2042647387f4820f041c00b8108915324141fc88418f462102407c7a3101d1e263c488a90c2547468e8876ea3ab234c48051d3812a05fc0d851d19202202e469880aa39f33e41b08cce825704ac01441ed838207b28e6c4db0a2d472e47788eca39320e48e3c8fb0fb9471648187e5914a1f9247cc8fb11f1470e05982a6a3830dc41dc8400a37f0f0415151bd8c2622d447388a8a3770ff48dcc8f911f620e28dbc3c703b146d62e285c918251e863d087d8a3672b6405f8b1a83af06fc0a781d6a36306fc0eb51af836e16941d481c88bd706e42e483d503c117a62f5856f0bd146b6351839b0b35) (ReplayFast.packedGroup 6 0x16cc28a48dd80c6237293dd27b22211a5688881090d294e5e333843f0c724c229cac8b525b14e4e34f889491d300e447453918c8610aa9c7d36d262211029c3d3870d1d4e3631c88ac8f1f1e3c076538b877a46c29c4c3e703cd4e1e3198432a70b4c1c349506b85de04c2652cca502d631fa3ded06d089a41aa3c7c7bd0f1d4da62c585fa8d2b22d4349c6950c0a1a4a999c5d903d14766090803501421e32288c51123b14c4e03a924ca5fb351c0b58cf8a5f7012497ac64f08654afe2538b20a5333ab4757859aa4ff0e541ae527d891e10a293dd2992219478e31b868ca35b199c21f511180c64da2887c6690451443631c868ea0871a0491c48fb916a1a32477c27d05fe1e6a474c48f25051ff63fe92ac91cf195421948e587d20d5246fc0c3005123769c2867505661ff2469c7830811233e2ec81ec916716dc0ea4855894e129482147fd90aa1ff411448b191624444226910e9163118422a910c8f8b1f14005440b8b4a102a457c687257d22b6334927e914b19b498948a38ea246b244dc45b26c9226602c9368912f017498b4895882a4bf2449c06b2665224620792f48a3b01ac28e47f383e61fca447c74d24f92236262927a839306dc0e441e38372078a105c1f3041508260f98208841f07cc10741cb836e072a0e6c1b7039910962068424884f1034213442d881a10b243ac36123c507960dc81e483c306e40f041df8372077a112c1f5044911062078440845307d4114422783ea089a421c46725f504a642181288fcf210c3f347db90861f6a3e0c8a50f81218e45288a2906f22944314795906e1e523dfc8370f7d1ec641b87b08f27226c3c9487391362232429c89b10a51e46469879090c3234c430404191ca010240fc8e5103d1ed647787b48f3723bc3cd485d91de21723ffc8fb0ffd029e47d80a68f67233c3d94871919e237a23fc8dd08fd216646e887085d723a4175426991d209a23dbc8e90f6d1e1e47387868c9322cc32446139162184a419c8af0c2520c645686128afb22642be482f912615f240cc8950af91ffe447857c8f83225c2be47b5912215f226cc87509b11ece43984d888ff216423f438190660e023d2c83107011e6e417838085d7206417542698ffe09a2094c7c10251029e3d980a68f231ed4053406d8f4a01b2020c79b0081002e3c8800a8f1f1e3c00547878f0e002a3c9c79300151e563ca800aa70b19d403584a7087d4d2e0df934aa7071a04221534f80ca4d3a9c0c5b725794ba62b292e8a63301ac98c532988ba4ca2193c417064d4b5e0fd92d689bb1d3c26e420d8c820832956c06b2559036e0e080daa4f3174c93c526d882a49b29bfc3e5240d111603f8444a4b3105492c5263882a498a286c07f0a1946de0df91b68263070c09847078e9e1c1a13bc1ff04ed120e20c848283a706fc0e941d5837e07520edc1bf03b508860fd82208863105421846a38ea21a8a3b1c74d0ec51d863a687608ebf1d343af42f984020be20f4c1c103d107be0e081ee83cf07040f347678e9a1d9a8efc3b723bd10ce20a8432885f10542175235810248d2929c41524a54106032806b20814df61ca838f06a910f6333840f261210f290ec1730051181e233921c8557181c367422b8cd207d49bb822a854b0a941c382aa91af04cc0d6478b8d0a492a308c8b7116a23a4473878b11ae002c308873aa5f700f497d537b80ea4de6340924a86b7105c29e835aa64f195499751ed87d247b23ecc7d90702229441947fd906e1ff294dc5810a9149fe0fa82b52535487601e927f243a4bea3e7c73b264e1f3a9bbd2990d214dd631c92d8a5c71a149715373913e21e64778878a5f7103431c92faa6e347e41fb536b881e4daa3a3c68706921d1a287c081246d04be097859a8a0b143c282442b881a10aa9b7c6370d214db60fa822aa68707d43349342a62707d49a782bf262508fe03e81fd06a208fa9b5c52708814c160fa9304a6d319a498b53678c72198c34753658c6e4b62991c6ff0cb24c8a968c7b125a21a3a9b1d2d10f614d869508084a65b151499647af8f5e0b6c44d8816a67301fc99c4007800e03b2934c67b088f105c03a84469157171c93440098cd61a6c39d88d911c623a441b88ab0f9e184c004816e918723a446147bb91ce1eea9afc28d0c7e124c99e535d8fea0b6a9adc10b055a0b6a94bc1f5252d4d6636793578ffa20dc46853558c9e20b6284931a8f9b23ec41683808f5b1f3446787aca62f07d498b53538dfe1d029a8c8370f9d4d3e33684b5087d147619893188a3314642c0851ca67f01ac99f4435882a10d29a6c43f10a303b43de8850a69716ec0ea529784520b743fad2970fe94d2630c8740a68f0f8c1a9838508011f2647387c8a68b0cd439d5343866208aa997c415265d4d0618c850b0e514cfe9769311011f07d4047533d8d361ac299dc12102dd4ce633d850ca66f188c3128028a66b0ab40825333881e0cfc97a931926234c444295331882e192c997c04f08654cb62a1859aa657060c0d8532980be4bb2381c70307410d361a6834f07414c9e41b88e2a64b23a44558612a647144418c8728a643007c06c52b383ea0174047c673256502360468001011d4c6e20a931aa63f1f4c3ef529d84e60e82422d29d10894c760e7815ca637014c21a531983ea19d411552a383ea0cc4951808ca62f)) (q (ReplayFast.packedGroup 6 0x1792a9dd22b0bcd54e60f195378fba1792a8ec5672a3954d68af8fe708a645faa99c22d05a154c6049811caa5f0f2c3b1544b8b5a512ca7354e58b7a5392a86c5bd2a19548e1d382d72a4554b604e811eaa57196c110550f8b7a543aa94c22f04a9549e1b784858466095216ac57b090a13e2168c2d5071e0b42a92c14f269553de1e194f6a4eb1684a479274aa47098c14a54c388ee530aa90c4d30ffd547e1168358aa3b053c28a551b8b4e4ffaa8cc3e92a2f08b49bed37d059d5456420857caa2716dc8f2551191fe1db2a87c14d2a1b0f2c8d8550b81d20b0e36682c2aa13175c2b485faa9eb16d4a7a55078e1e0c42a82c7730811540e2718130aa030f9490254ff877a4eaaa7ec3bf0ec953ee1df8781080d07962ea83e10e720792a6cd4d911e153e61f085d50edd045e04e8116a9ef05340e954a182665282a7ac7810ec907960b58771238a0792924c0dd249153ce16187e5101953c61dc87a486030c040e654578b66515aa77c49b0af21782a76c22d059d53ae3bf8408a9d3196c32b8766a9cf1ab42d6875ca9cb0f2c3b254e38b5a49d2a70c3cb03ad537e1bf827b061d485e3879216a9bb11dc24d54db8bae17faa6cc87b09f5535e11c92d28d6b1aec35a8630a9ab0f5c3b653ab87c64eaaa69c3b10e1e1d62a68c21105de0c72a5ac3c92969533606594cca99f084418e54cd818a00a2a65c21104a953261768320a98f1ffc43d848509ed531632a8434a9871f0447a54c1a3ce1d6aa5fc477092952f62db91b72362012c06381410051485e1d892170eb11f8641387e0a97715a430054b58b6a52d2a5cc659086552c61e394b0a96f137c09854b58efa5242a59c77d293952c62db9448a95f0ddc04a81b0a95b0edc2d886a50eb552ae0a68320a953084418f54a7877651a2a52c4db0a95528e0669218a9431c24190549f819a074aa4ec4cd0c01526e2eb85690bf9526623b84baa92f04cc191549582aa0c82a49c0790051524635e8764a91f23d443185e08fc71f8c25d548d8bb2476aa45d2db05254b0e39c82e32585516e1f6945aa9130f843b69487a38a078aa42c6850885520e2e8847728f55206366876ea8ff0ddc9bf5471a8e212da90bd217062151f61b88408a8f71dbc43484baa8f304cc0e45477871e0a8aa3ac0b3039951ce20e81330a2951c64348770a8df20dc481546d8f82240aa35c87b09ed4b0e9618770a8d30f9420354678ba210ec39c855909a614caa32c5b72715518e39c876ca8af175ca2b5461a7fa1252a2fc3ad0b4e02fca2ec13d0399516e07d88cea8b30ddc20454578aca17f2a2ac0fb05a5514e43087d6910b221448154518d0a111aa27c83711e951363569275017e512e47988610935512606681d8a88f014c473544586d61022a21c15f0e5e0d5aa20c22d0599489e2db9226a87f16dc0ec47eb80fe49323d2c3e306da10123c8c64727c1154602c808488fb4f7c3f5808c867b00fc9f992250aa10746025815d037e07442cd428783e6103c3d487a724a204249439285263210fc220828704f60cf419b81650f4a1e3423e8790825701dc095543d8cea08a2a1dd29f27c14ebe03c93aea87300c494f9422a86f18ec347543580f64de29c8c4f527214e3e28f8329271d50ce917805d03ea00cc31c878d085610a423e85a709761e7c40c54318cba4cba40dc7cd10360c42a17c6690d2150b61de8400857b05843c642b98c7600c433480590f521e9c92881090fe6083c44c910f26da0b8c1d682b9057a20063e68801052908261828208a857191418580850fd6083aa14c11d01ad4c76025931ca84f220c2995425809e10c2a11c63b27c1503632e940ca8430f8c8e0541fa78e0232a0ec089278f11249e3541b8cce117c01894198c76502a13bc2770741505e31386170e51505631d866324ae4f82a09c02d28230164044540f8a7e48daa06c0550869502e9688088a81318e4a0054078a1249b2984c663094a4c22a02c647250a09e496454038c9e4cba288c0530a21500621584290b4e134c9ffc49b27fb218440c53058cde4c129fdc081249d4fe63378896a7e70c1c9f953f780fe493a9fac64708514fa6337802d27d14fce322820ea4fb191c93e53f18cda00b42529294a7df0bb41ab53ed8cf60c9a9f5c66f00ba4fa615f93e781124f969508228a7c7115c3475309a61210fa90fd21f08514cd6037810d01524cd29f0c03705124a129efc03d060a083a9eec06706624db29edc53f26254f6643d882ea79300fc22893c9041d4f5e17683e906ad22e616d88b90d254f562bf854ca7a7185492553d1878248029e7c15523994f360bb8130a7970f948e053c9a4a222dc96c53c7917a1a4a9e2c5890bf54f0e01f864727820c144268797041d4f06278842aa77f0eec20093bd871e0a9a9ddd281277318ec92b53b7807e18ec34788b724a24a149dac27925dd49ee334927a8ffb19d403582b5094a1ff299ac67500d6042499a8228a7672ca459593b18aae2c929c3c66708ae10fc94388b5270d4ebe165868324894eb631c921f11d14dae034936aa7570db420053a9900a1e929d3c5e50f6a227a428c065269e0adc42853a585da0c72078c2730c6103be3dd80f1000603ba9d1c2b70d9d4e8615b8ae0a73f0f9c20348478c7e028401c828d0182211c214539d8b6a1d7a9cdc38703b14d0e0339342a733) (q (ReplayFast.packedGroup 6 0x19f41248c231b9e10344c787890dea1a64318498f8cda37449f6898e984737346e281f3002600541c4839700a6193c6de831d0c620c1437a899518461b2c3c44edf8cc61a3c235845f08e6373c6e88dd900a6503c91b92351b7a36fc28f832900b64cea614cc291b813ade0e281c11f3530a6429804907120e6c15388c71d1e1a6c77f81c5038230a4320820d0fda231440a935f0d6256046d58f9b1c0136ae15b82da985301240e281c11d52124c61482b7013204046fa49ab82163852463ce8f10a60e241cd82a700a2011c0e281c324b600ac10b89ab051a231c6cb8dab1d9a378615a866f00ba0b6c3fa82289b5707140e1925b0482091479586631b5655949874dab87220e5c22f84731e3e3c9c91a92370d12143429e8356918f0a340df84930c7e4d7c6148b4f1862231c15a884b085210b409e8e1f1afe09142358e309357011c0e281c324b600ac6e78d770c7e26ac6e482451bba198cab449ab838a070415a866f00ba08a43fd84490216263e2a88dba90a70e241cd82a703860e440e28853135607ec101925b131e00a420b8eb71b560a349798de51b9e37446e4956f059e0ad46ee82511aee114c4e54dab882e0e6c0df83911bc23e5c7978f511b560b3c76f82b513a202fc4a04dab8cda00e412182451b563e24229805f2af93ade745838907360a9c0e281c3135607ec014898f0406214c1c892f3059e55aa4d5c85307120e6c15381c3072207144d58eff1d6e0b3c0fe89bf00513ade77f81c3038a55b49f3956b1f2e3adc15a8edf03fa55e4014556baada07140e0810b0386071471981fd00521054abd53e7aada07140e08de5056e042c6dd4eff9dfe55ac6f04eff85120a3475b4e339c660adc1598ee29c6716642c785870b2a37e415a8e149c1f07140e0810a93570e241cd82a71dfe26ac6e5485387120e6c15388531dfe372c4c789ab9d460a3c0e181c51356124c7078eec931f372c77f81c3038a07ec92d80291dda105c2498ef1148a11442298efb04a2363a435cecd05663802429c85307120e6c153957703860714435828b051a37140fd925b0052373c20b8dd1131e56046ea89b1889a29124c7c28d082e37440e281c30516371492d8dcf1b920e6c1c8898f059a36ec4d882b30d5a27424c7c06b0cea263c6bb803308a6258a4d8cdc907360e241c88587059a36ec15986e10eca27a24b1c1c50382042c15693e692bf4a84044486b87120e6c153957710a638cc4af89ab2b02130406e86c303860e440e281c11ed2561c0fd80290c3626c44b182210ba611dc8e084bb133e21ac1ea87e703c5561e36f8258ab0b0ea4ac1c3d507f526ae0e181c5134e26ac0145581ab0212442468dceab0337542498f229ed3070c0e2898f2b0200a44d889ab1ed22692ac0c9ad134e26847b4c4c31cf9257e1cd81c3072207140e082cd2ada55ec01489ad12be3da44d3557b838226c44d589631ed303a470084931b7538ce0e281c31c1f1054014861d0865263e088921a90a70e241cd82a72aee070c0e28853005218744c784331e5d263e76f81fb1d6e378431287910fd204244c7924b1ea1263e0e281c10cea01ac4c7485387120e6c15395771dbe378436181c50382105420b8f2f1ea200e433a806b10a63adc1448647250a383c3f448539dbe105c7a8806b0cea105479780390c3607140e0822110a63e241288dab08a602243d38e0f8212263e98b8229262a383a429cedf082e3d440358675082a3cbc01c839b036a06fc1c884510c7238cc7b4884b10a610ac21488e9087e11042d3848909a6172c3da88670976037415982cd128202fc4c74f6980d619d40e281c10ff622f4888822927c6383c1568f691f3704440804e33882a3cbc20b8f5108a21a2c76f806b007236ac12e8315062e02247198f9b0f5248bc9c85577838607140fe8029082a105cabb8de11e5e3d4401c957b1d6e090c1228dab1f1255fe235805f0cce55f631c940aaaf70a24abcd57b1f12105479786470072105c7a8824b1b56114cabc557b882e3d4420a8f2f08a22692abbc415082e4bcc1458641135655dc6e78dd1007e55ec6ee866708a2495e92b87f2aaf7105414589ab2aee373c24686df1ba955de20a80370926124479195770dbe3caaabcc05f287555de1458417082a3c7c32086672aeb1fccab9d251116e1a32979c417082a4bcc14689ab09263aa478f8243048a365c795845f13494bce6e78dd11b8a18fc12182451aee3774019846b25e555c6333940aaadf37946f0863507120e6c1538dcb03860e440e28dc9059e0ad4ab6828b1b8a07ec92d80291b9e105c6e8806b08a222b2ab6c1c3038a263c4c58028aad70a2c6e252f1838a070c92d8dcf0cc607f4ab48029082e374422882430d1e35dc45e803300be4bc2ab4c1c50386496c6e780471aee11acab3c68f2acb22f4ab1c4490119223e2dc83c5111d558605f81caaabf08b41b7825caabb05541ba81aeaab715745895453898a168405f81cb28a65372aacc77b0b4647ec3ad555783fe07f41665555a432012ca86418d830e063401455538b8e06dc2d287b4aaa309c416954dd8b425372aa7c6b90d6618c2aa6c7170e3a18c2aa5c3eb0bb6063c0f555498c421854394554787d605ec0f355458bb605f40f4488789721e7c44355438bb605f40f5554187be1b348e8553f87d6062c0f3553da456) (ReplayFast.packedGroup 6 0x4d6e36b8eba9b4f4fc4917802d0b32070c2c785870b2a071492d86d71e6610a43029295094e38544b182451dc52e5e1448ead0dae3d5498282451da1211673595770c2256444228086947f39ac14495770c2256440438427108b017c02e8ed1048a3ab2213c02d0111021e0e181bf038a37746d38f651e9a00b422c840f00be4d6c04382891d6607ec92d8f2b172e28fc52280b50052014471884270f520222213d22f0f1a04dc21340879bba369c7b28f4d26b6017c22c802d038606fc0e295931d6607ec92d8f2b172e3164522802900a2086c7188ccb027a021c4228426ab274d6c02f8459005a07140e093f1011250ec7c687a90c0a1edc3dc8e0b12c6042c1658edaa6b7017c22c802d038607140e0848f1e56496c7598289011250ec3d58605102a4a54253935b1c155646308924f1d0d563eac78f2708ca3d82ac7c46908de3c8aac6cd7f0492364c10487ed102a1b8c16f83f51b71562e36b8de4ab1302249509304ab0f014c71655819daa1194766536180ba4d84982557b9eda119479955798dae1bd293ec02d2af23b547668e9f0f22489493e5579805a017404487a90f4e494408493051d761e4479955778c223a1c37286f4aae337247718ed110a237e2ab7c2cf1c1d511e01680331b9d50ae12282cea81719b494a50118c8e50ea7a0d1d72609368e6d1845d08a63c9a6d1cf1f08d23d22487c031005a3712308c6f50c221b6c37a86110d3e502c735839b03860e241cb8595038a503c20a865524b60a847a08d771b0e367c144845708da366c6d18681286a410c08c853d121e18c421786c10e2a1c1a7a0c1c50386502ca07925b0c2239ac238845f1baa40448378f45284650d43f88e0708921542308d40b038607143088f4124b6503ea07846b08e23c8aa07cd9f08c6365a7a0c611281639ac0e281c11e8235dc6d78d870512508c3f688151b560b6c6bd82ad023e04027a0c47308e2117c7b08dd520223db48378f450512508c3f687f1102a112416d82b51daa503c6dac8531ca11846a058e6b0dea18446da847308d6117c7a08dd91b8a373c6e880310caa511c21792471b7a141c6dd8de700b250aa7a0cd810d1649026c0c5990b1e161c2ca92991b023d526dac6111cd635dc6d78d871b03198c31d957328451846a0581c3038a496c7a08d771b5e365c331845108ce366c6d192471af607140e181fb082e00a40288d7f0142496c6cb80390c7210349718445249a492c6da8d810a3e1a2403081211b161a3419f86109e8307140e1925b0dea11cc235845f1e4e3ccc78f86e71e82105c97187691e79491e1cd8391038a07040859247064d55ae9b3934f1c013dfe7bf93671e4d49069208258aad33c7c9e38ea8a83721343d8808ca817507c6c153e78c4e1b029e3c05f28354d7e044805f1cf14cde03588ac90a3028425a88508e8f14f43a3530fa61e1a0c33f8ee8a61f3e8c3438ee2a5e7017c22052f18d3e4a92968c6650d2148de02f808a9f37070c0e293369f2f0b3c0854eff8eee33a237ace6b0dea3a2a429c05b01091ee605080c08deb0e241cd82a710a61bd43dc8d831dfe012473a828d1f353cbe73c84511d0d3bfe0158d770092011c6e78eff1b8a3e5c7978ddc9f2f18fc3f99251116e4de46e8845125b11ee63dc8dc0908f017c0e281c102160b2c6e4867512c51ee637a885300561ee47cb805f108e48dc7058e0f055a0b2c76d86750452258c3fb845324a23cac10680551d6548de02f863508be55c2423c05f005648dc4238f2b00aa3acc1068f899f121fc2423c453108d48de31a845f0cce4b44a094f9780564de41468f4d1f2e1ea440982db055a383c2a88e029f2f18d42cc81c30b1e161c2ca81c5245e4944106929924b63c7c249846b0851230e9e394128f731bd4429802b118619049f087f1089248dc3dc805f01091ee632093e10fe211243f687b9051a00ac042800300b203042488f96a46f1b7c37a4f9b892631927cbce07286a3d12461c6f5051a0e241cd82a703860714461925b1e5f319436f958091870a341c4839b054e230c6324c23908a0222461c4910dbe41ba451c1c503820b2c08548478926211a37ac39b0dea0ab44298389054e228c0158c23118635dc02480471b9e3bfc6e2863f1e5d3d46928881291870a3416d8813118649449af820d1ea201540248d869ea3365c0238ea8984737946d7828d00923ccc249809915a5228e1cd83910dea0b3c16982ad10a600ac6118eff11461904797d2851dbf1fb440a82da98470e6c1c886f5059e0b4c42981c50386496c156802b18463cbc7a88edf051a0b6c40b8f898892021276fcdcf08a63b7a7a8c1c50386496c04487ab102a0b6c1468dcf0c7e4bc41228ddc9e5f0ab46f28f33051a09147c6846b1171308e0e281c324b6017c76f8c23118e3d5276fc8c71ba1308e14682db1026230c9af8f1f118f1a2419348a3805616642c785870b2a3bfc45182db102e1124042805f18451bd646386f51cc530a62e4953898470c9c94c48a38cc21a2433e8ead1d66017c31a845f28151bd637a88c71d1e3bfc10687ed102a36ac0e281c1021637c237acc2907120e6c1538853118e3a3c77f85870b1e16642ca88a3005637146bb8641250a1fa408486f51b92263e02e93048deb1a6c6e2864100564a1492888b70fe211243f487c903e6004c00a8edf1bba)))) (q (q (ReplayFast.packedGroup 6 0x6fc1c881fb03fa0a8436d86e50dce0b3c75b8e332ada272449f89cd0c2202fc6ee8de51bd6114423387691ba237641ad8de8902713bc54447979e5e39d2043c003010e1e5c409824b1ec9204e001808703fa21143cb8f230c723754735839b03860e240e2824704860a84409906f27c2494445b88c90052105c7a289ab88a24dd2464d06f1e1e0e241cb8045013238b418e830515991e5e001808703fa211473581c3038a370412582430f2e105c04d80288f2f1e5c7958eb31e9a123c01c82890c8e4a14226884da44a10a23cbc5990b1e161c2ca886b119223a49d6884d0cce1e5ca11929891933c7c754866710df4ee4a11486b88ae118c78f48139baa0a2483746118c22373a060ce9b07ea39ba043c0870996021c06094351cf10aae2cc858f0b0e16546e882892531021e1558e7d000639ac37a8813010e38cc36b87af10aa508c3f8884b10da23a4435486d8caa2166024843290ab382c1598eda8f5f3a7c1598df4810f204c1c8839b059a0e2415582a1037e021c4c5893f017e2732043ce7d07220e6c16680c10006070c0e280870f5e00a2423c099159521160e181c5082a0124014481387220e6c16680c11cfa000c7358dd11b9236ec15987af0f733e6c92547af81322b7c57084c315b9030673e80031cd60e6c0e18391038a03043dc82cd0f5e37246dd84a70566274c570809900511ebe1c8839b0f720b34060838905560a8473e80031cd61bd43d788451026123c423828918b1211e74f90411bea19d425380a105664d32422c39107360b343d781c3038a012401489a1148e0a2440bc4a71be91ebe0e181c5089a204c02480290f5e1b5c719898b13a60a2442a48139d5238047668289094e0acc61547b981820e241cd82ab054239f40018e6b0dea3704265957910261ee422b844d1e551ee60df87b901322c3c55980bf15a11ee60e181c50f7200a2409c1c3038a012401487af0f7326841448e628f5f0e241cb845708aa53147598f790a0e14241448f911c620c94185899289970e6c1c8956e81830e241558e7d1cd61bd42c783910b0e10540608dcf1b923714226806b0cea00fc3fe8de50dae1b646ee910d116e22d4917925102124a1c94187f304524ab416b84c5080e17fc51a40c189960e241cd82ab0542105400a8e7d000639ac7b480c10c230a2475444cb87361bd420a8e7d1cd60e4416684cb0c2238cc36b87af1db63b34333845727591ebe33a82b31c0211349d68e0a8c2327444ea848f094e3802265cdc91b76129c15989d4855739f40e281c303f6000c0238029010e37040e281c303f6011c014925b1cea030624789b0810f105c73c40039cd60e6c1c881c5038255dcac880031e8a1ee47b68087059e3b5408582b50232381c25a8ae0810f55dc0018d9f2b223d1402f88131cd637543088087038607140fe80c120de0a241248f0f09960aac01484151e46114c80842ab80be0aac02984531e45132e7878e2d04133e2410442ab85120224a1d87a90c8e494479182092b0d030673595770c225644122808680070aac40980031cd61844abb9591010e1bd426584c301821ebc2478dd1108e21123d7cf1f094a1b5c79940c180060aac40984cb098639acabb86112b22021c37a85990386163c2c38595038a496c36b88450f5e4a647aa82890182558c40b47af8b32163c2c38595038a070402f84a5094e3aec70a82890216022415687ae908b28fc6e8481383860714487925b288d132e15595910996374422c8e6b2aee1bd43088087252a19b4ac544cb9cd61844abb9591010e000c24784cb05563c7c22c88450de9132e1558e6b2aee1844ac880870dea0e6c0e18389038a496c15081c50386496c2cc858f0b0e16542659299051231aa265c1c50386496c22c8c6b051226aa155c0031cd61844abb9591010e1bd41cd81c3071207146bb8d9b091e365c20a925b0542361c36b82891b5e12944d6802900a6204c6bf40038dea39ac30895772b22021c0e181c5000635dc42c8d8724b6365c36b8d9b089a00e40e281c11b5e12943368851099635ec437886d021648bc46482ad055610a242cc3890736080c15080031aee39ac14486f50c2255dcac880870dae366c6d784a518bd204e1c4839b04060a846bb8e6b051200dcac88d9b0c2255dc04386f5072207140e081330f7236bc2528ad52b1a3e5c08c47b99cd61bd430895772b221b5c04340038dea39ac30895772b22021c2cc81c30b1e161c2ca81c50f7211642328dd11e3e496c94c8289000603043dbc6d71ea903060e281c11b560b6c98a8e02800700b440988170f6e1124060800301091ee673595770c22564404387b910b2374251fc4a51bc9216602f81c3038a28fc6e2925b288e373c04487a90f5648bc42c8429099618146f29295108f129c4238dba947f017c37a803101121eac42c84cb2b15211636b93f11e651ee642287b907120e6c10182a118b11ee673595770c22564404386f50b32163c2c385950f724a644d5d3f126b51ee6422802d1cd655dc37a86112b22021c51f82451da2017404487a90f4e1edc08487b9260a26aa51fc05f2aee21140168e6b0c22564404386f501124fc43d487b70f7226ae12286d70b320e6c2c783910b0e16540e281c1059e26aa265c4a50995211651f87a702121ea473582892aee1bd43089591010e21145cb93f11b4e) (ReplayFast.packedGroup 6 0x7140b28df4846f00ac11b44b3821e486a11bc0311d46059614e80d881d73a2c001800d00ae03ac11b80790966205c0b28dc9005a022422488bd11ce23a20b2c003046e01e42598e8b01d6205c448807700ae19a40b29447005a00bc6e58dd11b7e230c6f28dbd266e4a8c31b8dcd2646379a0b2c6690006015c0068e8b01121e9c2248109117a443c0b282b511ce443477641658006015c33480890f4e04249b692870f520e6c1c88079059e01dc06e800d01063a2c0da81c11eaa396420792950882172c2968165020e047c26088e728663cca448c00300ae3bec6ee8edb1f1a00b4ac44817800600344d688171d4a3d3240bc45f102d12ce745869f000608dc03b807901d6015c00686db112626c42598891055a3a94001805701d608dc03c8077096636046ee8dc91186199c88786ff0212379c45a936e9b03000c02b802d01121e9c0848003046e01e402b8e87221e399a4d8c003046e01e400d801d01063a2c318865704b1224e74586db0cfe224c7a68dd11da239347a28f5d005a11c44af92f691273a2c461802d13623a9476d8e5511263e4a4d8c45f2839230e6ee8dbf1b9237a422f8892912308dc74586db010607044d844b39e9a37447a2802d08e2507211bc0eb046e12cc4488f4c912b2b0c1178adc9123374470188c3102f11ac9298f1e89673a2c11b800300ae003440b845f0cce3604259802d01124a543d38449250e22f46e788911c26239cab5489180ae01f46f688911c32199c7458657003a1b0c34f8895254a385c9f14dcf800601f474584a7096a225472886db1cb1225602b801b11224dd46e78223261e3a2c7918f6d1eea1a7c44a93651ee1373e0068e8b11ce1b6c79944b38cce117c74581b51b7639143d487a7245e4a1c21f8441095a12cc25388e7288e50246e74d8188be000c02b8e8b1b0200b46e58dbb1b92229446e8de50db637526c0c00308be015ca0e490f8db63bd2428c675112d205e7458efb1c163774001800d1d4a21447c680830db6046495f8f64846f03ac00180571d16243c4d680890f52494411b8f4d1de20aac3f98eac846f000c02b890f1d1603ac4d680890f4e4a1c11b8667252a205c9e38dc4902f3a2c36d93c7102e41ba11bc0030106096411b807d00ae243c74580eb135a02243d392870f52494400d8efb1d6637747058e550f2250ec42888911e5619147c68f9327263e424d6c003001a26b47528f4d1ba211c47a286db1b013a9622f845311ce3caa6e2cdf5269e3aea075c00301060204075825890ab3bec2358eec81d7000c03d808100fe015c74580eb0db6494c42a8f011dda3b2c6fe8efb1b9611ac9f4485590aa37147098e0b1bf24e347004dc59c8a1e9c2248109117a23a444c93f91f1923a676d8ee326ce3b3242ad253288e23a442a846b1d9a392444c87fb0892214a42ac8e9288e377472a8edb10aa3a92474ce0b08d63802075c083000602041c8807b07360b3403f8057023223a46e280eb1c1611c470340eb9d6e11c47288dd51daa00b405082b301d53ade6ee8e551db621540168ea5814203ae07587a710a5371603d807f0102015c7528ddd1caa382c76d88551b893a96040807b1d4a38cc56e4dab9c0e39446ea8ed51c8a00b405082b31b553a9600d8e8b0d3e195c00e86810c6201ec03f808100ae3a946fc8ded1b7619a401680890f4e112408488bd25ee1a3c70c8e178c6e1bfc70b4ea5810239143d381092222399a722d4131b8123a6001807b010201fc00d8e8b1d9637f477d8dcb1c8a3bd4334802d08e24faca098f010f521e9c224869f0d0248bc08488bd11d24bdc7768f07112a4dbc7824e6faae23b2a003c00702dd397e0c181ac9c63486c707c10d0005329695c800297a70afc25a8ca517a537ae0068043000537160169413014236ae07587a69b4f0acc1988551254208926c3c39b071206fc0e280d301ae01341514d7f838607140fe8081005135ee323803f1aef4a7c94240eb83ea1eec0848229044a03ac30581610f0d30ae2b48442972f11c43349418961f129c73c4adb85662b7a568c5d503c52b0603d8e0e956701e40854a3fa81e55f47914a35965628963bc8b0a93ab3bd47b693051da9274e2d883b70eb527460b587391cbd27368e483fa9363047c08349ad9df6117c778499f908e12a42538f54927f20ec1fb483d900a20f2464c4a91bc921368d98ab8908f16642c785870b2a381c70a84a51c0521160e08ac115b62c1c0748df08f8b3b7ca11476988b24fc237ac2b526ba4c12308c7c5027d021e01f8647109a1e42001c0870dea0e241cd80030c22011c15086db10da39ac1c88dc11d1e211416982cf248e092c3cb8768908b011c73182891d6e37c415b88468ed33a1c6e08e63282a3a3a308c6f5010e1b946e081c503861da401484170dea000c043886d1cd60e241c888450db61b9c46482470486100c49f861105560a247598ea51d8e11441fa8a24927f03044cf48c9873606fc1c882cf1d6e38cc4a0956d017e2742422c1c503861da401484170dea000c043886d1cd60e6c1c4839104f20a84121893f108a3c7c76686db059e3ccc75b82b51192380249fc6db082e3d3476d839b07220b3c7c68eb7056a382c464c4b513a9211620b839b07221b6c1678eb71c66272c2288ed11c063d5488887f51b551da637a8003010e21b4735839b0712)) (q (ReplayFast.packedGroup 6 0x46403b84b10ff6112421f802d005e36f2258d30513aa1164768443f9b6a11644298e4c857b07040838ae1133e211c25a8f44846f3d5422988e71e6506d6735802b01d63a2c20b8d7f036a000c03d86d71c661d1c1c8839b059a020c08c8ae4836b03ac9f68e8b01d61b5c07593f7082e00ac6bf8e6b1c660e441cd82cd02ca3a2c99383970e8e5604ac7957b25c60d7473e84651c02392479e84a9067e31fa0b2ce8b01d61b940b281b51cf1059611b802b01d63a2c20b8d7f2662059434a8e75082e07140e1802903f606fc06c82790f5d059611b80eb1d164cc420b802b1afe39ac0df81c500ae1b5c0b282bd037e071475d8f33112235ea15ec1bf038a224437a8e9f1af63b3211bc1b51cd600ac74580eb0c96020c1cd83910006007411b843f1afe01ec21982bd059a046436b8e3324fa2b844648dba887f00ac73581b5000608dc02b8e8b01d6020c6e8802d01121e9c084843f00f23b4498287b6887f0e6c1c88e0302321b5c7aa899f05a64e8215ec02b1cd606d4001823700ae007474580eb0c96020c1cd83911afe01fc03d8433059a0464a2380890f52093c15e8dc91b7e36ec6d38dcc857b0e5c1c88353038210fc7668e431bf2103424780a1123e2b1415e8afa887f12cc21f8e49096237b2259cf091bfe12c62478ada887f0e441cb835f0662369c1a98e01091e2bea11bc057003a3d146bf807f00f636aa0dac1b51d1600ac0188033037e0714473944702ca3aa20dac05f00563a2c0df81c5096614b40da88e72572043c06c8279053a02243d392871b8a35ec700934f1e6506d629684b300be10e4735802b01d610fc12281b501121e9c9438237108e267c9a78f6c846f017c04481bf038a224411b41b5848a07f405981c3038a01e401484150b2a017c04487a7250e1ea491781b51eda3c8c837866d27ea191c94a844108ee12c4a00443f80be02243d38109087d1ebe6bd8e628b33007495744b380be02243d38109000639ac07580831d161b5c3a384b30872000c0e081190b3222544238b108e8f3a2c37280ea8b3310e47378e33287912ce03c843f9d1e4c1473342378f521e9c9289287087e181433692851d7500ae74580eb046e14b4259802b0dca39e473e85959d1e163e252940a8a5b03ac36b8e8a89670034001804f0dca11f623e845308ca3d1223ecf1f08b23c8a18ac64727bd08de006924f01d7020c74580eb046e4c9c42a8e8708be11aca078f1f062a00340269240862b105c74581bf038a35fc95c80d91d9a043c13c829d0cd2380475488970062475c3f942b983f6013401442379d0e03ac0418e8b102e105c11b802b006600c40178d7f264e0c5211bc237102e03ac745847d057212cc2968e8b082e35fc02786db1e4512ce075881708fa105c2598d7f009e013446144b381d6205c11b847d05723a2c9938ecd0b1e01740448eed1c66165215cce8b016606d40df81c5001a015c040807b01b20a744738ea901123b3415c8e0088fb08dc40b80eb1d1606fc0e2841d096611f4006805700f6166436d80d904f20a740448d7b1d461ebc2ca45999dea1d1c76a447d896608dc745847d0a5b1b6c76a805d0b3219a429689630e8f381c4af88988b33243c745447d896618e420e8237102e105c075808308fa3b2c02e8599009a09622ccc1c3037e071401480d903f609e46bd8ea288fb163c719847d00b202242cac7a70892042445e910f11d111f66fc847d00ba22b22c7c08301ba486c23e810f0cc63b5402e8a3e8967205c20b8d7f01d60134ab28081046e020c0df808d0f52494425988a30a5a41bc3f98279285114b636d8e8a8967020420b8d7f009a020c1cd839109660b4c91a836f04bd12ce06e936708fb16642c785870b2a38542598f6c846f205c07582370a5a0034027804b009a224c45c88a3118618e4ab29367221a3aec71b866508fa3e8c78a941b26ce4e444218f9f0e8e3dfa461cea90c763ccc33195669173013c026804b082e3a2c4618ea91c4e380431d805901121ea42249251117a083c347830b0cca198c79b8f3d11723cca461c04d0096130420b80831d1606fca0d811d01ae09e44d687a90892494445e87f326ce443470d86652722230a4d6c08900b237c2461cebb1d863afc45cc69f0dfe194c9524893811a03ac296804d0096013c0098237102e112445e8893117201745cb48b9889222f43d4922f082e3a2c76688e91c3e1a7c3409391221a3b9433286531dd21bfc31848939d523a7c31c942e8a5b205c20b8d7f046e03ac0df81c501b209e429687f30fe21124044869580ba399a296ce8b038a06fc06c829d082e35fc7518e9f00ba02243d38109113214b48874237902e105c0758e8b037e07140158031046e35fc06c8279053a3a7c34a88b90a5b14b41568ac0862b3aa47138657053a088418a825c902f03ac40b802b006600c474581bf038a036414e88e71d51205e44988170f524d7a40bc0b31d1616640df858f0b0e16540e2922f24a2230c73a80d904f20a743f988172531230e9938e8a91270134025804f0166224c3d4808c912755a4928922f1d1618e421584e7102e38a47569391041e3d6417d8653011a1ca422486ff117a3d74332910c902f06d402f866701124a543d38449250e22f440b8440846f06fc0e28236912309e406c48178b96199c31c93e3085211dca00452d837e) (q (ReplayFast.packedGroup 6 0x1d2474e4ee384620b3a76fc15506453b6e39786c30ee13b561b48e5e9da31a9414a4ecd842e0c72765c15106393b1e2e894809d8701bc03b81aa9d7f067c0f54ebb9bca241275bc56d03653ace4618eada38a0782754c8c328860782752c83b07f93a8e1008e029cb30f5c72c4e9fa9f249245684e87a41e14b2737d1cb0fa616c4296875b01661a949e84e6b829a533a733c59d23c9398e3a8826f0741396647588f7112e379272ac179243939460b994b69c9b084412b4e498ace136c9724e458b621d6a721c1c305de47aa719c5b1076e38cc0e44e0f8aaa06c207fc0ff1c1d38de3b994e29c67483c8ef4e31847e096a716c21b257538a60f680a91bd5389e39183209c3f051c0ab80289c3747e41fe4e1987864b3a70bc4d30e8d38561ca8387073603c2709c395070e0c7a707c0fd0051382e0a180288e0f0bc43834e078b5a16c45d14e0385de00a2700d27907ba53ca6fed1b11bfa0762078d20301e20e826ffc3d507a22fa2642c3d3190937f602580d49bf307648d8804b259137d61088258990b0f446424df185e20e82154c2a9064937b646287ec9bd707ac0f68077020937a602784349bcf056c0ed4de590820fea6eec5cf03c5376e1ea81e29bb30fac1d04dd5900a548a6e8c2110c960c726e7c15f035937360b585cf03c1372e13887969b93086431842a9872a0aa2403c837100d37160a683c303b536fe1e191b0843b0f0410e8dbd84d60a8a6d3c6d10da618c240bc3e5102d15ce02e8da685ab15cc16a4dbb875655626dcc3b328a536d602e808a9b5f117491b4dab875a537a6d1c4572611367e32393c89b37199c9f14d9788c64eb26c9c46324f5363e22893969b17196421747af8b861eba1c8c6450721360e04a95269b03136ca8e4d7f81f254c26bdc4c529b9214e0178852972f1754a444b11878652aa587c3c129511ece01e93c08377018c98b4129837604a226cc4130f6506f620984d8814f06f405342eb83f20baa134c1f704d111fe208847e92530ecc49448c38baa230a44cc3db113114b61db852c95b700fc9fa4ac380d650f2560c5a929a5292601e9390947f0ed4a7349d5878e51224e8c3e7119d271e1de81d6853b195c14e49c5877e53d24d8c5bd2a5d26b602a92d692c70f848e388f912c5267e1f3954292c7175446181e10e5e057c2a649298b5e558248fc5af26e2558248dc5d90ad617f2487c5af07f647e4ab0490da4a64c9c15048e983b2555406a48c982b2076a461c3e10ed922e61db85b10fa6472c0e494a123bd22961e281550e3e0c82451c22d25a522662e69462912f17548e388f903c20cd43b648958ef2171c2f24893878e52f2448c0cd29ed221e11886d3242521ae2e185a50bc921566ed8dd90b35211e1c78383054521161e181d68c23028401a8610902f47fc20147fb8efe48ca3fcc5d90f0617fa3dcc5e50f6f49943b647af8aae47c23cbc3e928811d1e23b85a70af91a560bd83eb06a5192e1ca838504220a8a2cac2cf05a602a4a49452d8b62072a1fbc21104bd0b061e882d704c60fdc1c0832b0581132e39c8d46853b013414e82208967194c97844b1806655fa23ec5cb09a6221c29a41cf8096073c990931c887f01748874397807e191c21542b98386071415c43918616083a11bc2fb0e4d06d69bb8228805b01dc085402b805600b46c1416586ee0952016c1b5005a01bc707402d9d1600b40da8237012637ac0018f9b02ca4c9c92583911e923d142308f1e87230e4479384551e450e46227844d1ec10aae73a8e83089e39e211bc1b51bd6070c0e28093000605946f88e7d046e00a420b8b0f055508de7358df1072207f4aab89c90566399a0dac1b5012a000a0dacdeb257103ae0e0890d1252274448d402d81d600b403a8deb0f71015e0d38256805b00ac6c181b51d1637ac016805700064c9c11b8e791cfa0aac2538e311be10aae0e181c5148e2924014423790d63d142288f2280af00b46f581b51d160e6c1c48391072e0704039806f059a08dc02b8ed11e8a380c88882b30ff210fc40a886b05b6195497c9289264e09e4155850904420934190405780de37c40da802d046e0e44039839b00de0b340388057038210fc2078e8b08a2115c7918ed51ca21954944932703ea44442848dd50fee4764716443f81260af65618adc846f01bc7788ef51bfa115c2538093162100b66f5802d1d160e6c1c8886d02ca000c039806f059a0af411b8e6a857b01bc6f8423780e61e5c73382b301262b720dac02d1d0d059608992b881d700ac6c140c1807e191c942402d9d161b5c37186e5005600b4001932702ca132c0608ef11dea3c047658eed1bfa01ac22688a48183132c1cd8391059e000c0e18389038a03ac7198043080e094c06089c5138e00a20b2c24b1b1e0e241c88d9b1b3e36e46d78d97094a11341248d9308060fd468b40eb9b36367c6d78d971b1611343fe402d9d1600ac6c1839100e60e6c03782cd0dc60e240498253080621140608e6a80573a2c1cd81c30722071404180eb005639ac0b281b5005a07f436b82370dca11f420a9327005201e41698119057a0adc4238b20805b3a2c07586d71d1600ac0b281b5087e12c47358237056a00b2258ced108a6239c766443f91ce368a016ce8b005605940da823707360e441678e6b01d6020c3a3847d264e4d540018057057a) (ReplayFast.packedGroup 6 0x31544948b929c17012c70554f383fa0952a73d17d232a117c7f24de98caa37a2a6fc3a9074e0eac5ac54dd8b9254dc0f042a98782013c02982a8a903520469a54d780ee01e47a254d38b4616846ae4d278b4616846934e03a406380c1d054cf80ea0472726c3751c99420615b82b3210152f6aad8b24a957177c9d954a98c4218543914f2b83f608047954f9b87563e6c7744f2b8c5e18747955109a396538a80cd019051e4422a50c5c907aa525e2f387dd03c5524e054804301a95226699855d1a35521e2d185a10b3e3552a40c5571a6551ee2c08130a8ef17241ea95389c4f0c8437f8dd91c4d518e3748258a8bb170c299544b8d5a0ed4a254e9f91f2471c13583e91d3d514e00c800d02b9512649491f914c1511e316861b0e514b8e04e811c8fc304f43f092da9c8b0edc3e991cb0a5a391405992e2a88748243ad544185c64c2aa1ec17f04720d62a19c65b0e4936062dd8d80a85316ec0ec4101a7be04043184efb84263beaa0ec0cf0296074a8ecc00f23b116660cd81ea820316640118100a8370dd410b809b04a90d061ec8340a83316e43b25415875e5052a04d50d02825024aa354158b5651725a1c1b703722d0aa09c0dd2a8d4c8e0ba9322915322a444c540f87560d8456091e7a3ce23b2987c16b25810dfe0c0806f03610a460db837f05220732984c3bb07ca4c22464c5bb078e033c464416d87b605b23abc5db25fd0bf61f4930e85030eb4140830705fa1d5a95fc0b32431446e17192be857f0afc88d4311874a0c42a05c52903c15026aaa80fea8030eac3ad47058d0a1c129fcc37729d54c2e13183ad0f351d761d8875c9d67188498548a387d208b41f085d511463acc1aa539f877a4e7a9d4c4db2751040e010801b02054fd636191f0a7e30f241d053eb845a0dbc34a53e9a5ca1f7a9f1c21505493c9e34c8f26a57f0ebc95f92daa7bf008400d8100a7a3007c00c8104a5c71a941525221875e4b6c91092e2a6eb34dc9ba8d10a79304cc18653c185ea0d529dcc22d07d23c1a187c2e3061d4eb6375824505a147c611683e924253aee1eb8eba85ef1d3c17b83a08023007c00880d282e3471c47c8e9e82db17348f8400582e200140b653a98ace145a9d0d2db241e2b029cbc3b711fa24149c9d2e51bc94e460fd81fd04ad48ce9198a9aa57f04f495f538d8086034a8f4c3e724090c0e47587d1075e47a418191dea6fb0f9c9bbc3bb080d4dd61b08ce6a6e30a143e653658dfe1d0a9afc67b0c614be638492f8a6bb0e141ab418f87d6063a148c30505fe4ea4148437f875a0dfa9adc3e70ff5100e1f085d507ca08b41b5935b26ba1f943b9890308060e141c383551db60b3a9aec3e9045a0dac9ad87e51206230ca7c872f0d864df29adc36b269f0f842ea8ad103c203740af9331a6621e5a9a6c2cf06de4cc61ca88a2a5cb0edc972532385e6228a1bfc7d10fae1f34402837ea64303743cb437f86fe0bf414852c187b61ce49608898a63b04d409c8794906b09ec1c04757906a23dc3ab531784720b3298ac2f307414c3e8e388f91c320e5474f530984d6483447e87df1d3d4be6101830ea5cb1f4c8e591e90612477a971c13d2a0d4b6e1d785ab027a072296bc5b1027a485a967c3d107f548361db85b10fa6472c9064e9f87c23a7a6e6c3d91b994b3630a8724a41b14b4906875a8fc31f5440f830c868305ac2e783410fc20782963c64d0e494afe9108310a573008400980d2a55f3444954c7391ae14a8e98f8928a5430f943fd529f878a5402149c3a705254a761d38294a52b005c00680d49d97085c765528987b6225c3e852838baa0f840f0527d878a1c7c2dc8766a4f70f8444b4ad187c22b4292dc499289e538a924c709292d49061288322a46f1b0c06e82d09d773aec3b752338eee28c290ec1ff03fa0b3a90dd4f907c21754a4341038206555a14bd2db052d47fe11882d0a3e31ce43b851eb8ea24a720c5c8f903161b0ca7c418b87b206e48e388f915a20cec06e87cd04c20b4a0c2c18b030a00a219dc3db0baa230c19d81e09be31d3c6f84ecd80963b328ecc00d02093dfe7bf89b0a36735d4887c7771a6d435e271859a9d530f0c0ab8ecc94c30e9c1fe4a5d94ba29840144e198baa0f848e388f91d51376618e865b064137261768dd882b7056c70c832305e2372284bc7e50701410612b825f00e64912808c3d707f93e8e1eb877707f93e7e2ed81ee9f37479c1fe4f97a3ce477a7c9c48d15b5063e2ed818f03dd3e4634287429f1b1af43b34f898d7a36f27bfc3192a193de68fc83fa9eeb433c86b84ef215d3dc62e8947a9edb05fca6b4f69a8ee100a7b2c435281a013c1504f618782086c77d440587ce101238ec3c10e3a1afc3b04eb38e5e057c7594f5d8efe1af43754f598b16031c0584f55876e47a27a6c2570dc61022756c3e10baa3ab4a7c4f4988a23f5a783c3e11e0d39be1db8e6e9e8b0bb41a94f3d83d601dc0f64f3791d623e444c4f33a0f240bc15f90969e5f4b340f34f2b8e460c7a793c6970c613c8e33c87429e3f173c1f0889902d63ab278ac133035d3c1e13582cd242603743618f0715a13c3e1f391c09e13097c12b8073258d3c1e8e294f89e0b13cc3ac4f0187da47aa10ec6bb04393bee06782a09bcf16ec6f34ef58b5a12443ad4ef1a5521c4a776c78521393ba61d587589dcb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d12382cf1108b63c321adc35b0e0a50341cc839306a6159c3a2470587320e4c1a9870508a2392c7678f0b06623bbc767839d0e9e0e4c90582cf1ca63cd2382d5db0e0923ee28587228cbb089c112808f049a090c47d95db0cba3bf4382cf0d1da6393c790870526853bf62288e7691f7089c2c6859311f63b9e2a693129cb7119c2368f2491f701d420b8227044a090c023839d0b2e16341c983990b2607ec9bc82cf013a068c09881eb0052041c05894311d2e575473b86650e0b042431c88fa844f1c14222808f0e0a112c0388225049a090c32e8e5b1db219a49bc82269cb7119c73b42279db23be47888f851f023ca419982b50c7222fc1134e578666394e15a8c868e0b023c38282249493292473d4e219c42115c2318f209c433d1c2288f248cbb011c32e84329bdf37bc228845b1e5137be7a584671e41292622d8e848e0b39ec22892531ced151e4368f9c844b0944744408f84a22924112808f1e9d089652482512bca04241218edd1dfa4a1c0358ac326324aac98282ad06523b9c28f930d1f1d023e52482512bca04241268f1304863b7477e8def1cae1d3c3828e0d0566018c0dd8225011e198419485471f291c161288243049a292477e84172bca04247898edd1bde395c3a8839d0b2e0e7c2c683930b0a07eca1a82cf1f1e57a433782b5044e388419987051f29388632b86ec9bdf1d4403393dd06624c1433082252bba3e3a524d5e5250e042412682430ea20e4c1cc8e6d14920d4c71086692222578478b874f0b1a164c7238def00de394c73090431c9e152c035874b260a19fc72d50438d0a0c9a729ce530b1a164c3978333267e15341138e4f056a410c72d55e1a22219a4af08e471bde579c73083332632089c72782b5286a396aaf3c35b1c9e01ac56192ab260a0ab428f930d1cb5578633487511e2f019c9ee92f704524c1478b8f1b055a5782524c2430d2622dc91795e70cc219a452495daabcf579473681090e9e579c710936d06523b9caf586850a8f151c3a555eba50e0424982936d065208a415687450ea2147c22095ec9dcf093473895e50212023c74b4e21848639a2524c243082e1d443a781fb2bbe18c4767865b1dce29240ca8e20abcf579c22595eaabdb57847ab55eb848639ec0358e68abcf090c12695e71cd239c41998e96abd3044408395430fd5579e121824d07320e4c1aa8cf8abcb094445a86931d11578e30a8740abc319fc36a55df8ea21d3c0fd84150cba18c2aeec2ad0da9576e33386691da557664368f52abaf21b47be55d59cd239b48888df29e5b3d3c79684531b51574e31c86371e71475e33a81bb23ae0302adac3bf2b693d4603581b485b303047a882d8aba30a2c94255cf917e4442ae6c063056606d2809c28b20250b7e7a882deab9719648e655c98ef25352ae3c3bd03a54d5e2549356836b19a40da55c58ef2225424f92ceab8720ec41f95c18fa6472c431840b8816477aadec5d907ce07aa8cec0330c7e10aa389c28b1aed15162a294848c1318243894ff19fe256f48c48459233956f622e846f23053fc67f88feb08aa3f8a9d1d5bd2306456c2309188a6af0adc337822926ae4e8a3fac06b056a4c143fa82d8ab7b56f48b8844d233956f621c84552b7956fe0188088a55719d495555bda2ce113c8c15225807e4892addce1b235d56e62eb94a48f6f171c3db4f6987763da2912d225085956de91585e2ab6b1e043b151cd8b6615948e6549585da0da4a4a55b387764eaaad8c5a515710fe61b083f8ab5f19ec22154d995821c3ca6c55ad875e0722991c3df0f71443e3ba910ea48f50d49234daf806236ba62bc3a918ad3b1e1b793229ca30ef42024e07828a394248dc5a31c0d20361ef8ec6873716cc48d439180760e421c4c39b00561a941c482a6850f01ac14342c1901a0b02a02c03f2809165690e8594a5870f6c961491f8766247aad5cba10aae2e7aad4c3db18f93de61d48f7885ef070c17b52678b8e499c2f24fcb9f96118c7f655a7863e144418e55a5876a1d62ad1c3b3039556861c18356ab3f3964a714c578766315aacecb9b0ab62eda265c4cb19f13de67bc81caa79b050c9e6520fa41e538a8e1c8b90a5a0e548e1559ba9c62b3aaccc6890c61565e28b85150e424cbaacac2750d450aa61548430aadf4544ab755938b8e49caab7cfcb2ade3fb2ac8c3b303911ede3db85e6ab1f0e341c1831eab1b05340d9558b8926400aab8c1fb2ae138b61e082a31c5a0a9aac4c5bd0ecd561e1eb88aa98af0edc62b4de78786379a26ec2f109b95606235915c9b9307046e4490f8766243aabfc6bd24f9387e70f91b0aafb37b4357557b883618b431187430aa555e605995778752072a8a8d15122d2114c8c2557183fe0a8aab7c4511fb1454622f846b22a155b62d0859f1a3d3e8e1d58fa2aad71a9401553cd89c64f3258cc5a10b3e2c62ab4c1831e8940a61458289205123a62de9219015223a2a9bd5371625559639c8d34aac747245305561913233c2aadc5a50b42167c5cf42a980aa0aa2aaccc170aae306a52dc5a10b3e296aaabc3c52a9a1d9a3dcc5c70f714f9e30c93e6aa73057ca6e54f383f653ca3d1c5c90f46077aa9bc4c9163554c62ad92fca79b0bbc9e655278e420c7aa8ec5a30b4a16845d344dd8e321372a83c5a30b422c725dac5a30b4a167c5da54f59a4a) (ReplayFast.packedGroup 6 0xfc145957d2ba1265e227845b1f99212627a830b13fd20a6414884908ba113c20a8fb0925b119c7ed48499052212420b841508d242b2424c4171f6520a620b84150f7b42c486084531f6d190e216895a8beb0fb40f645f1855629422f7c39d011e0a8a155c417082a0aaa216c417082a294421682ab8c8617c42f782ab1cf2113473e45f1882e39ec228844d1e823a222f7c7bd0c86106420d85f1105217bc2fa859a9053105c6f68f4120a917c620c841b0be217dc2cd47bd8c86105c86695e9089e39f48734643a83e105c20a8e77217a42b473a84552bc242c2216c415085a105c8568a510f7a3d04859845b109217a444f87d31eaa117c7d890b10c86472c4e991df0e12069c84f819d20b620a483d83090266090c8458e4506460a344cb4849885a105420b90ad14a21ef47a090b308be3ec404e892c8c8710b420a8417215a29443de8f412166116c22f8fb1215e14b480087d30226190a216ca510f7a3d0485b8453089e11448688fb9085a02cc089852d0fa6190e44f85e9125910b652890b708a21ef47a090d1089e43742298fb9034e42948778027003a00540119007007243d40d1819d20a641840908643292a4b94424842c8c87227c2f48a5c885b472ca4a91df0c8610b287ac4930dce43a285bca51082e1ef47a090c308ce2a642f4889f2bca299a7a0c4171e8242fc37490cc9e8342dc229959921b63f0484e86e504a2092c36f90f520ee421c87c863f1e81566685b84530dba1ba437190d51f6a423c8698251049618fc837907d1e8300fc0358f412ba142de20a90bd0dd242ba6f6c461089a43023deca512bd657a420b84150dba1b8c85b84652b3211348628fb3211a431c31f82510f7a00fc1458ded2ba142deaf58417082a42b484590b7216a1164252866d0d363ec4125907b26b301ac15a9359260957ae20b84152bd642b422b90b2abd7113423190c2abd3105c20a90bd089a43326f6cded26794d5e03193569e9311ac7a4520fa41e24a2ab4c3692ad150c60fb81f90f3539f6a188e7d1cfe578486d55e58fa6472c296849313a5507eaf2941f082a17c42fb8e771cea47d2af3c1331ea9579620a90aeabc317d42f791f4abbf1f5443d84f8abbb574c2f255db87ae0feaaeac4912169574e2e28a7694e717142e18a72ab6b299c2628a76ab33123c2468e86a92b1f4c8e58f5509ea477a719c709026638caa19cdc323e950c62fc8e9b0bf217b42f98e9d23e93a1e74389d2a83f105485e47138c821c4a9c7c6e505494d8e02d95be9aef017c0188d76a6bf0ef4a3453118bb217f282ec71f2929021e24780869cc318fc7305055a62243748678457218113ce60d8559182d13c6278905d0a52432a278c5270a4a4192277c4f1209a13bc82a44f189e613c485c533f8a2a52e428b531d8c825742988d31121a2116c85f531188da1154861530d8b6617ea959c8630bc94a4e01f842aa41716d4ada4e47a6d6391a8fdc3b723f6274a767c6691d9d3e5615a843e8ca34c0c3284f9180ca129c8d64e61807239827c7c4ab0ffd022602f808886931d3c34383490e853e1622c8e7e9cb7396c6ce84511b313dee9498da108be3d1a570c4a715c13cfe04093789e47018c37a4225a63a184a047c2252606023c73d4f218ea21d3c20b95989afb1a0c3a884a70daa0b2c6be408f811e36143a58225048a3a22777c38b072617e420087488e97117ca0f43518e9e1a1c1a8874a9caf1d3c343874086671d3c1994225844a39a233bc74f1f21089604782251b090cce342853d0e81089672b8109116a0ccc11292530cee19a4ae9868c9caf01741998e5708d6117c9298eef1e424c143288f349dfb3dbc7a394351c1119de3a7874d0ced3bae03d81049d9f1a3c9b18db4811300bc0444e57a83e0cca33bc317286519763408f4e8ca31d441ce83930d0250d416686d4866708941278e88844b0894047825c844b1a5c1124227a39e346a112c1fb0ca23c5c33b8efd044a023c3a8874f07260e64aef863106663c8476980331cae089c76783550cba3d7a767c74f1ef5395e3a78e570e82060c3a14e579da601747af895f25650cce199845314a10cce3a78ecf0cea0ccc79f87410e86147c2a08329044e4c6498892f286670ccc76746779dd63bf4112808f03f636a432886772bbe3c8a33bcd8d1b220e741c983990cf219dc1aa8db7059e395c6d84f239e2e36746c687510e9e18c47918db71ec6089c7bdc5410e813d8e33a806b0e9e1d049c787429e473634199c39307321cbc199835514413c5e3a8874f082e4d7a789c67f1b613bf677e8f0b2bbe3bac34b8f129dfb023c12e808f1b2a3bf4786845303f6194434b87510e9e29443184efd8ea21d3c0fd84171dd63c4c328935e9dd7023c345825c9cc3124c21445078a0e1c8a72dc45f08d63c82525c6350d190d6e7bd845f1b490896047825d0d2e07ec1cc839306a6023c12e8651044a1d443a795df0c62105c1cc839306a60d6c5258e5b1b6e3d7c2298f3e9cb72884199833f1c8d292e6c68ed308a63b3a32ec33314410d6e2c68593082e154c1cc839306a6283c52587391e363bac1988e60844f089c6d28f4b08a63ca2113c2271b3211747904227889e11a46ce42258e9e3c8a047c243049a023c11282270cba51441ad4e4f9cb63ca42318f6286b70d6c1cc839306a616342c98e4b8a96)) (q (ReplayFast.packedGroup 6 0x405451d4849909227a425d8a990f061efc26685f30bda32948fa8e7d87260e2c20349e989762a6442487830c52188c4f494a70da927a64f488490c52186c00a802301b21b0449984bb15321e0c08f840904a61bca517c4c3229d27a625d8a9910921e0c3148623077e47e2424ca3b1266400c25d8a990f7e39f480a84bb15321efc73e84cd002a008ca5a80d9145e21247bf89e9211e094c1fa90a2a34b023c150507d8ee617c2801ca671b8329dc2618a50945f1efc80185f30bda3704a1944bb897624ca515c3bd2a0125d6533895b137e36e453b44bbab6a12ec36186290c461b541568a2b01ba03ec1658a2f0b8e1de41eb876f12061f945058ad10b4225d2517c417217e423c83e806b0cea4a5a515c4bb25c528a61b6937e94171de4ac3497b871a470247dc8fb063925ae8b3918308a63faa25dc6e10db625ec8d284c10d8612ec1f088aa8977171c94886e10db625ec8d284c10d86561c45585e7145225ac1be83db113a227c50588f910ca1dac5158477097612dc3da80dd0a56063c51745538afe154a948d34107724a429a0d3410dc21b6c4bd91a509821b0c2e388ab0bce0f8444f87d314ce26149cf895b0c8624a450789bea683469426086c3268125ee4bd94e512954d065338a3b0b42561a948c6e10c52188c8fcd4690da9146e20a841b029e146a8d4c3db115546968d291a78ef228ea8d2c6290c461b54950914aa2db4d7c36a5163877647a22fac0fb0be94586a2194f8a2971dd45525149891e12348045147805647d2285c9b10a1654328a1d0af2b16434a796ce5b1e5944dea9d8928a2670ecc14681caa25f023c1ce838b054544b61d5927093d357ac20b8415215e42fc22890d0928356dc96d442d928210b44f449538b4a167c4a9512588be3f227bfc417082a42fc85784531f69228643088a09dd310ec25b4a7d8ef63ba2536c49f07f5283e1e487610d7a5064a2349f1898a179a4a7c94f085a29f24e5ca77130a49e44f147dd8fba49e24bdc5a30b4229b24b7c5c50b9225ea3eec7dd0bc5252e2d285a11295206e3bf89b10e12539435e861b0c5a54349af81330ff610249cf83cf07c60d7c7bf934105be26944e58a0f13e225bc1d6826305c606e440d5123882e176c0be954b2af51d861e486bd0ec144861e494909c03098c0748e00a23f107c857505189de414288ec5b922331dfc35e94fc9f571dfc4474fa987961c927c3c3cb03b5146e2dd851a9d930ee47644f4388a63ee2325c64b161d3c768fc81c89d930bb41b283209d370bb41b283e306a538f62629274928f08441914849928e291405f89a490270f7c9334325864a3a6c8fa432587320e2c0478813064a3c740478ec9082a3d0c20d8e3d0a36212278ec08f1d92069478e8307140d0c9619281a5063d204e20a8f430836144c4098f868833106420d8fa91f56166a88bc15f0e5e153a885c89f23962b02883c5c72b9143d693285e0a16f134c49490538fb61d1a80ac77715493da62da874d0832106c7b44ca5803a005465246438c862a9249cc64312713da60e09358905313c482f48178bae152a3dfca5105bf205c7b482df21ea234a16fc2df0f7e116c22784152165205e414809d099e205a458d133220e0a3c80a47bf902e22c487a87bf14761ba420448b1916244727b4c7bf14753d061c782a091a30f9494848b185be119c85b481785be105c4588817089e119c230917e91630b7c7b48417223222c441482530f7e44ba458c41505be115437191610dba458c414912d0f7e094412588b1223e0a2c3fa47bfa0a61dcc16f911708aa442c8908f41102d03b646887bf01d9448616f911708b6442c82984150dd242ca88ec417223310548565117882a442c20b90aca217414c3b982df089e119c23084171e82430a87ac2531051427e1fa908ca117427c1fa908aa16f105c861505385be20a420b905304a642dc2278467218542de20b84152166116c8565053a0a60b7c20b90cd082a113c85e50918bb2416e2db85fca0a70b7c20b905321421054227909ea0a70fd420a9053089e422a829c41721193da620b844f08c242fa40bc417082a205c8a9846d229d205e22d845522bd0b7e4148417082a43d416f905b0496094c85b88171ed2448482993a307ea4242829d15d20b61b74371905322d64296252869b22d9424651d8829082a43d416f905b04a610227b4d0f505be11348674817a28611348a342dfa1ea20a420a90a5226e0944125825321220b7c8a1911d2292442c9b9806b0fd2042498286df22950b7e848941f105244dc12890f505be01ac33a881722320fd436f9117056a4a5a40bd0f505be01ac848941f226e429420a881722e2469c9b987e902124c1436f91a8902f4244a0f8829226e094c12890a507ea205c1458a3b1ed226fa40bd09107ea0b7ca0f8829226e094c12590a514761b7c40b91a522030ad44f142dfa122507c414913704960944852841522424404891912505164dcc1fa82dea83f1ba489b5373851603029acc5d90b3546661f69542a2db19b49ac51518afe46c2852d0a50dca437289bd0dd214b43d420a90a4a25f102451d50f5882e430285bd137089a44ba458c417082a22c483750a588a242c2830c2892055416e82d915d08a2465282dc457089a45a2829d199089a45b273cd37309f137b68a8845d08e611a48a949ff8c7e) (q (ReplayFast.packedGroup 6 0x378237fce9d002a1ba473d808f0ea20e743a7838b0726094c36e86e30d2e1a6416782a30c621bfc7c28a471342272436686571e051bfe6d08d8d1b2236c48528dac8caf023c75e828b1f31190e01f922f24a24a4c387820e8a37196479044bb811e1d3c1c5874d0732193447d92c6891f00541f4826b05da47b472181c507123b3401494d7262d106e1ca83870639105e14487c4882b005406488de86cb005432b92f08573005415c8002864b1de469240238dfe4f0200ec01d0046409c246901e80471244249915c803b465c815848f22d50056552801d0046146c20a872f064a12ec1b283d7002a2a643bc841708362a242cf94dd02be154c8f2401d8046146c20a872f064a0d941eb801515321de400e896f12a61794a6e889d114e057c8e388411396256c30d89e9112e288220ac6430975008e25d836507ae005454c8779003a25bc20a95c90f72240c43180231b02252a28dc4bb0a36190e2b387be8a371cbc28d801515320d945108a89140e167c311c3a506c2571228dc4bb082e060c2a785670a36188a316c80d238a49e2311c36507ae005454c8779151229dc4f1859f1cf9146e25d84170306153c2b3832506ca0f5c00a8a990ef200744b78a89140e167c1d285e5113a229c420851a8c370da49eb44bb803a26141b2801515321de400e896f0976572448188631522186cada85e88c37005454c855b14a112ee548801515320d943bc8a510ab612ec7999476897712ec00a8a9914a2156c1b283d70ef229dc26380e90bd2278c44e88a71d3e21044df83a70a370fec255c35f05f90c9600e8984855714c48604023802a296c54c40158f7e15ac1b28015082a008c5448a510556186c4ad9015296a03644df8a67083e02fc800401d803a0c9454c856b0f7d0c96255874d038200742dc91f50bb60d9428d85a5154a0c94311862d0ef20f5c44a849f0f7222741af874114ee12ec47c880d07d6545c4f144ab8956190a28dc95b0957146c00e442d85d61f3200ec01d085a2a648d384aa8be30fac0bd836927dd12ae255842d1532254c89185f102f6256c54c895306ca24e4aee889f0fa6127c8d7835f026625d62b681ac8be30d941eb893912e910b67b4842d0be112ae8198a99003a469c82090331532448c20b84ab12724302255d123152240cc54c90411512448c5398365064a167c2ab84d30bca438474093a7113a12ac47c88992b922854298817b20bd410681991230ad940ce3df861b0be1400e07d95469f5321ec42f461b8ee6544c2db856b085a511ca97451b908a186c31681d71f52146a7c7c5cd09a6167c2f0889d11f222043b6876b0a660df47c7494b9296225240dd0d5103642fa7bfc3d70b8e168c8964f338b42299a24fc5a5112a127c4f44f2da38e23e42f591172b9139f6366926697a70fb4a2a4a3ba8ee4b7c15b9266941f176c2fa49e98752576a4a7c4cd023d18a62c2858d0bfd10b600e89e886cb007451d42df81ba39f215fc3e306c9040682382bf227d009e1f29212803b0b7c1dd91e9004e188c314842d0c5a186c080801d17a64914192894f1cfa278a4a7c01d0c4610b45e99245064a40b481c9101205d10b6a3f82de804f0b7c1dd950105be0eec8f4945905be0074011802702160334ae3811b022a1b9c0d093be804f0b7c0138a0f07764eac796801d0046042c4a7832520721b342164f2d803a188c92280dd064a10b473ed0811e65283e16f877f141d009e16f8773004e283ea3e8a0e9b8303341504bd3ab660b7a552c5550f7d26963ba94e286cb0d949f74027804e452c54c49399512155c5484933a1fa41cc3739099051643c216fc939134a24cc16f86230c36005401180d529ee08841bb94ff08121ba48204a5586ee541249cc93327f2009c54c914b127129163749458934b0ddc204877307ca0ddc499877f285a24e24bac4bb0f7124ce16f861b002a0274a2c83770dd2097c49993cb044124ce1bb809d0c46186c00e801504be097411094212489206e25a90328c87452c32147f9a6ba4eaa16fc027153256d416f90d3004e2a64314861b0d82206c4ba82df8d4a009c54c83250dde1dcc3bf87f905be15545528a67137e574c93a4849851e0a2489c47f9948a26943568a548f331e643ad45ed811e41bc1458ef6804f41f43df801d0046009c2f989330bda529c9be810b1b8117b601385b50c360c943df85f30c522122075c45708e23f1a013c5ed0bae03ac7b4802707c653ea013c6230c5a1d0425d92a1004e00740c98623248a008c0858325082e419486590f7207a2f4c84245ed8bfe03ac4e286a50e9a1efc2f6914681d71efc2b487bf0ff2188c3168741194a13342f68027003a39f48fa81c1032603aa3fcc7f914ed32961b688d28ff31fe46528325082e42fc81884a9218d1fe619287f90c52186c00e80230216529c4244ca5864a329425384a5207137061928409023a094c3784ca5a0660c9425a90d490931b0437744bb94421ce454843258c52188c25d8a9910920c943c1916c88334824a71432589762a6442487bf0ad6544ca238a511e5a26c45528a51194a12ec54c87bf0ad62124a8994470b6e3cb46e085ed064a1062796c84909762a642db81bf0f7e105c20a86dd2bc20e2c79681a32361370625d8a990f7e15ac4249513288e10545338a89140e370420f870f22c932963bb8a3a93d3) (ReplayFast.packedGroup 6 0x8de7448e9d007a08dc00a86e30dd21d3c3a88f27011e0e741c582a313da27d44c989f9098617b211bc74f0e9a0bec96381f303460e4c1c58401045716342c287490dd217ea0f9c08f03e63a9c76083091c3907ce9478307061638920cfcc0516722f6c9d08c008127023c76283051c7500f601e86ff1d1100f637f808f033e00f4041825880e70174adf403d807a1bfc0cf83330b1a164ca28819b034e3b9a01ec0931d2e3a7401e80731cda067c0f9822b08b61b8437f82cb0e8a08dc2a0819b06b508de2c685930a9617e4373874907e2069c11b42cb9d3a00f40398a490bf20dac3a442379b1a36c432f87f484571b8411b8ed3073a0e4c16540939d3a00f4039822b01250b2e1678f57056a30b211bc08f1d5e0a2c3738f5283df023c758828b03dd08ae0d38a4883e70e2c37385ee83df575c6f740739cda067c0f78e7b1cd21d3c3a6806b03e61ce41158cf90c6601cc1b3872483e74e1495541ef811e07bc6c68d891b6e367431d8f63266e3c4a0f7c08f1d2e39a40f7863b0c7218d4755886d1d7107be73d8f63266e19fc748419f848e067c6c240939b3a103c332808f1b1218ec0f98e5b08b6369404986e10dce36cc6d88dad0dee292c34d91bc833f3a7401e8e6d2606091c1a4808f033e396c239845f091a3d2c7578f5f012607cc31d86650dc21b9c7ad8f571ea61bdc1458a4b0d3626f48de41b58a92351a0cfc349036a3a5c73d81ef0a62067c71f41b5869206d20f7c08f1cca3a5c73d8e850c764ca498392d0836b023c7328e971cf61994a1b930725e5024e3a7874d0cb2141a039c08f0c7618dc760403d807a39b2032d109107500f601e82cb0092239c1658073048e0192039c58d07261662032c6570dfe00f4212848d073a0e4c03282ad059e0b3436180dd286a01cc1458f8b1ea63b8431d8f5080e7486c5e140658dfe00f4165842500e6195c024848d036a024c32e849300ca0acc46e8c2705163d4a032cedd1da6019425393868127124c04941b5846e190c62c8e8d1cfe12446e140939c1a37ec7088e050c760a2c03581b5178618b462d40738cae0b2c1ce858d072601cc038806f03de0b3404982bd1be519767b38ed70c76573232bc6ff007a0b2c212848d073a0e4c32b807300ea01bc32e82cd01261a4c1598acb0bda0a2c5708f528d271a4c70646578dfe0b2c1238657011e015a349ce0908ae381232ecedd1da6115c76b4657a0aa124e9bc86ec846f16341c9810d046d0b2e01e86ff1d3a023c32e865709261a4c8378eb51d72362475784710c6a366c37688b504b24a1c7c882cb1bed1a4e04787691ef618ec12c8693116e22d492892870fe600040188da11b3a368c8d68d7d1b611e2633394368ed33d9c7c58da91e9e190422c8d768caf023c32b93270db21e248378d891d5e371c3b48ebc8f130a246ef8d79278e374a32bc08f0bda197c32b8eb91f164f1c7a946578cbe190c027808f05163ad4757863500be368c9c38657094e37dc12c82cb8ea21a0c16586d48cbf023c6c4828b1b59197637f865c8bdb17b47b5465da6060cca321c08f0c861efc75c464385160a246f14493891a1d443a686550d811236047839d07160a8499385ee807b1bfc744803d1d3a023c3a8874d091a41bc79286470db23dbc249864326ce22dc3608653112e3dca321cf251c9e11ac0d38da08927023c8378f25007e09e43f987ed24a2205445b936708d636841238ed7056a0b6a246c03d1d3a39dc36c8e91084a198c23186390ea21d34a1b88b7116a494406082790d82194c749803f24a2083c917929303e610343a686430e1a350c3628788884b023c7324333811e096211bc599259500f673b86ff011e08dc31f803d0cbe0ccc212848d20de17b401f9574891b109424684631a79109600a808f073a0e2c15187510e9e3ad47b3828b091a31644d3844d0dda19743184333802a023c1ce838b05461d443a786610c620ccc75a8f67051612344d3433383fa199433483331dae1234520403d8dfe08dc047839d07160a8c212803d0cca19a41998493091a31641458ec506923a82249cf7706923b5a199c4631c42393c1998f76884b023c1ce838b05461bfc75a87c51ecd00f631f808f073a0e2c151803d08a2118c235906f0bda368401f87f30fd21fb408488c5084a124c6eb92ef1c1206ec1238ed6884b17b499e82471dfa06ec76b403d8c7e023c46f906f091a023c3a6868f243e22dc01e922f1c3a109418c88fb89ce1c9a46fc63f007e0a2c92b4237811e1d347b58eb91f1600fc323846311be23ec88688b7245e4944949820f09ce08da47dc6650cd243cc1a48ee091bf00547c5808f0ea21d3c32f8f9d11be1984334863103fa3b8246fc08f1d72191c3a6910d116e225e3218d4c8dff092437f47bf851a371a37fce9d0dfe1b7437488df011e0e741c5839304a61b8c16782a311f61efc6d88f811ede195c23789a1112d1efe047895312723ac476c8da50f7e3df24a9c08f20de3b5c4a98f6a9273023c49c8d8d1b1236b44a9c2b50516262c44b4939811e11bc49c8ee11d72252e15a866f00ba4f94adf4939912e023c4d089c905160ad475048fb84a63be477b8d9108de293444b48df873a0e4c19982cf1cda0e641c9933906ba39a447d88df1d2d23ee99c8e3e91bf3a4419f8e52912f1a6478b47c58516123463247bf8516)))) (q (q (ReplayFast.packedGroup 6 0x1b8c31781fb2012429c83889a7258e264c18390f08f7b07fc10083bb2ae255ac1d0433386661ef2503c5d90036008499981eb07da041206ac3c701a927e60af92c091cb07f410088e493eb0274a7943418e720d024f6c6250036492a4f2c2e3244127460dc85d313a1278e0af928293a311dc9ff493f8f3624fa4e6c98707da27924e5c28b1ffd27260df874d0796480a4dfc1fd03fe4e4436b82ce934f2684838828921292686147828d20d1262e1c18352930b28dc3bd8aa092df0d8488d495b8136084c12a49538e3e4f3a49ccac7098a2b1247dc9971f8d239e169921d01fd165636c8594919f005c00680d2915f27340f04769802e00343b4489785da0da419048938b521ed22bdc4970af613e242ac3d305ae51223fac3ed119d1fb61f680fb03cd1f1635686b48f7f472493c479985ae23b23b4c5d90c1203dc0f4464d8c9a48c237fc3bd0b6e50fc37f91b08e93170c32e472b89c6061c2a644a1894212943da88fd0ed51c162d288948dff56f433b89d08d6b0eaca6083fc8d0f1de4343436584d648ec166920106ca0a82076c0ed0d9d1a861d48f1d13d11a7e4508494800322dc45a925102124a14000936c8d271f4c8e58f5523de1d62343c3d70f710a6614c829b074119de054804b002919960f686618706076232fc5b50bb20f2c8d8943f2aaa233c0f580a9002912ce259869f0e2a1b02175c07b24990496092832d05d61f2c0b7465d8b3e1792308cf550c2214b232bc4d30b8614d2095c10f259102ae35080ab0905005600a812a8ca3005470f4643802a555a31ac0151d4518ce00a8e028c6300547054185802a0612304c0151ca9181e00a940882b700540ad40ff802a03fa078c01501e117be00a8e148b2b00542ca44b3802a12ca2f6c0151125165e00a86b48b1b00546d3418d802a06322afc0152479151e00a954e8a830054aa6451b802a48fa285c0152999124600a92b4891b0054952443d802a49da215c0150c6100a600a8028884b11947c94399a496187c2414351a49e003497a43498c6e18249b7433d8cca478a199c3331f66113c7d8433388d21174856422b8efa142ca5941f38852546c21540938b46171c3cc403d8a82024c115868b007a023c12f40939d3a00f4049822b011e0e2c2c683930b0a1d341cc8eef03e610043a481a3063a46c42b58569033a395c0f58e3f06ae4bf40cf41f3a60639ec22b8e7e83df16a4a6c41b5809210c2049c541260615041a480930b26165c047858d0b0a4a640f981ef06661cbc0da43338a82024c2c9808f0b1a1d3c4578ec483e7023c28f85250a4e3b141a88e408127005401e822b0a820cf40f781fd011e1d443a7838b0b1a0e642c9863b03e619642888631063a198434386910a9222dc9288093199a083c11a803b196e1ce471d4093802a08ac31d803d0a8207bc3a7875103fa0cf40f986590c62198434888bb111622d494388b724a21d3404783990716144418e872b09ce164c2c686870a921c241a4809306664bb429280011a9210f42af87f30462168cad28c9906b723ac47c880c86673c341828e2a8127024c78d41f3807a08ac31d834903de0d6c19981f30cce4b6445a88bd250e11249b58e71060e36bc72e81951b650d6e0478399071600f418f81ef199d0d2619e81ef045600f404785970b1a16142c98eb11e2218ec2468f4b25b222dc92892811c5e14447c1834927e6082c01b8855264e0d6a19ec1ef0a8208ac01e833d1e524c0c0478eb10c761d3c3a68f4b1b3e4b6417d8349116e48bc92892930182139c395865306b73df41458ef8867b07bc2a0822b007a12342128e77067a3c34333863b09624b643038d95116a38940ca92871c8d0cf631d874f0b1a164c19e835b0a3612c47ad8491007e18ec3a7874d245e494494980c1041e139c17d872b0ca6151c7a9451b8c761d346ce8db31b3e4b6417d88b7245e23ec949435b86b639ea248c8b725a222bc7af435ba7860cf431d874f0b0a1d342c986671b3e4b6417d88b7116a48bc943929326d6139c28d8e3909221cac329835a8a37065471f448da60615021adce351c4638ec33288de83df150411586331d3a00f411585410a361c240478637091a3ac41a493031e96199cab98f4b0d160d6c0478eb1041607bc77c448d8a361c24047863708e6116c23693031d5e12346ce8f4710da3d4c3708f570cc6292c45b92510416151e1458ef28a3707f428d8f110e0a3c642338f210cb23c2a28dc51b0bda07f42f7845b08ce190c31a85470ca23c84aec8dee8ca319643298f308a8f151c79c464388ce116c0fe86431e42195c32c86511f41195e3288f348c8700543a8874f1bde3d6c7ab8659254918d62f7845b011e198c9818def1eb63abc2888e2b1496495494045ef9f0617bc319d3031bdd17be00a808f1d6218ec0fe87510e9e196428886311c5e1984ab992808a3707f4239845f08d63e0c7a5851b1e5117b60fe8da51b66116c2338d9d0a3636622ccd20911851506115868b007a023c12b4507908212ee1b092ce894f51442a544938b1a164c33b8e4a89231c9c1a28514891b0d2422d833286933c441838f8286673d6c1838f0c846f30d45b880bf19a508ae744822b046d0b2e00a94f31e4d08de01e8699002a023c3a8874f29e618c433e825484573a2401e8e9d011e0e2c1c98399080208dc18f84bb0455) (ReplayFast.packedGroup 6 0x80c111807700af117c22d8fbf00ae439203bd00b0c7619d40358e95199a3efc0188d430212214421f903d055a043c054810500ee4194143808a9a8718ec45a868e999b18ec9ca88dd82124cd4888903c8c8319d446e903d0c8243b431d8d9b10de22d499a900a8c83237481e8ccd2016010c99a810d0fd2501485d932721e6094c320931d051642a401d820b20ae0c1c28890fa999b021c97d90ba837719d40898111201640f414480370376475c3fb90bb24a24bec3f990ec996f33340ce90e504a6065465b90a8999b094c832822321520d641988af8996f4f0c82b4c99806240f405481fd00f2146c6f490bb08ca163c92790ca8cc7198c2389566984f065482b4bdb8b5604f427d4bc38b5a11dc2be4acb801a4932548c6ad24b529e61e5958894db0db43a2466183d2079c2bf866094cf048419a816e94bb070c2858388949709ac3cb436587d209ac16682390e9a0f241b2850b03864c521b2c3c90e9a0fa4135838924be0d92504c3a924e1280e1b086a0939b155428b48499092405a32bc5570cad0a66047829892a7159c4a949cb83823c024cbc45d132d27262318f48884f017421349bf8cc6292a395c5db0e55197e4e4865e930f0f1482e493588ae3e42489c5d503bd0b7e1c782de851f01ec9234281851e0a02148c3b305210b0641f82c08fb3147ca9846518b9a4b0a154d259055117be1e18650873b00dca1d430586ea3b2a16fc39d0bdd0a7e53685e4844b0f245ed41039376040c11283bb2ae21af414f42b58fb241241599126853f0eecab881ff03f60a8414f80cd13be07f415a83e727be0c1436c82df184d0c1684382b3207d0a7e55081ff03f60eec15080b32ae21a947438956844b040c4dd81fb044a55c415283c9078e28dc059895703e2277c1e9892f137e25c2112c103137628dc112838303fe07ec15080b30d4a1af449781ff03f6316c4ab8e871541089611289df03f607f415a829f013a54b43728258844b1a9410081ff00560abc48982b5126a0f1c11242af8e9a4fc2112c3d312ae0ea40db86a503fa07ec4e991fb11d623d41af87a1044a3d5450182ff060a1f3415782b1220a1b64881490786be379215ac6a50056480c0fe8e691d3a0ad436c89068207040c51b89bb03fa009c565912f0db23a72081c9bb03f6040c4e189cb15c20f5c4df83a903f607fc62d83fb107639145338987013a29324e5c1fb03fe316c4ab49bf86be27d24b8c013003600940108f791802169452e4103820607ec570861d03fa07fc31792b9054a0a841c183c1059e280c36c86d7272209640d0872525c1040e0fd83c702060eac1d28ae114120fce1ba89ca820707ec1e3957115c20fcc0ee810307d225c41af89cb152125c60fe8a8887e71a941f983d712e20fec2b785d11076472ca008a7892e30ab40fe81ff07ae0fec41c883b11f2472c3b786c3059e0fb44e689710b5a50021f9c6a5055a0d7c1f98cb7178623f48e58c99139a26fa65bc5d112ee0fb44df4bc383fa07fc3b786c317860b3a64cd4010b5a298a62dc3c71b812a26544958298b32b4415b94f8986b0b8c9874ac785be2b1a613d039056a40b2602c067260a43dc97b90ea980316bc7bc47bd8f7a000a188c36105c60c425edc6bd2ae12f0e1f68980967317149394ae187923e22565c3e50f792b1e8169039056a40ba562c3a92b752a962d28f7895370f5c3bc9592952328741b08a02950b1b6c1684a77875216bc0e44a6783e22a6a1aec74106b929262ad886a93db1c2452441f183e22a644ab83750c3a18bc39289ed14fa299c55049ed8ad2175c8e6819713da5292533ca852742280a483c1ff04023a3c74883a0863f02cca0a4225878208040fd831f1c660c720f8c9570c4a18bc3a08a9107ae29f454685cd154a173455085b1120e29f41eb83a903e252344c09583115e47ec53386a11ef220e40af81690c7a471c47c8a7703c6230ca7c8a0301421cd4398869b04492a9655081fd04020d7c1ac835502be0e0c1f589cb1302280c9f481e0939708040fd89ca9523255c53e8aa513d220e447c8a90954b0d7c54cc9f5125d2a465468899143929f63bb8aa091cf176400981ff004a008498892bd14fa1b844738dea951320e48e388f914b529f626692bc94ef07f410081fb06d23d141c189cb863a055479549a1934e40244d089cb1ff929ce2d18a7c94cf3e5c1fd4a5b95a248dca7c49d9936a0b5c4ec4a5182be14d2526c5c90b4a0fec7bc8839107e02cc8e3886303c6179c06e811989820462524c1332399270e0fe81ff07da270a523c5c70edd28862de8f86800728841b881fb00060e0c5108201063a0c7c30e862f29d605543914a4191f21f34158876e9443000c51083e7130128860018a2107ca277a510ca4100060f8c50e8003079e280c0dc8a209483000c1e785d50fbe078c1f2862b0c4a07f436a82de83cb1b3407481e494430b8c98589ba8fb31b0c08082b7056a41120b2c7d928bd000e001838b080e1dcc01e4003802607fc00d8201004205941df89c9074203640014a158bca48acad141659376059455086ad14c5264e55089931405270e07d82cc82cb00ac0b2920293271c3c542416582ca0ef41dc837703fa004c0ff862f03f600849c8840913264b1c37180d1021a4254853907120fe43c41669037060e0acc4e1416583fa07ec0b249938812)) (q (ReplayFast.packedGroup 6 0xdc842805d006242ec0198c23002a432c02f93f720c9017e00a90cb006e421401890bb00664fb4025d09b0ae640f200ac037210a017401890bb0066213c01b908526320cac561851d009641d495592ad002a43cc36b90f7131e426a00ac05d006242ec01981f50c7e467421480150f5236d200ac4770b9641940fd80312176103474a84d30842169c417879d0a6e1ecc82b805f00a21e3404f80e3002a40f202fc4d702521d1a025c209006f00c485d824b048a3efc83a8033006e114c23290cb21b24fb481e85510f524944035403780ee415c01890bb048a41d4323824b1f7e00cc84d81fd0096432c02f839d201600dc3d49251263a022487990d90dae163c87b4037806242ec019941126c600da044c0312176091483a909b04963efc0198286809700c485d824b1f7e00cc12490a92136091483a80890f521eac9179251102a4c7487986e30dae43fc87b83f500d6426c1229075006242ec3c8900b00ee415c1258fbf21b2012c15b82dc811300c485d824b1f7e00cca0881ba80ef00c485d824b1f7e00cc12490a9048a41d418a87f10892154481e807727da432a03bc4530111012e01890bb0066191c9428279084a43cc36b90f7009640f40548c9901b101ae01890bb0dca426c9b990f280b70944106405784864212018c057006243b402992f4806f419433b903c8063015c029851121f618dc02d8077006e3efc929907500624fcc92888b700d6531487989bf21ee0acc96c820a8567117c105cf3f219501ae929907500b6015c28890fb006e3efc01893f324a222dc3f788d5060e139c284834908e6439201bc077006e090c83a40378722439403b805b00ae144487d86370566015c28890fb060e4fcc105803720164c9c035909a8567494445b889b05650e46a038056841b021c83a407780b60d7c345925304ad016e02b851121f618dc854805b20ea07eca0684e70a12093412090e521363efc842847300ba50bc45688b5117622f487b8109111611248888427207a402ca1a867709e2158202dd0a9010e42141238fbf0062426c1068057032e419402d94390e2601da106c209048e3efc22f82b28413021c842405780ae426a095c93520790416981908480af0834104903d020a43b482b803b00ae18ec84284171f7e14348798655087e22dc92894230fe60e44805827921f6013c6f4812b0966436433190f6887f3efc8768605087e432a302c057118e4212286cfbf00ae4214876803b263a494445b843f118e432a21fc45f0f11105e02b908521da10fc92888b7118e105c865443fa8461fcc9da900a8413494c83a8057210a415c01d820921e64c7492888b7020a43b415984178c76199c3464209a4a641d402b9085020a43b482b803b04120adc87b8683055a1954993900b28461fc42248433001a01249228fbf04be214c1a390648413015c842841720160824159d30321950826333863b264e43ccab9931c820b415c104903d2136041486592691f7e00bc9fd908500ae41d4927807f20ca15cc1144105a136415ca01900b05664214929810520e90ace02b820c8453093c85442098412083692990748413415c04390852136500c9f6900b21960416144803b04963efc02f8249041242a2043c057213501ae14590f280af01ac7df8057219649a487686690c76021cae7903c810f01ac7df80572196021c85d8049064e1854219408780d63efc082903d010e43640888228810f041481e80572196021ca1a90f6810f041481e806b1f7e19bc1068087201604349db8cb721d9083602b90cb00d63efc03a8463041908a6082903d007e01ac7df805721964fb49bd90ed21ee08a43f987e924a2042445b8c0526ce419423393db21c908a613c82892926402a082c06b1f7e015c8658075020a43646c9820da49e43b2082c06b1f7e041480580630566037420e80572196088c9bd811321ee0b449828add0fee4944060827915be035c20f8ae31b024c4a082c06300d63efc02b90cb0f221fa4084930500e74dec87b406b820a43b403590bb0062015c865807303774fb481e410580d642ec323803108d63b3a045c6db21b101ae02e8057219601ac876808b260a444487b94352079022e01887f724a2508c98e8077a0164c9c879406b806201740358077207a0acca0887a90f4e4944084931d045243cc302932727c2402a03bc057219650d44a590f680d701dc872846f00d6436203bc0572196193c33d8031105a143482b906510a61ea49b0925110a243da039c2b300e64c74879807721da1b5c37290f721b211944a540778cd211ac21f81091a8501ce02e87e90fe2042422493052222504487b90ed08ca1b7c86c406b80ae432c9f6903d2806402c1448f2300ed015e035805700e6022c7df845908a6436485d940320160a2436f86f521ed022e03980570cea022c85d803f089a113c86c90e504a642a408287f724a20a1a082d3dd033a4192045d2fb00ad01ce02b806b00e63efc32090d9020a42ec436940321e6402c106808b0fd1041602b80731f7e190486c81bb196d01ce039810521b101ce01880570ffa43dc03987a924a2214698e86d721e504160188057020a1fa4143d31d0dca43ca082c06b0117042498280778dbe43da02bd0ed0c76015c03b8fbf00623b3a03bd0ed00ae19d432090d910de01da02bd0ed0406088c02b4077a1da) (q (ReplayFast.packedGroup 6 0x109e2608600884b176ca52441789fa15c42804415842a1a6412f43ffa3661de48d987751a710fce1eb8263074e24fa1cec26b070a0bcc1519201009a00921cbc3e9045a0b3c544839506be228a1c8d1c711f231621bdc2111e110d9620884130f690d763668f708693351c2ae8d6a867f08049cd80b0813f40a442440898112027a19ec14104010ce66738d6d0e1e35d2195c17b2a8e06a407980f702510a161bd828504fe386c0e54315879623a2185c6a50ee65392183c3a715350b76191825103650ace06e94a0850f0b8c90b42838ac621cc470422986163bc4107400180020d92112c00114b9083600087688417000437f42098002123a100c001082907fe0008f1683fb00042f741fb8002190a0fac0010c610616000818483e7000430441f18002181a0adc00102b503fe00080fe837700042cb418d80021632095c001031904a6000855e820700042a340d180021502045c0010a3501de000850a80d700042f6405b800210f2014c00108550096000802880431c0c3b1401b83a607541c180138afe07aa001c6cd1c010006009800100360094497805b0bbe000c0ff81fb18b6270c045802080b7006c01280030bbe016c776406787be4742012c0010026000c033806b125607fc0fd8c5b13860092035c01b000201ac00189c300ee040c045ca3705ae277a035c0010026281c035808b03324242045c19701a1019e54a80130002006c30e862f00ce1c942db800303fa07ec045838303ae46c403b8993228203440d281a128c64e02068c1fd03f6095c12a86e903464e02045c5d903fa07ec0f588e71d7e067412a401b8036004a012c9d9146100864cd89c1136a1dec08140018026000400dc3cb0b7a089430e81fd0c5e07ec01094e12a1e1ca453c89b10dc637f404e82588003004c0338013000601dc312861d0c5e1c9455080250002264c00a8e490e810006009800300360ca430e862f0e4a01dc0128a3707ae0eac06883fd213a000404589ba800307f483c867303f641a4322801304f20f1c0009571067a1b8c84940d182060ed439782d701160fec1af88e513bd022e41d91cb29c6298a012c62b0c3a07ec84c907302060a2c13c86c121e1006e50e86250c5e1d0c00a861d0e4a01dc0fe801b004a07ec068909921fa022c0818785032624cc071c5b72a11034630e862f0e4a264c4c08e491e3e2a32045d083067e418a001c37700060eecab881fd03f63d32009c1fd03f6004c00183bb04f255c452a81031cda42743de83ff0dc6095a009c08b146e004c497809d129d004e0f882250026008406c408b946e03440948a9912ae0d7c54a892f01160ea41fd883f10c616947bc80b3013a047c52684c10bce17144bb40d1825228dc4ab86250c5e038c3a18015011604ac11289bb03760ea40db81fd03f608040f980d120d241e484a83fd050620e441d87cd0fa60ce4ad185a5143103460dd8201044a07d4068420183f602cc05f89a70dce54b449040d1802607ec01080d11ff907d60dd822500260084144828b03e64024068c0d113ea270c1af8aa513b107ce371897106be4e420ddc225002607ec010909d20ee040c14480d9201904ae04581fb0f0a2a8484e907702060a241458e86825304ac0018128825704a41e783bb240904a61eb8a3682131764082c5b5099a4b72071c62503fa18bc10083eb2a8605ec1ae40d5878a1ca2060c7bf24b9022e0458a36813f4524800408b8ef22a52044d14322925752043c3b529c61ab4a45407794fa28da039c5a3291e2b02035c5b7002600848d880d5116501a61f685d91d7e4242033c3c307e5018e2d1877b0d69017e26d85650a9901760748b2080b726149194057842a36f2025c21b0c6900fe12e804704ad00ce09080610f0d00c603080a10f1d005600a90ed006242ec0198451219600fc31c88bf002a43b401890bb006611ac7df84512196012c83a909b26f6119c872805b0a7e4194602805680b700548768031217600cc2358fbf08a24c4c865404b809642a40198031217600548768451219600fc23390e508d63efc0ce81a320ca415c94087e902124f74082404b802a43b401890bb006611ac7df8467034e439201bd15103d500ce025909b117a112445a810900b6432c01890bb006e3efc019801521da504481e9435064e43dc3448f952109016e01890bb006e3efc00a84b121d9012e01890bb002a43b431c92d90d22432c01fc01521da19a40824037a1360054876804b2196199c01b90850486091c83a90a9007e4eec613403f848641d48328069002a43b433380312176237c01f86391d2a26ac6c788b7116a48bc928928715b60e5ca1180c1088211dc269900b04f2172c977812b03e5012e0828037806e43cc00a90ed006242ec31c909b0096432c99b90f7011600548768669006242ec31c8d9b116a365c46e900a8097426c02d804b2079016e01890bb002a43b431c8063115a01ca025d09b002a43b401890bb0c7250d487b88ad26ce019c45b9065245e4f6c87287b3184d00de043907503f600548768669006242ec31c868f116e22d491781091cc2402c126909b215244449a1903d20ca19dc0ce90571086439200ac0151f7e00dc02d9084802b00dc842820d045200dc842805d006242ec019804b12be0052025c031217600cc01b908508a611a486590e526724fb40259064802b) (ReplayFast.packedGroup 6 0x13e4041815f026604f40d48373140910f621e860b0b9a15c4106853f0ac612fc2c685ff148625242ac85b7041611022ffc43d0c16173429f8563081a104c2ff81b90c0e216c42f888110f618342db820b271625b4099855909f1183629f85630826103c4a2893b0ab22944ade46078ae2083429f840d0822125424b86ad0166489c49e937d127517fe21e860b0ae2083429f840d0822181442d8495092e1a9435680b3244e24f41dd93bd26ed163629f840d082229ac4ae9227041602cc4c484970372181442d44bf8c161734106853f0ac6139c2068413082227143529259097e15645218e7328c112fe29f920b0e12271435285cd0ac61034209840f082213dc43b887d110218144308535037212540af95bd12e510f6305858d0ac616a42d385cd0ae214fc207841114ae2524535820b26be10f44b989cf10ee03a43668865097d16362b185a70ab2290a106c20d0ac6169c532420d841a15c63c1853e841b293c260820d0bfe17642e086010aaa14fc2b1840d08261044305844112b206dc41785d30a3621ec397873902be13e450f813d0c19110629f8563081a104c207938b077a04cc3d284f910ee2204302853303721ce44b3420d898218042aa85b7088208342b885cd0b1915c6303815f12b2158c209840d082220bc43d84f9027a182c2e9872f0a7e158c273820d0ae2183615f8a048c1708345474607841a15845474441836e252426184408c0b104c20885cd0ffd174e209840f0ba5158e29f8a870ad61e0c30545618b9a146a106c5690419154624b8fa909f1109e3669470850753e42548ad0841b14fc206820d05061e0c87390bd28ae498c21890ef009211cc7e042838aa22472106c5d70ee6416c213899f0ee629942eb8413082208342b08909121606dc2ea83e10ffe1f441418929294e24422b0c773293915463c1949c888306dc4a6420d8b3a17f410684410f02250c2d78a26888311044ae85af14d514fe1068a388a37104c207853e8a1b472c3e98f5513da477a02fc5d700bd08361068a64896712cc284c5291185112601e859a8613110c9268615001a10ca141c9250a1a2452106c551041a1584284420d850608341849525248602cc551840d0eee11244b689611522130c4bc44498b5a10342098411037217543e0881911ea2184a7184971346130c4d7430992b2112418489368893158428d86051312133422485628c0b158428d87771306158e2d78411082606dc2be87db0f8220fc1eb89e90c0e12ca184c77707ae16b42098411036e242c2ea856309661f043da857d06be057c48188f5107e1f7c3ed94f91186477c7d18ad114ee1cbc19a82b712320c2448a93d7122d146e2ea851a8a83410c2a542838bb208342b085512619083614185d90ac208341ae8a8b0eee16b430285b712a206dc493945b13ae29bc20984110a8118162b085d90bf61334493435d8b6a1812106c2830ac208342a892bc841b169c2c0828306ba17648ed8561126208342b8460b8aa21802304c431085e00349e945ef881a104c560870f25191546266893086bb0a0c5438931149e0f5ca2d84110c12278408495451546037453a877709860d72106c20d25ce05f43c5854a850717bc54385610bbe169c2a885b71306175449884cd29665424304828314a518262ac8a8e8aa324c42b084cd0c021dcc4c189590b4e15842ea85508c0f057c1af88d714ed17be54385a7081a104c2088983037217543ff87d110ee23ac27b84f90e1204cc30385b70bde2a8c3bb8ac11b7e2812303c561081a256496d8929140a42c415489bc8c0b1df42fe45ef8372103420984110efa26c438484f710ee17543ff45ed898642fa2e9c365284d165e30b84828b1f54345514571950e2a3c2e6840d0826103c2088745143e1ce4299888310f21ed427c81b71e7604cc4ac9425116515862b085708b1b174453845478652151a2b9c745002915c62b489830bb2476c3a28015151e1ce450f4565a7b213e22b0c5d50aca1dcc3bb85610372155420684130822169c3ff87d110ee13dc3848aa3296a26c44de892912b115962ea81b907ae155420684130c1a103c208856b0ae216dc2b287ff06ca20e442d887711fa1f7ca7c8ad10ac213e40998569116646c405994250746125c85683fd26ae143c83d45718ad615c42d785a712a115c62b585d503720f5c2aa841308221ffc1b284b30fa220e443b88fd118610342098959150e29dc49489e925b613dc09989bd06be0cd450287090782532450f4565881a169c2d68a8b0efa539492c90bc8ac706e420984110b5a545425845618ad62a1a2afcacb08611436074850c8aa30ea41ea81b9082610443e087ff096620fc3e8815f2b0607241af88d68a8f1d1439c80148a8320342e8946c8a7f0d9444185348a73538c35688f310c2127229bc87709ed147643c84f88a3717444bc45118bb216dc2ff450d881e10442e991d503c5142e3528a788a131df43004501a7fa125a27ec413081e1ce429c44b38372104c208857d0fce0782258c3ab2b050a0e3bb83d50372104c20887b5050623f43ef940b29a90a0e1d581b9082610443da828307aa183c30588fd0fbe20ec46181e1268a560a247c40d082610442d4882f10f613dc3878a0488931dcc30044418b6216b44a4443f8b5a299221ec40d24161c2420b813328ca2522215d46b105d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ea259c5b10fa223ac89989d2885716bc1f08c01251255da209c0dd2a8910463e8889d11d614b477a85e6841b02740d74013841a171c21580130b4a104c2089553113e29d44f88a648857004c21587db096612fc5328773125226f488c85b9150e4b6ca3e8a048a370e3c3fd44bf897e0832259c20d0ef228e2215c013041a16940db84130822171c2be4083875205ac2e788ae8027020c54b8959002610aa247c201243111f60eb83832a85004e00994e1154510de027843688eb4a2c27f40138b46004c2e3877508ea2a3c2ab847d091e168c25992432a4a02cc29c89bc89672a3c2ab8a86891f29644b98923057f075ca9283850706032406182be88fb104c20881b928da0f8425944758eea171c2d18413082210ac4e381d7248654947248383074602cc38495430eb223ac3ff81b90a3510ae0098a870aba293a206c0a903563b0c0218024832f05349e694f70402060404881aa8037006caa2814b0282181a009c013041a065c54785a30eea1d4c2e38083082610442158983133e1032215c5a30eea10aa1bcc3c7293d006e0be95432a8a006c1c6838301ee46c4a3d8200832f25642c781971472004c547820d0b8e04cc4ac814f133e2a1c4c181b90ae1065e106877907e2171c4ac80130106104c208848f032e54341bc8a8b0b3e10369d387851d310de6a8680830ace11d20cbc7790b8e04cc0a6814f081a27f40cb853f06f225f41b0954b142d1036206841308f9123e206841315265434a70813314fe11f62cf8e790cb911d63c290e6887f171471e442b882610440dc85c9274d0df6a7182d723cd051e2718187028e41aa009c9591262020c00989c729c2490c0eb9525070a0e0c06480c3057e0df421f8a6b0b422a721bec0b301061034209841106fa2a7452f897f136e06e42e786ad0ffe216c24e437d8166104c20885c306fa06e455186050ffe216c2ff440f82ea05fc100437d8ba6262215fce070c0e07cc0f34013857e004c90c950d2aaa030c0a081970856103c4be86070c1607cc9c48a17145a1ce43bc837c881f543490c813301661034209840f09f221dc43e888110c2517423a8973111a25e223ad50d028248640599555081a182c39c8a11111a284a215d50d028204ccaaa8083081a104c2078a8112fe13e43058877143622042e687390a65065e04185631502169c52f40138106004c2ce856f0aea521c8f2842b1539004e041840d0826103c0098133029605040cb8989153a2a2c30584f9144621dc440873928b9065e0098141029604cc2068413082211f427c887710fa21fc44088611046065c05980cd091e25cc23a8960891f033406180b30106181c0f993890ba617fc2478a5e832f05340a0814b0266020c29a897f1402182c27e858d0e1e286c0cb87730622394451945358282052c207865702be260c27ec6070cc111f60418a8112fa182c50b84fd0e720df2009c0830826103c23e8a81151625f452c85c30026571c0e9801b145a0f1c0af877b136614d444494e28027032406180130ba511f6041847d153a297c4bf85650192030c247801314651596041840d082653dc0e98a01078e1c3c4db84f7251628fa247c083081a104405980c9018603340f989b70fda1ab44ed849d100e548a23ec40d091e18344c48a6b147a11f405980c9018607cc3f689e714f61de42b2447d881e10440ea81d3003615fc1c1815f03da037453d84c508f918362e18413081e174ca7b81d3078e1834441853502be006c4b489650ef61632306c40d082621e48e584f70e1e27dc4f589950ef6538a2e9c5c30166032406180cd0a3607cc3f685d3144e26a44e78a570ef60df413186cd05ae1ce403394131421174e2068539133a26344d7877b0acb2234a37880c8a73103420886ad093a218447989a48a371034208896912c225cc3bd8538891f571c06480c31306004e0f98012857f123c2b1848f057e173c2b2885b10ee22742e98a6b0a36178a2e9c40d0826104490c950d016604cc27c8a59093a0c2c2f245658b9e06e420984110ffd146e2628a7a891f0afc2e781b9010610342098411153a2a0452f950d0b4e04cc2b242bf8b9e06e4041840d0826104424791e529ee22442ce80b30ffe174c28d885b11d61cbc0af816b057e17fc30289b708ea297a2ffc40d0822267423a8a26857f0afca3e8a111c6e2662247c7530b9e06e421594870bfe146c0b5848f29fe285a215c083150210ac500460781ee181a305d5470ac2181e07980248bff06e42d185ff0c0b1dec29f45ff945a10ac4f545ef87da03fc0f3458d8b5217ba215c40d082610442d4870f085515c620684130822167c2b245638b3e2a1a2b0c0f72a7d14fe209841103724e9a1bec5c30826103ca2e85d30f3a0df4a884379882610442f2853f113a0de43ff453f8826104414f837d274d13f63ba8a8a897f1dd455144758d5a1272220c5a30ef6179221ec0492989004e1f3801327150d963bc83fa841b2a5c041c53f0ac61034209860b0b9a10f40db85ab0c0a21dc041820d0ab215842e984f909ee057c39c8133027a1c24ade89671d922592106c5cd06ca220c29f896d2b7a057c27e948d1419020e30585cd0ac610f42d581b706ca1f7c30287d10ae214fc0418dcd25b62834a7889ee810710f430585630b5606dc302887710ae083429f840d0826103c2ac84750ac2) (ReplayFast.packedGroup 6 0x472c44e840a89eb414487184f5216124561088e1323ed02c601280cf0161244644e91c7250500262ef8a3500112396585877b165921fe2ef83fe90df0ec41d78b948ffb16942ae894086f711cc2338fc8801300245854187876e061a15ec0e91061061e47e95c11205016e2dc89528013061c15e800900b61ff41bd86bd078256c4a9b8ab90b8e179c3028b2c8ffb1b0c00495b111c90dee13583c1054638b49d642bd830e016c2ef87fd0f09061e0c385df099e54dc86d4187857a1554004837b0bbe1e1435e805b00120f042ed886f27a2476495d8187054d21be2ed805b03da0e3c334437bab6221fa15ec05b057a21bc0aa821106ea3b7c72f837b121719e49b242bd921621bc26d92e7020e40fc2ef8b21099e0af426390da90df242c437432986522b22485c05b0bbe242cabf8784896b12d485f490b8bbe133ca5e9537219d24262ba8b2091d30f046e848e795f2132457d48e5aa6e282a154c42f0cb20aa203fc4db0a9201fc97f404b80960a8246fcb9b0aba2eca25cc5c508ee131425c48dd913e1f4c96d8c16916f2b045de405b961654dc00495b100b61724a5085e701ba227445391c7108217ac0af8af3074a12ecac18b0116420d7c074933115c9016e5648af300122ae445b805b297a17a444f87d325b62c9245bd5b1164217142f3889f114e22dc42084db097623742b3854091bb063c58048d78b4616945ca40db8b4a167c5c6405b83821af42dc83c90ece159c0be805b07920fb4570882f117e036a46ac78521f92326a0682a48a8305f42ed854125cd231e2d285a1174923169d08d4c917f013495d48bda5b62ae245bc7d32396222c55d8b2725b62bd245ad3a1165922b612490869147228c45684511e8522b6861846b1f65228e85690b308be3ec2450c1c321ad226e1b089e483b70f1c01280cf0296076a43fcb0b16422b2457280e928ed20ce59184c5163920c62e494968d6f1adc0c8d41714f106260c881890049188e6638d390e1e34ca004c87f297a0022194c89b1641002658c8b0b001220cc4508329160220c45728b19112a227447c880d16410ca644a83290c462bcc1d2887c9143543c004489b8c5a2b92419cb0b16322254453884107ae499c00485db2a1e476c3ae88330d9a2b9234fc4770d3d21f61eb889d114e49ec420836490db0f1c0df83a11cc609ac36a400990fe002242fc87d1b01002643695070a3e52f4aa285c710be179444e889f114e471c8e5884115924a0c03088f929f22c2c0048b2c911316049ea486d878e075c2ef878510da2222445caf315822c92444c727110743f4439cb25165a1c3c579486d90da01ec9e680cf29ed21b6436887310ff3604464887da9723922439c5df0f0a21bea5e90e690db177c3c28567219a1a4421884cf217a436c2268b1290bf171c2f2889d238e2b4456448578b46167c59348538d9a32523abd535139244948a7442587ae0f7cad4405b8e9a176c26d8757084a1c542cd86850e86016c0c784811dd521462ae85e8909f160c058484984d60f1c77d480784d647dc4218f61100d210e1ba8211012a54a2419ccdf1a0e12ee1d284ba8c472f8c3118bea8fd306043f440cf818e033a418c3c7037e09ac1f4866f0d7a2b8453c865b0e5120be35e9200905b06042a5807503550abe17982ae9047167c2d08d529033353420f8d6e900f031c012400991f2230c8e385eb14e6500425886f70c7a49ec00447fd84222b820c3c38f1e7a124207fc5db07da07b40f5818701fd1fee2cf85a118111fde3878c088feb0604a5747f38e1e2f8a3f7c4c924dd1fa60bb80248fc71dd4596435b86b62b023e0c3dd01d216323dfc97b1c4d1ef62e284c500e51ece2628b068a9b51442a647ab878e39aa13bd45125fd04b600f812d04ed0a76a95829d14f11ea60cc93328cbf0fb432f44998b42157420f85e3114212623cac59f0b423542067c0cf00491e4e1d483a516e5081610282070d191e460b7878fa5d6002a3c6c5a50b422e823c5c6bf0d6e00a2283c8a7074a141a3c4c78328b11e1e1d592e52b051e060a689468ed34b944f4475d87da09ac1e38691006e17bc07f81f31eb207b201bc173028200da3a0c3af03951c4e46792b68e070b8c96b46ff901a358a37ac56b26191b061c18e28892f107c24b468f8d1e3392348c3c728391a3e3878d6a8d1b18ec320468b8b46179c91494e28d131f4c8e1467787ce50b233ac14d035919ce0a580cf2b8d19c62e88eba8cdf1d3c92f4669842246fa333c1310049198e4628642806720345d54013802600ca018c0130061184600986108017004c005466180261e5232bc0130f0d002600980088c87004c4184641802620ca31fc0132649184e00986128c77004c3c9463980261e3231bd1b91019022604491428c6316a4387875c8c5f509493688b28c5717146b146258d921dac33884b68c3b1d14954801486e30dc41fb460f8b4a2ee2306d20f1ab11816906889e8bff1dd46b945d387da1fd40f5817301fd163e35694e3289e35ea1cec1bb0739163636684c5290515f62de91188aeb171c262857188ee49e407486cd0fc515be1eb83a7101a0b5c8dd453f8b4614fa2b2c18d05a5158e26286cd141514fea71922913e114e61ea82d72ac649e219dc3e10372471c47c833b0f9914d61768367114512fe13583e923da3c1c6f8912f0476)) (q (ReplayFast.packedGroup 6 0x37544794a138b96548224bc5a708ee130c24b4337866e244a508c5cb08ee130c77449f5836e517c2699052897f0f0425f4693876e1a4a48ac4c3223d106e20d86a506be47ea20dc21123ee2454719841a8fe30f5c3e887d307223a92322c38704e237f22f6c43b0bd90d064fa844285d3496493186f2858324a43e883d70956243a107c2e30681037e0818764817b06e41f986ad05ae098c1d583d30fbe1f9440191cb0f360b0494e8293147e0ba407280df017a191431d87f1041d0a461318290941b0e9c3bb959e8f8b16b43e242bb85760cea148c5af017e0a4448f43f385ae0d8417183f281070d840414a078b5e55da502c3e90cdd28068af919508d23f9a35fc3c90d7d27f69258327299d1afe35f805693ef4c0c45149f585d61a02157c26b07d20aba47dd56f1bda23ea340c68113e34c0c1684611824218423e2c2d707a61f124f7c15f00bd08a6322822893db168ca0049eb88ee1ffa4f3ccef087633aa3eec4c50fb9279647594c711e1278698f94f485ab1f443ea82d50ffd277e1b38f4493b70a8c97c87668a171c242858d7a857b131415e493f84e224fa4e5c3c104d646944e549d98ac631aa4ebc395070e0c8216ac87b05a9273e56789291561271644c8b00825b178444e88f9025a2d9a4e1c7390f71022e3a692192aaa022c06181850fd92706ab28cf4937f2a1437094e4937b16844ddc4c50f6526de2628739129d26d6262894e83fb22640968b5a832313145b0412d901a2eb2045d219018654341e585bd037e0fac2b08201011607f409686b3032126ce2f2889d135f23e44d5cc95101a34ba4d4c89917d5269e4068d06934b1b345d649a397ae1b34609428587ae12cc1d58e5906760a144e944b3907212cc530499d874e0e945664217842e097a4cdc077105d141e283895693331b4c8ff49958ef231524c9c22d04b5263e3619532931b566c586493f87d24a9a3c5c5c70d53255c59045e38d52178a11ec23d05a105662d0893f0f1505260ac8149131303d407c8024930b08b493f879681ff023c07f498399d2538c61c498192ae34ba4bfcb3d182a483c5e349718fa6227c4b8497d8d861cbca8c497b887e304a4bcc22f01f235fc37082d092ef255c5d64973913e1f4c4948bcc92e3255c609496d92ae341a49dc95718d510461db85a10821036633580b68087046c08e804301b120de2d08863106e53ba499c0dd1225196e2ae8072862f1dfc1df87610d7a4474151865b062e24ec499496992521324adb4967898a56da3fec4c90ff9212e1ef94408c83212c32049658d9a131c4554961898a329a4afc4c518d525762648d4092b332cca718c2c909348ac4ab478b9256179a383c865126112461ab8359072a0bcc17a8235046606ec424421f80ee1e2c15382a504de124410f8028847f08fc2a444d981a21c1a005c4d9001517162e2895681631244058458d87be16321b2c3d706c9020e1ec808292af16844f84931898a24c214ec04d053919d61b9867492a70f04a6847ab86ea1eaa3c0c3750f011d262ab87488a8f147c2a3449f8ef2127a417c3c9105d25460048b288943174425042c1874e0b02457c3d5115d253e2ab8f8e929b171c796494b876e570a049c775012525263bd8f7e84130f04104406781ba019a4a3c3c91f1925161d48a3a9287131c6a7493d8b4624f24a0c62d194124fe2628c12927b0eac14f493b9d661ca249bc5a507520a7a49ac6a91a3a131c68a46a9898a34ba353c4c51a491a3619285751a5d02ee2d08ca0816f477c37b852d13a602ec05b86a70d521a32211c62d1a9d108621184210d19018e1e9806292571714609492799ee538c61e42bd87ba0af20b2c26302c9234616b8b3880c70b5c3568062917f0f04344486f86be1a22427c3d305ae29822b1c5a10ac51e665d6837d90aa31aa0f6c3a70f31055e1d5837c828f01dc8fb412b8bb6051c0ab80c90186181c09581e882af176c0a3815709fa04ac30381ec909301dc1534165876606dc17181648f6743d440641578786055c0e94665898a2c6a240cb170d5a2b52201c7b3160907b60f6838f109e19921cec4812b290ca61108051009a288216cd4df10de3322013cc57039500260048329004e529a07fc26b0739009e0048329004e552c2018ac8804f0024194937f00120ca446887730efe037442480ff117e1b6401383bb07e254dc16c4849aa0e2b241f09537106103fe42480fe91a31dfc3b983e507764b1446886d10db2488c361892b2a0e171ca9b85e72352227c581920d155d15f6015892707110ca6004857d223a0ca2344d1cb0d111f8e02e8ac88afb002449a947d0012171c194857d2a6e2c9455c8af30ffa2c4a194c009133e1f8c1944935926a002202ec05d15c924d64cf877306511e8e06e815f0f451a26a568688921b1cf49e042b5a4a624341514101856a0402499c3bb0d7a3d7412782a289c313842a749318b8a5262301c69900510a861268603054124be1bb825c873b08e41ce82b90741248611d8920925709ac1178057019e0bdc24648bf84d60eec45f49278d4a361a16cc26b055a09e41208dbd0dce2434847906f05b242ba1cec2f504760e72492c39502621242491c6192421248639f835889c313843a1491d8092011428a423f847e152a48cd30328a20d6245fd223117e0a8a48bd3f70a91102e3ef91c70fa6) (q (ReplayFast.packedGroup 6 0x2b92472c55719551c7657983f10bbe28d438e88e50012543cad883d32afe177c59093b31cf92396590856f15b11f86638855d18b91c761f888e50e3a1f84a7b91e50d22031c2bf81f303d20374590858d16351f861f888e529ee02cc3f0488585ae2b5a3f0cb2d15b2285c58d471d965a0fc4472871d0fc20b5c56c47e1965a0fc447283d307560ff441d87d32b622ae442695768e3b0f044a88ab906ea1a24589889f14911b262ef8eec8d8b1ce444c88850f5d1a8e4b389288cfb537c5da92708ccf1694504464b82f24e22180c0f5123e20f214bc5b1075a02fc14b94e311d623d43e687a10601051ea92814f028d18fe2d884b323f64dc47bc42978d5a02fc14b94e286f71b14364863e8343025c0d08666866f3f747f984511fa10a46148831d863a0dec500431d88c211b42378fcc86333f9ca73845b1fad0a467e58fe484e7014c219410f8e3a09ac35e882f0ec2448438b8583031a1a8c37586ef01a219f408782d0844b4fe41398235044909b60d88319035503de15282a704360e3c13681f303d6079c2c480f7144e249211ac6bd0cd202741ba82350c9508961398291105e02cc0009375146e08942dc8d3704e6528c5a183d704e644843b994a30fc2339c1eb827322421dcc35e83a505c60c7419b883b13d11f865c18c0119f90896139829100024dd457082031a6e339c1d283371ada344417187e08003000407c899b044a0aba148cd3719ce0a446ad417f82fe05d403b451b8b721c544a343178efe102428d8316937f55149e68606931707cc2c0857f03d607a41c680f70c0e07d40984337946609ca162c3e104c61b34074879b066e0b124c2c3b304c6213c41c833b0b560ecc41c883b238e1f4c56892832aee072403080b9016a0ca24bcc6cd02d925be3bf947c923f1b849714875aa8e05ec2b0836914a121a604e81a880070b5c00142c3875a098c161483d81ea5542179c385131505161798145296d09ce9fc8272904f0fa404e836f045a557c1cb890d0d320632139cd3704e6356a412c62d1a5920863f892da861b0f848e388f915a24a0c06e815f2a663b6c18645718baa15c2402c3df2a151e4642588fc8d2b02748f0461d84fa1f32248c23b26a50ca609b87908527098c427883d05250c361f4898485970f2c2de94e9065108d61fb826f0e2e0b2a10fc56105da0da410f82350d2905b60b6886914210a762a09544852309cc148829d14661d8438491210b7234444b78d6c853b0bec1489375190a0e9413994a30d7a1dcc14e8bbb036e0c342dc8cb11a220b8c18e88fd101a359a18ec81d063a1e6a186c5af036e0bec9ba83a51962344450f8d6d183a0b8c6b384770d9a20342e88a3f11fa35c440e9543061a080c423431d84c2276a14ec773190a0e941e486bd03ba2eec6008a21016620e4153826106763442148c27314660a44890857f23b6307489085b905f632c450f8a770fa2471c93c8d66852309cc14882fb183a0f248ed829d0afe251a14ec3eb2a9605ec1b78a4f092255249a942918ee632c43168d6684e731dc148829d063a187413947718e8a4abc00a42738ee234420fdc6e70dc207ec1398bd28ee328e460e461d949a02fc49487d710c2339c688842b0ee6223c6b68d67092e352a18ecc7705f64dd440283d7036e0e9418e91990bea1fb495785c102be34441718875104a209c3cd88ff04c21dc43618bd2863b30741eb81b7074a0bec494891f0fa21f5440f8d1105c6083c18e87cd1ae204cc50f861d1b5520165dd85bd079646c490c833d01f225e46bf822f150a539214ec29118ee0a748018c1d12521f44400d1c706de4d3a30ec7090b724ea214ecbbb0b7a0f2c8d89219067a024407c8239023a26fc1684291996231dc148829d149a344467383c50c3a4f345188c1d2a8655141c683050c0d194623b86cd147d0c2e23b8a12853b31dc17d829107a60b5c521829c85871b34328429d853a0b0c3b983a505f62eec9ba8d110b7a0f2c8d889b1257e04cc384829506210b0e16b83a505f62eec9ba8d11183a22a400d8d70853b098c16b83a507a606e414e87731776344490c94e505c602cc3528800853b06e417d93751a2207b4425883a852b098c16b8821103a201441d8295061607b2148c29d052231dc0db83d305ae098c5188c1d19ce0b0c8ed954b130e203c2e08d711ace385c6b64a5181e6027451381a8852331dc1e982d705210b0e60e954701ba0b0c6b34a4f813a0dbc195429d853a29365dd950f19cd0a765dd82fb0b7a0f2c8d89219053a360c19e4a43a6ea247a518ca311acd13f635c872880cf476caa385c100cd02c6066860709fa05e4058414386ea050a4a9c3c70d2203340e98a2d028226220eac14b03a9051e20781a88287051c0a18952947f134ca36816c91530f5c4544a3d85c60d849874a39a332187241ac07702290c762d780bf2b461f5440f87a106c20b8c1868835123d087e1b783c904220bb4587831d0e2e050c10f4a378fda03ec0b9817900ee28b24adc22d1d8e292c1b780f901ea256c01249db8792276a0a3c26b028d28cea518bba94634a8c93c4a2d813a0452513c14302a20092421c15f1e29051e421814694470dbc9984a21ab060fec1e98bd4943f339c09e8d6c83f307dc0fc87cc943b04cca3a4a1b843600924e8c4c313a1285e3568a1729c5286679b94e2942f) (ReplayFast.packedGroup 6 0xe460cb880b06e610b407b877b124a25bca3e895d0ee650842d082bd0b922eb46b484110722422493d8d06924b10b407b89090ef724941b983b912de2b244ae91c1071a30843bd81589017065c492842d0846202a4c5c62d1ac125769e6814d29ee030c06482010fd202440d4480b81ee30323bdc89d113e23e445c880d16791a362e384c70f6514ce3bd83a90b920f4c42784b31076252c8e387d30a6617aa0cbc197085a03dc405868d18361de42d082bd1ac5202e0cb8d588f33158c59e421f8c5a2e720cbc68d0ef2202c346842d143e065c3cc821f0b420af41ee85c90b4235a45d6868912ba179a10fc5a1057a31ac3e28855043d1e663cc823512a11e662d082bd0f31065e483950f0b420af40a693cd1642065ca7b85550402266c4c54a1f943e202a11fd235047d287e211842c9413354c2ae8d3c93db0f7451d499b812206041af81a88d1b202c216868d1335276e1db85c9185253742f2922b0c21266e216880b1a4a1f0469744998166126468d490791222542405c0f7085a266c405468987820eac44f88a7120e1a224cdcc0d0ac6304a405c0f717f1102e1db840a858b06e440688fd1202240c40587e50589262e2e483dd127a51dc14f80e9074e31b233ec3dd0b922ed433e947705ae03a463549458b9217944538841109e51dc07483dd128a2d424c1c5a50b3e2cfa4b1cdcf0bd5183e2d1860e824b04943e64961812e0092493c8fd101923962d1859f1831210e47588f5238e1e840f088431ea921be04e815f2ab920ae5e68b4510aa30323c0cc2901d234ba216c0bb18f510860308328881f108427b4363813a532a0b1c14d29ee103c434413787aa0eac2e481b90b46155c3a492df127a537444e889f02d6058c8e5836314e627b4415870b04fe10b2018c5a507aa172444e889f238e1f4c2f581e3235e55dc09d813700611266264849889630dcc2ef8781013a15b4ac640bb89620dcc1dc80bb0b4603dc5eb85c915ca2494437889116ce1a2444f85e712c23282437c925185a239443749258ee651f2472cc2d076a1d4c8f285810afe3284356947d0ee62564a1088eb012618ac2aa89628f030dcc0a695c710d2030c06487e88a6718440f144b181761d4c29980f717ae325405d88e5185a12c43c08b67075627742e485a31936328420884c9238e52842f388a70fb618442f544b18f022d9c1e083d50b92168c0c3894b09620d7c34487df113e078c2f38ca7095253e2472c0bb0f0221be5b3920f19411e063c0884519551e063c085550aae32bc0cb8ae48f030eac1ea85c90372168c96f85e5127a227c43187d3239629cc4f687090f022d9c437913318591e061af8b1105c20e0413f8781185921be1e083d50b92168c2f2893710de227a308c0610c22072205dc0bb12de32ca05dc0f701762f5c6598925124e1dcc44788e5195d249e65785571956261c78f8c86924b016c655855d1935247e2e491c711f249ec2f581e329f23de435081610952247a05dc0f7124a2f5c65980bb0ef2325205dcc95195e02ec1ea85c9037251dca6e806102d6321c4c38cab0f72499c2698735274e028c34e84af01d9249607b8bd71966172428f805b13ba325465583d50b3e1de43dc85e528ee537444f80610fa6543c5b38937235e55dc0908a67027602843c743298766568c05a81c9006a0ca248fc03500611dd62578a128a6732543bd8cb28a6314c400a412b91fe1ce43ce87c681ef03dc0958c7b1e1e325210dc621259904ae299812b123e4d6c3ba412b924a14cc07b89270162458c6608b6b0b8e330c2d0821b098a11dc40686cd02563312493c533123e4d6c66f880d11fa472c4c18cd888331064406412b91fa2404aa987b30f3e04aa10dd5450436330a492c53315e50a6617c82988cef0ddc33b491f8a6603dc66347758eea33a243ac2192a4d14ce07b85331e1e21d2468cd350ab6346a43ac87511a21d144e0801491a326fcaa1838d07060c123e3c5a5036e134c2ab84a1129d14ce07b8f0f1615128625085328e3b155c5d94667924e33b2290c739170912de39c8b0086f311dcaa9812b8a4212da07bc12b01ee31ea10dc0dd0b1902c61bc89d50d2205042c180b0825703dc66f856319b103de07b871d0cce04ac10d466790ea18ae65786138a8e321a10dc9bf02fa184c04b81510aaa2d9c10d81a8843f5474a6f83d3174e2ebc5ac84c511a1086e1af849e82db15bc5d441238b8618aa07bc71d02461de40b6957f2946556c35e83c507a6087c10d80f70cce2e945c28bb3176e26dc5d64667875224920b6c77910ea543c2e38667174a2d5c5c282d704c62eb43e386cd176e05b45cd46b589922e62333c6b510aa15bc6a7441b85ae199a091c3f10bbe0ffc091871d123e1bf4a8e841b175a158c5d2441b87560f041e98925083603da492c0b303963de43e9835f113e24942aa870484370f044df95430196086c7a0496783fa00ca492c0c5019607cc0d681b10122289a48fcd690ac635723e3c6fd2a8a0374aa08bac82470fc42ef83ff0e3a048c37ed1e529ee0324061898a8247537c09186b598d6158c6324613937e054448f4123909e20e447c826305ae0f4c2b78a470d8e1b2c5d6883911f2441c2e3883b0fa606dc2d28ac52aee50c43e6803502461bf46b48f9b0d6a252c31e813f0f8e184a48fc9bf02fa025c0d5471d8e3a)))) (q (q (ReplayFast.packedGroup 6 0x5540478375045e172444e889f238e472c6e681e301ba1d1426e815b071a2c443848a7316050ae61188013138e2c2a092c013024a08c6009822f04620ae48e383d515b22cb42598ab885730f541f883750b9205542ef85eb0652078c0af80dd035a06a44cc8567012a48e459487850e8a14c48664231845e172419682310572235c46885e4857308bc1188b290572168c2d285351e3e2e1a15cc3e5077208bc1968ad906ea172400981550bce130415c88eb165a56941da87090eb63b7c19089d70d4a0864178818d28561bb2118cb0b045e5474009856715b20dd40aa8353046223acad287091dbe494c28c4353845e2cb2196c5c9113a471c1968b291b9a0ca467a823186ea08c4009432986ea0ca2196c89d238e004c2b3837502aa278c0d642b986ea08c60aa83e5077223e48e3817114b608c415c432985da0fa41168ec71eda0d4ca0d802502be09c499081de824b379c2dd81550ace136cacb408f87860dd4092808f27490ae61ca871913ad08be009805b130e183a077c55b173501662d28b568027004c2ef80ef004e0164564412586ea0f0c1768ec7005e3db4754802481e306cc0d485552a71016600980590bbe03be0a68375013a257475b405981e24f2c07785df00b21e1408bc56d21cd03be41194bd024a03bc08b83a70b92179443e8b00822f4f2c58540ef81e203bc08b85c90fc2179429a8c79075621f4624416386d2058a02cc027165214d402c41178b46167c63940f1aa1e004e0138117179a045c1178b5701a21724009929f01e2315462481f712763192117c11700262d5c2e485a50bca229c420889f0fa622748e3929f078a08bc62a85eb235e56140fb815f02660d7c1968c48845f17242d285e5113e1f4c44e91c7253e147c62a94770bd646bcabb81f700c2048401a80a102de1f2c4dc863883ef0ea443e4117822e07dc08b8027181a24a42e3897081e30f141b4874d008e225c38b82ed1bb24e947b683e90306248415c80f083ef009c5a24117822e07dc1d3822f03ee172443e8977174907de009929f1725045e19481170a6a342a08bc3b303ee0ca42d285c910fa045c2f384c71ac10ca60fb82ad0062155c2ae8117065214d4686432986520ecc41385c9081733fc49487d3113e25b2194c5351601045e1ea83b30b4a17240dc82ad10fa061c2f387d110721304ad19583202202cc13e8b13022e03745cb8ad1065e425a018c3d5076616942e481b90bca51dc93394dd113a227c43e80610fa650c4194877500610cb617683e9112e186c248835283ef004c94f85c91a4a53d43e9889f1301061e2e485a510fa179c1ea891f03ee0cea09dc5c912221792092c3e90889004e0928085024a2d5c0928c7105f60ab45da8125065a03bc00983d50b92061c205813b03c6227c2f394f9095231aa09dc3b70fa6472c78281c880270f541db85c903721794a3b94dd113e1f4c8e594310392072c30887590eb600c409d80a10c7a13b40098893118211ec23b86b0865b31e4092c027065a2d141968125176a009c258852b182e18cc44f892b0cb918ce1d987d32396568c3ad828d129114ae9e5832d004e2fe2258c32d004e3082196c125176a14ac5de93cb172617242f2889f23960ed43ad889d238e06e41ea92df28ee24f42f5827f01ba057c3e684b1065a2e12295c1250a564f2c5da83b30b92179444f87d323961d6c89986c88a572ed4092852b0b9217941d9889d238e51dc2f580dd02be21f42588d128a574f2c69c4125804e04945a28125004e30840928027095b483c6064125824a237a23fc8491251049609293cb1a72357405f82c10856344a092cbb5024a4f2c69983d509660a14685836905f9049690783b30b9206e42aa82fb0aae102c4a593cb297a34941ea84b30bd629841fd81e300c20d7c092809d108504961d991df13a61c2c13f8124888b08b4ab441fb8e3a2eda068c0d118e904c6435874916a503be9e58c5481a3155c6384085804e2f3202cd5590aae3c7c685404785da3db4513802f838a24fa013c047013a0dd402385f50afe03ec01383c525c6266426c81fb01a21acc3b24027808e400c1f695430e8a00543f6812301f61bf423f81dd055a177c3c28fc1207e28b497180b3098254742f3889f0fa6009c5db802f23ba1c74873402f80b23a642aa8199088a4164866802f0a5602149d387a7095a03ba023c3ed0c660bb40bd85f106d23db4969823b2a86476caa3858901fa289c0d481310bde011c9a983228c6b2264473463387da550c307c2df165113964e78b0489b31d8c373876688ff0fb48e042df8a8e2c02051c1b90bca22748e3889f07c2499c3dc8ad1250650c434d866b0e6214bc32193a7095e028c23f422f8a6a2e1210bc25d04be08bc15c821704ba009431a8633046247ac16f84e509b11236ab788fb1bda265c49642cd88b2461210bc099042d056e4cc83c3072a0b3416986d1091a1c840ad423d8da608f22ffc547170d0e561ca887505bd13861d985a5039112c61b39330872313842a541f5913a23e44d440bd817a37320cbc391032e0ee407b84b112a225bc1b989070c1e171c2ff84011ae60e341e78c1b176e22e43ef889f03c2078c2f385e502be037426085550362046c0d68091018a07d2258c391032e25bc594947d0ee635cc63a84b10c1a2eda258c9c709611dee3e9947910d1) (ReplayFast.packedGroup 6 0x227c3629553197611dc65c40bd817a171c19681650527551caa580dd1a4232442c68d2a82cb004c16a81b7072a05946268c51052630920b2c42528be1f4447c8a4710a633bc0b28c8c872b34746768c4b19160d4e3c8880c865b004c16a81b7233234846288d2b017e517c26284770fa21f5c3e987ff10c2227c44684e90bc10b5607b9199198902f61968013017a04f426985570b8606dc1a983950d4e347462682d528bd0e562f087b3113e347462687d328bd0d4e6458c2513ea3232196c013017a170c3f6900302be1b146768cef13ea30f205ec5c301ee400c66180bd19690ca62e38328839f05ec1b684c127560274a9681cf03510ca62ab807326b62ef2078c5c7133e155c0fe890310c617840c8935b01e10bc62e3809d0fda03ec801815f023a1304178899f176d0bc62ab85e1113a220429087ae8573098c366858d00ce0b5c5c4419183222d7a096c55702590a4e209858c84632d445a789bb1691085e00981f50aae170c0fe8903120a218c42085e1042e2d442628b4e842f0eb411884c517162d8410b8b7c84630eb45af8b8916f6085e16b836111d9080e2e3955b0aae047408a84c10166178444e889f11f2217444c8b7b16fa125c5bc41f596da03dc8cc900316e62dbc4db8b68827f170c57480bd15e104de21487350c8104ae6b98ac111d623e437f412582f61a52078c96711fa472c45b40a38146249a060c26305ae269403340bd82562262051cc4f109633c2042c4c7180d009e04986ab0145004e0428845018202f417d801301ee009c61084ad168903060428845010a02f417d801301ee02ec4158fab17f1009e17d8027017b02f4078951d018103c6422808481830bec00980f1017a02ec1ee81b9024a04dc1da80c104622e4a09bcd390a7235a2060c2d7109e030441c81f90a662eb2092c2fb002602ec63282bd18d503c605e82fb002602ec1ee808502aa271c1b9951d024a02740784125817a02144e38ad915722cb4081d20f163502f617d801301760f7404281970e3e49f44c386a5017a21140818125109e0b5c14988390406471c76f8dcd06be2e144878cfe824b261c67a89e11b99040e17d8013032e02144c38f1f189102f67d5808585f6004c07b81970b86021408180bd168a239428f95590bca227447c812502c626a2092c2fb002603dc56480bd8206021417d8013032e147c05d812503ea04fc09b81fb01a2155ca408163150635bc6a980bd1a1504de0fa812505f6004c05d83dd020602140cb85c30bca537444f88a702d6472c420821717662ef45ab81371725085e0b18667109e31220fac10305f6004c0cb851f10ae52ac17d80130176065c09285c30bca229c585884102b7213c56c412585f6004c0cb813105f6040c09f801301760f7404281970a3e177ca6e815f02d604940a69421170904fe7338bb482070bec00980f702060214a878b448207021417d80130176040ca87813f0b3e036c5a9884f1072471c93c8ba8827f0bec00981970a3e0214a8781fb020602ec1ee85c31852179407488a7108204fc4278b8a827f0bec00981970a3e0214a8781fb01760f7461480e916a1040e00980852a1e556c17d819701760f7408183e305da147c0fd83730b86016e02d85e48207147c0fd955b29ba05ac5c2408585f6004c0cb851f01ee02ec081955910d6229c4208bcd109e2fe41dc93ab05f6004c0cb851f01ee0214081c2fb0026065c08181318ab6155c6a2410382060bec09f410382060bec00980bb07ba16940e381970a3e034461480e9026219f46974131838e0bec00981970a3e0344098889f0fa602ec1ee85a529ba057c61480e90206177c09281331eaa31b2081c2fb002602ec0cb851f0206056c2ab896f290214e46b0415b85f6040c09fc5a50026065c435889f0fa6564409985df0a3e02ec1ee94dd02be04944538841109e1e02092c37312e9040e17d8013017616940e381970a3e03444b7894518a90216aac81f510d5016e70c889c804f004c07b8bcc8027016c0098027108a2d14042810300b6009c2568c2082070dd400981550e3e223c93e88a513ae0e3417881030db23b8a042c08500b70494117805b02b60ae409f8013024a21141948bbd176e2e146e687df2396085a194c8450ace0c840af85eb0fbe472c5de8217a9c62e9202dc1250026016c10b42b9827e004c4228b56827f0cb415c815b024a004c1d485a507aa06e427382fb042e04fc25981f9238e276c2f5855510dd04fe17d84e7027e1554190815f0bd61f7c3e98328827f16941ea85c90bca51dca6e889f00c21f4c8d79577125204fa196c125045e0ae46248f1f18e90ae60ad812500260cb415c413f824202e405a813f0f8629a432b432d80b6159c1ea832102be17ac3ef91c70fa612cc194c9291ab90ae6009805b0ace056c09285c9057221bc2f54321813a557215cd1c718f21044632415b802621149e58b93002604949e58c5502b60ae410bc22f013a0dd43a683c5111e49f445286d90dc61ae43a2838d107a085a0adc013024a4f2c4228375013a08bc2e481550ace06bc0af815b13c2078215ccd390463483c692422f86ea0bb41168ec71eda506c01280f51b95056e1ec8cf4824b08bc00981550462023c0928b290572056ca8383d50b92179456c8b2d0fb207843ef91cb29c62c6a0adc2b907aa08c40928b290026)) (q (ReplayFast.packedGroup 6 0x37f427d82710e1226c42ca8a78806f00cc00d8123014a019c043808b195600dc6a98c711ade10646b0403787ce0ef401b9555091e181c325408ba90255b46478d1f137634a2043c033014a03dc00d8087011604ac0198067010e022c2cf80a501ee006c0918557017a26ec33b8d2e817b353c40688fd23962b046ae408b814a006c65780a501ee022c653855703f5022e0528ca0810f167c0338033014a006ca86955524320504061860b0c0e07cc9c49481010e27049914087992207bc63e40678066029407b801b0246019c6558087290e022c0688c6913763182045cd6b04c60b5c09f8d61042e342a043c033003602940338cab01ee048ca869219026602cc045808701a231a44de8c60810f02f468540678066029407b801b0246059403380d1010e07b463540878066006c03380d102ca167c091808b03aa31d439c8c6b136a3192033c1650066029407b801b0246004c16b826304061c9c043815b1ac61b340338d0c810f0fc42ef878504c60b5c1e9859f0aae04fc11889bb1ad21c3c0ab8a17010e3e9c140423199fe353c10bc6cd00cd080e0b28033014a03dc00d81232a1a486409980b3011602f4686859f0aae341c4dd8cfe82cb00cc05280f70036059465785571942329c0fdc7bd1965059601980a501ee006c091950d243204cc059808b195e167c2ab8ca1194e059464341ef991a26dc64541ed8b3e20343d988fd098a472c5608c6683ab31044dd8c3e82cb13142f0889f103a2174285831082b70b5c1b0940f03da18dc6b2413f85ae04961d28164817b098c16b83a506c20a540f6831110761c244018ed114f102962fa87ed01f615fc2c5817902e6080419f81d50049028e0ad8ae48073004c61c4033807200cc59240398066028c01c80a525b61f4c44f87491652267c58540a5802603dc1f6813f014a04940bd80bd0e5e171c5948af10e9248b43e3413f8026267c5754125802604fc59440a580262baa01cc0a3036e167c01983a9007203dc96d813d0fa21f543e988f9103e20ec44f84bb0e922ca40be85c707ae1a8488388950bce2b14523835f0e5e19ac2aa92e709a21ffc34e84a315fa0fac1ab82e10f9a029415886cf11962334134887104f61cec37b83128073028c01981ef02f600e496d87d111f2441c39781248073167c00980390aba2bb201cc49f00721a1a0f7c59f039e04f435083611601073e0098af283230f5c1d481b7113a227c45388f90fa6210488381cb13d22984197861c8147064405180330b3e2adc5588aab0d9a267c0fd88128323028c019816d95522adc2b78aaa824b0dbca8f40a380664664594859f233200cc0fd82df01462e4c2cf919902460fb40fd85e502f6134c44e888111f202f4397876b28ba2eb4252894e817b0db43fc40a3802600cc55683a502f6466409185e5114e2104343836500731cbc1af951e806700e407b80bd0b4a0ebc05191db02f61704019836d024a15542f2877b113d00ce051954b017a00e4019816d18de357c654856f1a6105b62d2816d03de347a0b6c5a5195605ec0b68c690d9a0644409416d8ade3582051c0bd036e00e407b80330146267c0b68d0918de357c1a98ca882db00cc2a38d0a814706dc07b81cf02da323c0518d2882db03dc096836102d904b62e39543079e0e340be95450b4a1a8449b81330aaa540c09681aa839f03dc0db81cf191e313c6988cf1058634a20e7c1b7039e342463783f31951073e078816d988632042b78d0081e322648dc84ba817b00e40198b5316c602f45bf85471762267c0b68b8c817b00cc01c8b632a8e03745d4858d173d00e601980132332027407d9003024600e42d280bd023a045426080b30bce48ac3a040bd997a336c6708cd307b61ce426287b680732dfc2a38bb08067167c01c80f700664b6c1d793a10fa21f4c47c883b113e1d2407880bd133e04de9ad8d7281e31d2407b859f026e03c48ed817b0b8217940c8c5550d2904deaa183cf02fa55141fd835f0b8e535444a872f0aaa1cac0d8812d812e181a078c4bb1906213c6224033807203dc2cf8013025a267c01980f1039e0ca2019c12316ca2eac5d0803324ca255a096c0390b3e171c10195472a96037409b85570e92229c1188841025a064442782b91715080e01c859f042e04dcaa280dd16ce080c5c4858d1715080e01c8b57175a15bc5b341f586c22e1209bcb8f16ca2d542b78baa8073167c8cc809d01f6048c0fa8203007204dc08e92db098254ea101c1f52332048c80180fb013a167c00980bd05e2080c19692db0fa620ec44f84bb12ae340a196c013186e11fc66e42f18b3e080c66a8cfb027a280a101c59f0e92227c3e99579022907d62cf82f12332048c80180fb013a004c0fa8203171e2e045d0850717550b560098b7483df34a40f7855b1a3107be2e184c50f661784647889d200623e4ab0416586c222a209bc013133e339201cc99f0246155c2698165027a07bc16a832d007213149ad8d688073353c09e84d30aae07bc1d781b7098e0e541ef880d11fa23fc3e988792aa650c43ce941517b613e423d84a10e1a1c4401c8136872b4d6c651432d827a134c2ab81b70bc2227444f87ff0fa621e4a0a84f9091232843d98d4e85ab027407d811d022a130405985e1245650520b2c4d30aae267c091801301ee02743f680fb2006057c08e84c10bc2) (q (ReplayFast.packedGroup 6 0x2862f3874911f201840dc876f0eda12a433580bd0f9a028419d82e70f9d02f6132826701d9029e2f5815f074e229c4209583144607d2050c1b906761f34172816e800f1eec3e4800680db1f4c44f815918190106050815b0066260c0978c1707ae06dc019892b074a4b6c09e85570aba1f443ea87d30fb61a8456288f903f2227c1b091070ede179c4d186c3055a0b441118c130cd612a425284a30ffe135c26a84eb09d21cec46c88db11c62384438837b102a1ec49a888bb05b602340029261040e01b4324828d04fe029c020863a814304fc01980bc806300cc00985552ab600c40508bf90b92179444f87d30232313c96d8c2e823324a42708d1f027a3302050cb930063063c01883d52ab617242aa83a5053e4b7c2f2889f0fa6218c0dc80a125b607240e582ff18e209f41c040a18062556c2aa811880631554aad85c90bca227c3e9947707aa5374030889d0372004c09183a9126e07240e58945024200d411b80a1006226446188c330c721a1c23b87cb1426299a0c7c555006602f4aad8555006604bc0c785c71812179445387db12522f220c7c55525b61f4c44f870482b700cc0098be282330f542e483a50bca0a7c44e88a706c2210451d8b8502322d9a09fc033130604bc46e8894825f00cc5a2412387aa17240098b711696167c32e83a710fa28ec14f812f113902f60098b3313062efc2e3889507ae02f40c8812324cd04be216835f05fa2da2091c42d131e2f6208cc3a50956560a052c15d038604ba045d2d510b21462019c0a5023200cc4cf8b28806700cc08c80a5165211f4091951d00260b642ed817d26021cbc045883308060f5c88388fd11f2472c3ad8481098a2b4c5778ab5036e4b94181863e811700cc08c80a5165211f4091951d00260b642ed817d26021cbc2b384db0a9610e42e3954501ba550c8cc83cf01161db447e890123961e7c3ad8481097a1b3425c8ade824700cc08c80a51652159c26d81230a82063a091c5db02fa4c040e0856709b6152c2dc874d265a1a143a18627090602b4aa24119814a2b64019811903ae0e147038383029e54944e394e1014a073c09f815b02be05ec0918b0105c60d84960415b881a079a09fc0a5023200cca7089c70bbe1e14a92929503ae0e1470383830a3e1554267924d027e05ecaa38f2f0bde4bbc02795370b862c6c4b59275162904fe2ef87850a3e1d1458087392a6e467a09bc1eb05c60d844fc4123960a263479b8af6823304640529536823304640528ad88233170c08c85a5014a44dc58d4119814a2ae2079c5a515de2bac05f953b140d03461d683d7060e23bc1b240c18ab62c4a05ec3d3083502960198067057e029405e80c101a203cc07b81ed19f631145c08caf036e0f7c0ea40f3a0063432068c0c1017a02940198067057e0344aa3856102f6048c07983d7028a04a40128097065606ac1af85551279034667d8c45241e2e02060c0bd014a00cc2e180d1018204dc09f815b2a8e15840bd811901e605140948025012e06ac2aa893524ea31520adcc4929c61ab405f88eb11e623e443089a71af631fa09fc033017a293c67f41378182034405e8033026e04fc5278c488183029406880bd00660afc060815b057e2e4c08c81fc81a302f4052900301a233fc62494e30d5a02fc47988611af6341a068d003017a00cc15f8b84817b00cc03382bf01a207bc07b80bd195d07be06880a50066019c07d809d022a02cc63a8d590b1e358a0b2c4772895034605285a30ea600cc15f85c302ca03dc17183b107b6226447e890123961e7c09681b70f3607bc4ac94e301a231aa0f7cca104c631920eac263052d05962e180a50b4600cc15f85f501f602742c4857f113223f448187d32396218c0b283b723be1c2408a811d016613040e685e1026627320b2c89902b723f48e5812d974a538c5ab40a58066019c052812d02b607540b281ed82320a4a0ead00302cb343c9ad8cf282b700cc15f8067025a1e3405280130f263434aa3856102f6048c07983d7028a04a40128097065606ac1af8555053d04b605280330b8604b40ad85a503aa0594aa3856102f6046407981450252009404b81ab0aaa26ca0ead00302cb33d49ad8d1282b704b40528033057e05940ad954702322e2c06e8b4d05722d720b2d00302b72e1c9ad8b76825b170c0528033018204b409b813f02af2764616413f80ce2154527862a826f3194650826305ae08c2096d00308163122060c033057e04b45ab8b6701822e12096d00317090466aa3856102f60db4079814512c20caa052c03300ce0afc2a380a5023204dc69a41198066019c0098ce5023231d2052c013025a2dcc5dc80a526b62e3a052c0a516c904b65078bb680cf159c03341198b4a06dc1ed85c706c204b41f98f79121e06440598c9f0bce03ec04e811881a31b344dd84c50b860de205ecbb71ac631d40db8352814b2edc0db83f318e9019e26d829c806f538c6384033806600dc5924033806e019c07b8033010d022e5918ae70b1a2c72019c033006e0c54aa28b2900ce155c2e3859f15ca2c6c4dd8b2080cf00dc8cc8b2900ce155c0458b2d16361ef4590408b80262b345788aef087e2bd2033c033006e466459484d30aae171c2cf81f100ce21dc43c88f9113e18d42f0408796422b941ad8b2c80cf0fb4a8685bd2aaa48641e581330282) (ReplayFast.packedGroup 6 0x360c113413199c6049c667412f800e543490c80b3026653840728033182e300c093c5a10992107c2ae8127113e17842bc85770aa1049e42e88790af503960138007022e004c07285df0e4e33646a988d50e1e357208bc14f1b024d2c027885e81cb2c6c003950d24320cf4048814102665384aaa811707aa17241e580130b7a0e9c5048cd901ca0d7c411829e81cb2824072882313da3282072c989023a130426c85e90e12227444f881d0622039208bc033181902861ea94e3014223d42aa8863088103ce0978c20806f0f441fc40278b8e009c594808501e61aa458d402780660e9c0038037029e53849a5813f07aa009c08b8d590d5a02842aa8092822f53846b940278066001ca70814f269604fc2e394d307aa053c013811729c6028447a85552565045e0a7934b0192075c1c3838329c2151c0a28d13196603441008989262d009ea7083a71aba009c69e40a1a9c61ab44758dbb238e0d7c4b14037800e00cc1d380130bbe049c01b80a10f0a1c9c87e868f1ae502863ca80070b8e543490c833d01220d240ab4037802600cc00381270bbe04c43c281170aae02846a98d6f11d600da08bc5df022d04c600988230066001c09385c72a1a486419e8091074e04c40abc3d50bbe537414f815f06be15b40d841278b8e0e9c3fd95590bca229c09388412a1a4864427833d1836151c343836517d62f5c397835f287905161ea83a7109e28ec0508838827f02cc6108c0d025f538c35688f310c235ec6094127913e472c61094e314e61fdc5ee412186de264a051c01315e612ec5809331014503ce1d3889d114e210442788f92b060d7c4e282fd15c902e6885874880db131c32d4007806601b405c813f0b4a001c06e83e1126a20c205ccb9300db02e4003806d0b9203741ea81e3238e20e43f287df0b4a5284079895f18c903ce1ea83a907fa56142d287d32aee46bc0db8013125209f407982ff070103ce66884c7199501b605c8031006601b405f8c0c81a305d40a240b9800e04bc2e480dd07aa078c8e38839017203445a4862d16a103464278b66817303745ab85c907aa078c3f28903238e20e400983a716ea12ec5c294f90d860e5a05ac09d2abd002e47e87df113e01042f24007800e002c20185c7156216942f3889f0fa61392005c007164200cc00380b501721724068866500162b62068c013159a2bbc26280f2817324ac2d28013157e2af449c80d0816b2a9c1ea80132b6205b44ce8ab7156a1714262887d1156263c557408580662b22005c5a501a1001e09080b5010a171c00384e70172002c62a40b9810a34ba005c3b307c216940dc89350bce20c43db88ab113a227c07380e1095e471c0fc87d32aa64a0cad186fb0a5e049c05c800a827f2f045f789290fa6227c2e28bf082730f7c4b240278ab6009a090c085172502d60198bf9010b0214019813f024202d409c85c506fa329a05ac3a90b4a055c4a08c9d18be02d44f64157802610b4618856f19a104860908bad0b420af45b3413f827e055c0368139017e17145e3415797a2301c2b78bc4827f2cec3cc8b308273227c3e9892902ad048e64b862d1a75048610f8b5e823330344bf89730b89039617e8cfe80db03945a2806d2aed029e5ee85c517bd021604280a70b4a004c08c8121024631742aa855b18ea319463584c90b8a282c44e86c313e22532091c5a507aa17242f294dd03ee057c5118c4882430f5409081231a7a243c16091ce824716942e4855b024624a4264953a82470ea41568d590246209c67f4121875216941ea85c90372179496f8937113e1f4c8d788ef2aed04660098c3919b202fc160842b197d029e04288c716ae0b542e48ba5014e179c2e286b4810b00cc0728085025d03462f3889f114e210406840859256004c04285e7182613142638bfc810b227c45387d3108204645e6892901a202145fe40d18fa655dc8d781b701a104665df892917b903a643e85e681cb16942d08b3a806300cc5e64007800e00c469940bd87ba03a426388308063001c05e80db0062004c2e48cc725b61f443e991c711f2227c2f382831a5d02f60198bf88143471c47c80418a124a0a018cb93000f00c402080bd014200e463883a90b4a0f542e492db027a1f443e987f1158a471c47c8187113e17ac0f1876f0bce1d2416d80610952001c40840a1817a04840508119016a32ac09f8d530582342a05ac13f075216941ea85c90372213c16b87f110722b140e591c711f207e409c8135016a17ac0f1876d0a5203943c7933a827f06e41f98123875212ec0c3883881430ea42d283d50b924b6c09e87d10fa62b148e3889f05ae17ac05081e2824302f42d283d50b92004c09089fb046e334c50388550fa21f4c216889f0bce247c1608cbc8243004c08c855d0aae0484091885513e62612091c42d199602fc16085c5085632ea090c3a90b4a0f542e481b9113a227c0c891c703f21f4c2f5842103c504661d485a507aa172449b94dd0bca0d7c0af889f0fa60724099820c817b2d5c16a80bd173e046445380a71082213c5b141198b8a2ea2053c89d238e029a05ec0bd01db213c41c91c724f22eb205ec2d5017a471c41c889d09762d9c1d380ec817b0b541d380bd1072227425d8b6701db556c2e485e501da17145d640edab56209c5bd40bd96ce17ac2e483d503c60b541d3955b014e))))) (q (q (q (ReplayFast.packedGroup 6 0x1304921895300c2196c6b08d530f8232aa030c0b10b920014061809d019a045406e811f09820f1c0e9813313aa167492194a312a601846b480e90aba49bc44e889f10ca21e405d87b3194502ee2ae841f017612e449884f9082e18f4336869b0df21abc54f866281d335542c68cac81630014061809d019a045406e8953016203a45ff8bcf0b1a2ff2074c00501860274066811501ba047c26092432946254c44880b1184246d4074865b182d03a65ee8bdf0b1a10b206cc3df1481030e5cd8ba501d2171c06c800528fe13242d08b93000a256c04e83d7168a2e14a5080c3115603745de86c3145a2b8435f82d1265e09144fb40d981b203a65cd80e9174903beaa5817b149e15b434a40e981d2001451b8bad0b421a345b340e991be019cace40e586d2082206ccb67175a1f045a240c9a6061232061c3ab01d102ee264926f083e1a7a053c4c91285011e1b48046814716a414340a18a3e270201bc3a5006d023e0a6808e813f0dd41b140938aaa0c72039c1c3055d018613c807280b30bec0cb403b85f602ea01cc5d10c4900863a78020806700ec1144007946e03da002c073000a00cc00389c70142024c02c8c65013e31742e484c90bce227444f91c711f21f4c8e5803916ae26e47aa83e111562b4494188c3026a018406c409f80e6028463c409382322cba039c09300e6040c03980a11659024e0398005000e271c55c4085813e41ba039c0730b92001404285a506ee027405184c12a5a029c971408581860eb4002809d06ee01cc00389c7010a155407781b303622edc0a981830fd22e140498b67058a2eb2049d45907ca0c02042c005000e271c04280c3075a024a042c00528b21dfc042409381262e92061c005000e271c16a40a781660374ad187d10fa6471c44f81df0bca057c70740a38b4a17242f3889f0fa61384ad18133016606a43d18114810b001c4e38bbc80e7001401980a1000e271c5a28c0d017e03ca003c00718e2001c3f08007010a028c00985c9187231e4632895f00e5028e0428007000a4a846328c2d0f8231aa042c033179a001e0038b25000a02140508013000e2bcc5158086810b02840098007010a2bcc56088f50f4222f2042caf5116a2aea036c06d20320a34809406da22a418489e405b82ee060c17c400780da001402d94ff077a001c019801319c6282460b80a107c206e41d68d6f1a16538c17188eb0f9a098c042406d800e15740028a090b8e4fe46a6853f1a81016e00388df00b602846b7920f1411016e05080070026157466788c51735009e5a08557167d001e003805b075a009c2e480931a7a354c0368d4e81271ab40494007804e17240508005000e521c1de8d5d2a0232cc4dd8d6880b702840098ce90026336421f8cde804f02840198c2112f63032003c00501422ed41bb80a7000e0f8c9d5838500b5001e05385c9013a00141bb80a1176a009c00380a30bca04ec44f815f0fa6579c0d440a38142029c0138007075a17245da872d0eb223d443185e109824b8c06e83ad0e5a1d64478881f11d6471c0dc8b85014625541ec82e30e6e1ccc48987cd02ce058419a826504ce08141874027804e029e050803300262f8c0198b451842305c2e38ac100e623d426087a1063e54b202dc5c900b5028e39685990eb1009e0098b75004e3362050d3f900090216a808caa806326a460d40278b92168405f8a14800f17245da8bbd1ade54f496d4005800a315400380051615001e0028007004e00c40a7934b0192217c4684031804e0014a444027800e00c40a7934b0192217c0198005000e00c4a708d251a4e009a018c007000a00ccab68031014202142e480a2810b2fec0428bec804f009c051c5e5113e472ca718d38814300c400280072a1a486409980b31a66049c68d408d8ca61c92042d4e311e6218447a88630d5a04c42649275106e1724059952517e500c60028d24804f170c2e48bf4800b009c0028ad8804f009c00280070062319401c8085022e16842e487e10bca227c8e58c79158231c2042c5a10b92021441f886312be179a042c039002630ec25d9583189231d463c835f017231c404e81468063001c01383d50b92001400982cb29c2543490c833d012231942d08031074a1f8414f835f06c212146244031800a00e2013c031000b021407285a1004e00140098af3011a20fc431878a811b0e9cac184bb06be2c040c180a32a6e0aca042c0050109018e0c191e0800b03940138007002604bc00285c907aa018c05394e301421a2c47584c1238e078c06e808d0239029e2d083a707aa172405380c32b0620e441f91c710c6078c2f380dd09824b8a061c09d074e0d7c1b081b11a261554a3b92df01ba0b5c5118cb2814f057c0c188af06c2344a031c5c900c633a2046c11b01220cf2031c0a100c61a2c0a0814b085a13044c492e2800b04bc00380e5004e147c0198013014e3084a7188f511ee218c42085c5097605140618727013a303c3f9813f20c63ef404687ad000905160c18be68187053c2b384db03ae4d2c0d681ab070a030c04881a0827f132442840a797ca538c47a8863014d04c626485a1083e1fbc2bc8494825f001c07285a1074e004c16594e12a1a486409980b3067a04bc098813f028a13242628d3e828b17242f388a7108212ec6c18d0a827f049c09f9583107e218c2e28d40827f) (ReplayFast.packedGroup 6 0x4662d185e5113a23e444c8b8481ff030400389510776181443540f381e603fc00385a501822c2c1eb8119093d00d60038b0b07ae00d459640ff81ee001c2e380b9018203fc1eb8bbd2a3a24f408cc68724ce0d7c4be40f781ee001c06d811910d6227447c89c48233001c00280090e8a036c05c8521002903de003800501ee0f5c05c80c1000e231c9fa9266821f02e455c41038d7e47c428d818c81ff02e45c940f781824a8458540f3800e0304514800481cf151c5f540d184d60fa4337818d017b09ac1f4866f242608ec07f81bb054502e603080b901b6030400380050eba06fc5648af31e3e12fc58040b9817a030400380050eba036c56483c71e3e2c041f480b90b7650a406880c703b608e478340b9800e2c9405c8b2c817b001c00080bd01824a843a681bf000e001406d80e7113a03ccabf8af281e7001c3a493b11632225458440e7818223e407391ed15e502f603080bc81d34a8406040bd817a036c17d8007164a1d2444e88f9079616f40df80c1000a251c35b826b15c255240738215140a00a2073c0071389036e003800500022542060c00700022b940608007000a0eec000895127560b7a060c0c1000e000458d85631641030600380011615009e003802713862cd205ec0070179002e2e480070015011e003801312a22c040b580c129b900be1e08369005e011c17693a51eda286a05ed243000902ee9068b8480c3001c0004059a42a519a003c059000e289202cc059254202f202cc0070bbe02f402c8a35077e001c3b9899f080a1e945948a6d096e005202cc00715ca2b244848b1a800f1dcca2c8779000e177c1ff80bb198e543c5c980590ee6043c4ca83250b8e223c6998d2f0766168405f81cb0fae21843ed81b700c102ee19285df07fe1dcc2e380bb1726036c5fc80e70b7244844ca94f50fa2471c56880dd1a5e15d46dc8c950d4a1d943af8383070e1c6c38a856481cf171c05d8b93064a34cc3fe8d1a81b7171c05d8b93000e0c9469a817d0bb6019c8cc8d2f03d234cc64a80dd25b61b3438387d081770c942ef83ff0ee65394a7092190d4a12646994061817601843a340bb8b4a1a8a048c3852b4100ee2698a11083e147443340078ee651643bc877310fe036c192888f0122556c17d85c30a3e52045c980e7132a043c003803b1a5e02ec5fc40e7864a24a43e9889f0bc5036e3bc877310fe036c2dc9121132a02445c985c30a3e234468d83250b4a25a2070d24d0fd601ec0f340db81222e4c0db8d3309a6147ca40832501b621fc2e18d1b01c2265405b8cc681c334cc68d841f0ee61d8438484f710ee27ac69740c383e607a205bc13d083e577ca2f40b19a0e49e464340918ee602f4a7289b10a3e177c048935b0d6602c2048c09103ba02f43b994e50d6602dc4d840918ef22fe405e950d02825554303877329c2486419e80912a1e26c41e5843729ca147c2ef9549023a15b42218d1b0dca123205ec7730bbe51641ff40bb8b421f7205bc51f0bbe02c62ee94e12a1e194c2de81bf0e521c042418017003e123a053d1cb0fa60edc4e981cd0d4a02cc9df406189d2223201cc41d0a2900d61d7889f2726229a000c061000a00d401c8a3700024a8460193091a99000601a80390002001451b82ad00c2171c6018d1b1a9a0ea40588cf9030e029a058c005146e300c2e380611d3e029e2088d3c800300d40028039146e018441780010166300c68d8cf9085634f201cc0350072300c64d862d1a8100e60028039006a02c406e8c9b1a82163469e4039806a00e4053812319361f046a040a797da2ffc5e7856317f900e601a8039193635042b18d3c807301842d285c7126a322468b87b311a2019ca444035800a00e4a3f8005007228dc8da80610b4a029c44e889f0fa6217405b80350176001413582ad00c205c474f8383241a34e468983a9030d02ee6108e6f17c500d64538841113e22740028a37236a01842d287d32b5a04d43a0803525b60ebc47c91c7000a28dc13581b7017605c41f08ad129f24a0c461838303f248346b484af01ce03843ff86610a5e1bec0de40bb97f21da461040b78b4a1af441780b30e8255dc6638d2f24fa349424b8d32814f029c2f340398072001400380610b4a02dc05d95b3085a04e46098cdf1a0e3c7c02c40bba36a10b42d2813907be353c6978d6919be132434485e6816f00e4216800500c2169409c823519bd00e60308005017646d406180e92b6600e42d28c0d194202f46a74039875e169426485e7113a227c8e388f910ca1f4c8e581c9026a00e46098d07194e53e415d8ad0807311dc406803917ae321c65989dd2506230c0b380b681d303a48da83af0b4a13242f3889d113e229c47c884113560f5c1fd92e5184232cc3e08d68818702ec00280610d7a0c5c06180e9981a108c65040c3800a0f248da83af0b4a06dc26485e7113a227c45388f90fa621040e581c901660a9c13089ab07ae0fec17f87cc817700148b180610b4a177c07780bb194204e46a740bb8b4a13242e385e7113a229c47c8841135612ec6838139190d02c61dd83e708024e240bc8173033620d2030c00501860274066811f098227542ce80b112a6045406e883107ba326c05885c9000a030c04e80cd023e13044ea859d2486254c4488061085a337c671855d0f65018605885c9000a030c04e80cd023e)) (q (ReplayFast.packedGroup 6 0x31c46328b570b4e4b6c3e88c75061631aa049c5d51bb5020603580211652004c2db80812a8a0364aa14081802616dc0108b290ad2028c04984db0101024e0098021165215a42eb85b70bfa5424373809300d618bc3938b2d10e62c4c56c8b251636107c35691768147004c0108b290ad2175c2db85fd2a1201ac05181170dd21b846fc810707060e1c16793030c5e123458940a38026008459485690bae16dc2fe95090dd2024c0098021165215a42eb85b70bfa1dcca8481170c5e1b8405c8b1301920b42049c0211652004c2eb856906b901a6000872700d1020648e885e80f70a44049807b140211948b4407b88e2560203ac0011a9501be0c081a300ea46c42c0855280d70f1c0108b29037e004c2b485d70b6e01ac0eb85fd236206043b98133018209ac040807b00de0dfc2a7854b06be164c1a183910c2a19e47b2848d0efa028a040c0c10026008459485d70b6e15a42fe806b03025424370823d017a0b440408390814733e46678d4d01463512060c0211652004c1e381d70b6e175c2b485fd0ee6030405cc0b915e50306a5a801280d30ce487e40598002324c4128bf68073000468840218042544c009402180422bca017c5d90ba5008601780210ee64d7c0108773002600bc28f80390e8a0164060875d0bb20fb40f5839b2122144403480e10332130445980b301ce1ddc6898d691a9a0d8439c843b2289039e69c8d2f18aa3494311816481832c2c3bb8c210182344a02cc01300421dcc01c802f0cbe5384a8692191362539409980b30e121a9458580e717d6305c6098c0300b20c42073cb2516362c4c59084d30b4e274201cc02f002600843b9803901ca147c1a080e70eee03a2078c43b219103a66978d1b087603a2073c36f291a16dc2b592432a4a474c32280e681d31c9c31190c881cb147c69c8d6906de0d046a6843b213e428201cc3e90b6e06fc1e594e11362539432987290cde09ac3224021805e28ac009802f00422c2c0728b01159217641f681368043004ca468ac90b9e06e4009802f07d2008459685b701d2053c2b592432a4a2b640598b1b1642538c2d686ad08ee23ac47987ff10c2134401c849c81d300bc00983e900422cb42e781b9164a222c26985a911d61ffc58d84771641039e95b8796817b06fc1e391b7018e02f2010c5b7037e0f2ca7094b50efa191401089b109fa5392072ca3d1601036e38785a9010d030e0008c7681830d8410740bb845a4d32050c001183900be0099513005e2bca043cf370eb101e60008ce6805f01e4009802f291a184a03cc087014201e401780c1002652343bb80bb029e221406d40878142021c06040a18a3e00bc0608013291a082c03c875305f61d1405080c30176053c393862319e2313c6948fa50585030e01780130416030403c85b70bb202ec06187732122066499981eb01b30e0c6fc40c3958226bc47540bb8b6e176445986c1236101e601780c1002616dc105948d0bb21d4c17d83c700d6490c34891b1002e05e4061807900f602ec06c40db824a342a043c7530eee021a06cc51f0e8a1c9c31180a12252419c8c88527235606944f383312299030601780130bb216dc59683cb2a1a52d41ae8df90f5101ce47c88c30e6253e436586c7238e134c2e781b901b20adc172891302d214a4207402f959201cc0178ae50eee03049218ad90a722c82060c02f00e602ee3bb87530173021c5924073959200bc58589c700e60ef43c187a50a3e1d1417d87530e4e12dc05c8ae3163e079457f40b9820e1c3c02e904a80e7002c000851f29fe1dc2030c0011961012e00092ae808f16a43878489091611d431840358b521c3c43c91cb112613fc2438630805f2b9459680130b6e00bc17d81bf0efa52d4a7092191362539405980ab0ca61a9439487010b822c6c5908b2515b2134ca918809159206e43a3402f96164fe43c48006804f00046b6401380022caa005c0011a6d00260008d2c800f00046ba400595821c3c4f24001800e030405c800500260f04135800101b6170c00581c107da37c410e818d24260b4c03c8e2d01fa1a9435e951d001203fc01380b31d0e55dc419953a804f09ac1e0804b139500260038005002603049e5800104d6002400583ed004e03cc06d4027878237240bd83690be2395c7a2400b800a036c003801301820f040138035001600bc90688fd135100be07b800b800e001400980c1017200d401385a301b60f0478f80bb0015009e06d8027005e039c01ac007000a004c06093cb0bbe3b94072402f8b4a00140038001002603041f08047097e0e7c0724027800e001400980010012036c06093cb017200d45a38b37005e55fc1eb8983004d00d6003800501b63c7c00980c1000202e42be84bf170900be3a68073005d0016003800115e6001c000803500c2030400380050776043c06d8b2d241a23f444c8007000a0eec9d58b00806b043c0308007163600d43c5406181d2001c00080610206036c00380f11601040e0308007000a036c00480f3814215ca030c06101e6036c00380050182040c9d840ff80c2043a079c06101e503de05c8b4481e703dc0798007000a036c08c886b113a23e444c811b01fe2c0a08dc00701b60464435889d11f2226444f811b25ca127c67a411b800e036c08c886b113a23e444c8d128233036c2e180070172046406d80b90bfd) (q (ReplayFast.packedGroup 6 0x1340c683e905ea0e2433783bb054a015c07e80f500461b0c11693c1121a4b4c12e844b02be06540ce9253011602dc3708b1316520344074877701c903460688ead09e503468d1917108a2462205bc057149603f41f491f1005601340c6822d05ea4b4c13591f7110e02dc43683890cde0eec15280f5004609740ca93c1033a022c22586f30ee641540684023845a0fa412786dd0dbe0944011890d286a494c0698b131fe218041ff40d380022ca458980d310e615ac0448d5a81a703c4590405780560a9410991f1009a063417a8a4b045a034c12786df04a24b4c08f805681a700ac152821323e201340c682f5149608b41b792d304ba027402b40d1a772067a02bc18523f9013635d93e28057292c054804d037e0f1c015805701a1033e054810d2719013602683851496256c9f58712809b292c05491f104d60fa401582a300ae01340c680d305ee2622015c6a50d7600ac06840c98b6e479404040c189f2492427b40b78e9e1d4401440b187064ef2051c377003202540c087f50352159c0ae408780021dc2041c001177501ce035802106ea1eac0a68b2905de53dc34880c7019e1fa404a81a8808f01ac3d582ef100d0106002800a806303740494005800200140188bbb000208941ff8035800208946ba920f1ab500c60028031176e00d46b984cd29661df42b58d631ad6351c0418d58806b1ddc30640318062042400280310082516c01a4041a91a3bfc6748cbf14323362018c0050062010402380870b9e1334a59877d0aaa15ac1a080a300e60ba42a380b7016101ce6a78d6100e6350205bc5470182354c05b8d3c8183173c49489f50fa20c3468540b1a1b6433485e844d19f20b0469e40a3836e337c67190b719b1011e00280310082011c043cbe30b9a52cc2b58c13182e27d4606404787ae00140188041099a028c49487d1238e3774021c0dd25c501065a2804316ce1334a59877d0ad62eb41a08bb3173610ec5d282e90081010e16b826303721734a59856b175a2ecc40284d3174a203c3a34031800a010c0588087074e13340188c21182617343bb80470ad616cc37a8589181a16c405f94e30d5a11dc47988f510c21e8424e9473039900c626680310ee618041a0856b0eee35bc6b48d4d016f04f421d904f213e06948504031899a00c406482c11ab900c61ea80308163021c05b80b11842305c05ec777274102c605e8777016102f607380e0816f13341eb856b0b661bd430085890ee602dc06d8c20816f00c4058ccb3000635a2051cca10006353a043c1b717c63bfc67483d50b9e16c425991c711f2377494188c329f214bc66f84af0ffd010e0028b4516ea2ef43bb80bd010e2d9c1f483a7099a2eb40dc85cd04f22e9409686ad08ee16b44759161238e23e43ff86c3118620f429789330085021e3bb80ec81070ba448a40738b5e134c05b4041883e28ba01dc4f105560052018d52d25c602cc06e852d263e3772002c001014600143c283ff1ae231dc0188c1d146e32c46b38d5b101a1b34480879f1422352a018c0011ae2352c6b3862d087632c41a090cc800b028c0028eff16ea339467481b70b9a16c42668cd900622f8ca4685d928b632fc37a8c7b19be19446714031899a16c40db8ce507ae00c467184d319ca173466f84770c5a2f0c3da8c7b0fce23f40f194f90506296c06e86c30a1e206a018c5b10ad616cc37a858919be1a4c47e803a800b0f5c051800518ea2d5c63c84cd0b621ddc0188bcd27424e5c638856b0b661bd42c48c6b0d2600ee3ef82830082433a018c777291a1764a2d8c490dea0362002c3d7099a00ec0028c1b176e35646b985d50b5e1ddc9d093971ad653e46a3856b0b661bd42c48d630d2618b426187df195e078c1a084b4800b00ec26680050ad616cc37a86010b121dcc0188b45018202f2018c5cd07ae01cc2d8808300624e5c34988c306821f7c0f08041055500c60398c13181a11dc06085b1036e17341d2874500622fac47e836105c61ce404387d323961ed496087090a46145c8cd81331dea0732041c5b101b6020c34987df018202c206dc5b1074a304c5eb880d11fa1f4c8e591df0e12145c50e952c80e7030406440058076133439380050ee61ddc30082e9177a35746b78819027a41340d2908a800b1734002807317662d145d28bbd175a16a42698ac10372530a039c073274235146b08d53068217b2039c95b019100162e683a501b603cc4aa8bb3168a2e945b38bbd0b521c3c2698ac1037223ac47887ff10f611e4039913b0182155400240f381e60382023c5b1036e305c606813d09a62b0447588f50ffe1e84023941481e716c40db85cd01ce305c6098c0d09a6530c56040e7a742262c65540e1874a308465988211add036e06d80bd1689036e06480d92742342a064cc210106344a01dc4cd146e176437a80351ad635cc6578777025500d626685d90dea523401d948d074a00d45d98b8501b62ef201dc777019100d60db85cd291a00ec95e859d01c203646438cff1a16341c406813d09a600d447e40e18b9a35746898cb31ad219446b7403b8aaa03242d880d9190e33fc67c8d0b1a0e1b3409e803a81b30d8417192d7195635146b089791aa503266ae8d13196635a44bc8d4c818354b40bf8694817b2e140fa8c34817302740d840a380020894a5a8109296615ac61c8bcd0372) (ReplayFast.packedGroup 6 0x175c09e84a7026904ce2eb81332949000e2348002830f11ac001418588ce000a0bfc465000505f6231800282f71564001417988ba000a0bbc45b000505d622c800282e7115c001417188aa000a0b7c453000505b6228800282d3113c0014167889a000a0b1c4730005057e238800282b311b400141358ad204d20abcdc5010104b60b1812c811f5094047414d8e9a055a023c953008d051e2d88284827f4c4cad7807a826716cc02f84db239a1a1428a924b001a52e2097c461000504ae97f84db122d03563b280d50ebd00ee01d8828821715ac93141098bae0562056c075286a1bc2055c0ab090602b408a4105a0aa000a00fc3330005006600f8019021501ee03d800281f7059c2da801281d710ec00140dd896e2ca2063c8b1018e403c1459024818f0a24146911281632cb43bb8b0a8153443c00340a7827e000a051c12b086901f6507945b01f6551c043407581d6000a032c48d0005001620f800380ea01946a685b5162613343be94db00ea01946a6877d1626028c68d8d4700063514447822b0009000e2698d3d0b4e01d40328d4d0efa2c4c26680a9180617540dc80a31a36000c86d8d4108ee1d1c3da87e711fa0a0a032c0a718ba02a460180a31a3634f41eb807d00c9029e6a080a31a3601d40548c03000618b464d80a7296a3532053c0a31a36000c58980a9180601d4a588b9b016209ac9068383078205c405340b191fa1f7c41d94f911862b4494189e90d86037419a923b07d233e2054cb130146346c00183d700ea516c64d8d3d021235341d587c518ba52c45cd8d410ba21b344068ebb11fa4e5c1af88bf199d029e41c8787199d028e3c48074800701d40af80a700ea057ca5a8c5d0146326c0018d40814701d40af80a3014f300c0848b12814701d40af94b518ba16d43b980a30fa221dc58984cd1a7a24a45cd89b1045654343848d45026652cca6d85a70aaa47cc6a340a39626471c941815f00ea200497e85d7020901f63bb835f29c61f1450688eb19f20bf464d4077a81a569a02dc07d068e0924051824702ee029c08f811d040201dc9d780a9004a013c03d837706ea01d4a8485d7027a16142c385b5047e1bb49f383cd058e0b2402d83a0814f028c1a3835f014e1a9405880132a1218042da877306ee031a058c0b10145029e05180a70163038c00940a78146091c124834700fa0d7c00995090bae1bd409e86010b6a08fc3b9824106ee0dd437686c3275e029c6de82d90161029e1c383a307060d7c09782d306ee0dd436180a72a1218042da877301632c8433880b0825f491434186ec818f2c045858ab9165a0f6c8fd40bb8866572c21840b195ee2c245868ab10e062baa053c11d0025028e28780a3068e1d14265801481470924123813e80df0fa405d4051845a256c01f809d045e0dbcaaf804104aa1a640a3822100a23ada035c0010f0900b6016801280970184316808a805b0274025837100d6012c8e080071e1e4f2c1b994590dc61ba4058811d018a00b40d4813312361dcc03080830116029c493404bab6601aca2c877307760ddc90392b107ce027403780071236020c0508213018e1b8c37480b1023a0314085802d014606a40258133014e05a2063c3bb28b256cc1bb92b1240e0e3c1f3809d125e48d406386e1056a018404580750d9a04ba063c11f023a0314559406f86ee481c1c783bb05460274a2c86e304bd01ae1bb806b013a033408f94590dce4efa035c673138e0eec03580212a1e0534a7b83731652031c9e687e9004a19d40d487bf00dd052e4cf8086828b15a40d540e187560ed4070400782a6001a057c0af074104b61b4812c82831a04223413f827e05140a0814b1fb1022604489a118c905ae30c95e282d323f446141618eb616b408c403fa88a0dac116816128420f94200937f268e0e1c3cb94ed01ea19fc36e8257007e08840c4934882cf16d4000416186d605820b2d4e3023105861f492b1070a08b41aa415f8eee35320adc6970c05056694d85fc82af0ffc01e41538002004a032c3a70eee01941fd406987fe01a20a7d26d086201240d7414b828a115c7f64145827e050423684551fb50506238846f059904fe18c94e708e611748bf413d8b024f1209cd2e9086903ae09c8757139203aa09dc655263504e63ab813908ca11347ed41399f9a11648a9411b823603441ee80f2826f160c9b4413591125422098ca130a6d04be19b812f08be114c8b9412fa31611ac8aa408fa4b2232201ac0130002256c06183ff006a020c009800106be023c04e814700d31e14034412d85da00840a683c3108a543c59493a51c4e060c1ac8243035104ae32786550de5049e08d812307f500060008224824b000419c412380024dd208dc0011bfd04660008d5a821f00045c1410d800233f2081c0011aad03fe0008c0a81fb00045f440f780022f82079c00117ed03c60008d2281db000466b40e98002311a073c001179503960008c6281c3000462940db80022e4206cc0011745034e0008d0481a3000464940b780023042045c0011acd015e0008c1e80570f842ea850d11fa1f7c46181e10e5e27ba011c22d07d200ac1c4826b23e201340c6866f00460a6c36b836f04ad008e525805723e20fa4015804d031a03d41c4826b0cde0eec04591f7054a0934011943524a6228c589408b949647c4015826b23ee)))) (q (q (ReplayFast.packedGroup 6 0x642013c12d293604b41b48183123215a4a8486e9029e07e2012c1830ad20da448c854f03220c6c2b4873f0e7a0da417681830156277c096802502aa04ca012c305004e0094ac7864d04ad00962b493cd043200a40d885690bae0254a8481bb004a1b9c1ce40aba79a0bb41828233004a07141a787730e7a175c1b4803d025a0d34057827509b6150c0ad807703f1009e3be8026813f013c08f407d854a2b6203cc5b5293501be2b4819080b352d442640578fc640ea028cae50ae22c82023c789006f002426740278b6a037a00cc4d302f604c2004c4cd001200041ff8a55001313340038051099a01bc00c8027001203c420c80d0804f006426680610f8a016200cc4cd00de0064023800700fa009c00084c1006e015c07280f1021a051c06c884501da045c51e810280af13340238007004e0064260809f01a603a403c86ad29c6043ca278056813f1334023800709820064000802700de01f401b809f0106030ca71814711e6218406d409f899a006406184cd004e001c35694e311e6218404580578b76133400385ad098211dca5f849b083a02cc9a581d902920e0c1c3811505a61b6c0b6403781c203f407980ff00ae039c05b85ad01061ab4a718477108a23c447988f701ee207c430884106c20b8c24d803701660a249e4934a80df009c4e38059099a006426080830186001c2d694e311e6218405f84770115015e2d7805701ce01bc05b40798b5e001c06980e900df11dca264059899a0462013c4cd0232133404584cd0032030c26680070b5a130435694e311e62184a5f8005004d014626680190185011e2668051030602d436f806e80370f841eb80f28033133401680190dbe1b842668001013a011c04f825924a6006c06683c7285204543938125286a0ffc102401b899a027400c86df008e09741b78007013e01e4266809d00321b7c023825924a61b8400083ff0036159c0d04047a606027400c86df0dc21b6c266800107fe016405580470ace01940319253054a032c062932f0fd2248c2a7404780020ffc3419303013a023c07a8eb30daa185c13787230cd2011a07ac0010046050c03c80068157133400083ff00b2027400c86df041a006e266801b0081016604e80190dc203341e3942900b1006604e8207003209e426680ab013a081c26680010f0a0ffc00c835f01ea07ac004816f0d9a03440118143024503d620a9253265e4e3c12f40ab80021e141ff81dd213a43e48668fc10e96378445690ee80b3023c266800111221c9c023c1250409006e04e837502aa0fdc37288e880331334000930303e2044400c825d27da0b44030810108120ffa00cc20706be044498184cd0002046400c83c11bea08441b386e527da56bc9fb82a51b7a001c4238f9f016603342d6811b01060ffc7bc805880330dbc10384cd00360064030401b800e4c0c000804704d6484c168834101ea03e403c8383064e04a42b382b50436146200cc4cd029a04440f8930300020ab40e193ed064e0bac14786eb04b2188430f80ab0426006403385db0036181c2df88a080330fbc00c8298822307c42668111022605041dd82a1081105060a093030002070c03041f183e2081e266802c83e3133403540ef81de004a0f5c1eb07ea07c20f5c1eb041e081c845420fa256427c89a420d811e15b4032420b86be257203cc08300f2002c013889b0071080e101817502fe3eda0b6c6df26f642d4874816d218905be8bc918f02de3fe20fec1fd215d079e0f39166841348949b9420782de3eba102c2051ff5077e0ef800302f242b2102d17b02de464a101c20322ba3f240bc914e8407080c001816f22f9080e7eb81691fc908063b985f7089107f67da816f217d05d67d88175215907ee0bf8fba83f305cc2fc819683df09cc28281db8c2a165c00b924a82fb437c7dd8163000605e487490b506a243120afc1ef02be3ec40be8fb882bf057c859817f03b507de7418e75000607820fac1f502ce05d47ea41f59fc605fc8ad41d783ae46047f4816f22c907ce7dd90b502de43120f8cfc1217a05bc86640af815e166a0ebc1d722ae05d47e941d782fe075a0f7c1db1f6907867dc81e11f6d068685e90e700063f020cfd0bd21b6059c866418fa84a06d408f412d825a15a40c18369031e06c20ccc1990bee06840cf41eda00a40040c29006825b060c1b4812d260624641ac853d036104b607d8183025a15fc2c0854b0ace16fa0f4c57f0b0207b20b9c1e902e642cc0b390c282e705f40b990ac83db0d2c2a440db8b5a036c0048477017d07ae898913502de3f120f4d0bf215e05b486841e79fd605bc8c141e58a5a020a0f1d3ed0dbe0b420f0c1851f61077e7d981691f6107763c283ff215500860108b2883b743440c390ae83af3f7c0b38fe883ab07540bb816922e907568d0816d22dd074e30a8446839f054c91841cd804e001408c41cb82e643020cfd0b3033e43720e4d31305d604720e1c3ff0f0a04020e0c5b70042526c59441bd96362b643568b2c817f02fc356849a837717f437085fa83732224a4d41a589de13d20cbc197218643740b490b2834306840be8185219d06868588159215d067e09790d08333439c85e818521dd065e0cb8177030a42b20cbd0c102da42c20c8d49b031f16044449451102d06360248431031316cc99f4085810a01b40b880c6826b) (ReplayFast.packedGroup 6 0x36b474592531f86182427380331f5a0c24034807a80d701ac85a407b83de49b2035c30902c600c47be8e8b007f01a4304805f09b6166c0ed8433001e00341cc403180c601842af402983aa461a013c0271fc205dc7fa402782f2058c8c64025804e00fc989803100120094013803f262600c400480288063009c97d8030807f009c01881b5001201aa013c0310012009c08f807b007e4bd4053407b80be5092018c031001202bc021807b007d0256813901f02ce408a041d02102d24072018c009006200b201fc009007e01a40e4405ba4d200b2020c06900be136c00d400383c2000c0c381632161006e064859b00820e2c00d4059919e493200ecfef23421d2c8c3400383c2437400190b28027437429290c28023004404d8061086610c40e9805880230044009801d00d2018404e805b011a111ca5480de803b026c041805b00c2027405484e32606007406b884d03d9020e0ca806900c2153202dc06100d2136c055819504ed00760398e4d02b9004e0088061032d0046008806900c21a64128808d0dca1b7c37492690102028c91890ad218e423483690c5219a432434d875513fd004600880d300c201a401f80fb00d60274041872710e642e2008c06100861dcc034803f01760184034809d012a016c04c812f012e004c035809f04a2094c041801d002207440d693f7218102660308069007e03ec02d806b01320344128906f0c8e434c84782091eea020c39340df834a2c9200ec2a500390266002809d1649020e041806106ea0264934808281130a940444099a7ee06c2041c06b00d2018404b8549010603ec326809906ea0b7204cc06100d2054404b854b032a007c327809881b7136c05540d9a606097202dc06100861b8c035805b0276034e03080d10105016e03080430dc6020c035805b00c210f4068c04300f71dcc05d405b80c206ac0d9805b00f60344035940d04b1034603080cd8dc6010a03dc06100861b8c03d40cb80d2140a016c02d216243040b390ce815f02fc02140598166136c0ca80ae800f016400340c98402001a062d39d000d030e0a28006817f07e400340bb8332001a05cc1bb000d02de0e08006816b064400340b3ab72001a057c189000d02b60c6800681574e6400340a98192001a052c10b000d028e0848006814302ec003409f81c6001a04cc139000d025e09e8006812b04dc003402b8056001a017c02f000d024e6528006812318bc003408d86ba001a045c39b000d021e6158006810754240034081a8ae001a03cd48d000d01d6999800680df234c003406d9166001a035d2e9000d01a62eb800680c715ac00340618ad2001a02fc5b3000d012e3be8006808b1e0c00340438c02001a020c5fd000d00fe2fd8006807b17e400340398be6001a01ac5b7000d00b601690bf02d242ba016c171025e42b2012c025217e0564861402582e205dc868401b800e00f400483930bf21d3420380b08027001c01e87730c51002ea5a8007800e002c52a801a800f0094050800b0036001c0098083005a00e4045862d00c20f941db818b018623ac0b24013806a002c00d83b9000e004c0048373010e47044ae838d010622e43ef804315a100d60058013003600240a989c7031e049439381cd2171002e00580350ee6511201ac02500160284009803f0095002e005802501420fc40a983ff0036010401a804a808317541f880070756054c1ff878507ae004c00483fb1d7620ec36191cb0dde1a940b040318cf627f200dc0a90082004c004800b0036010c049401b8036004c004800700160eac01287df238e1f4c41c952d0166049c043820b03c9006e02080130012001c00583ab003602741fd8839023a471c0184041804a028200dc01b004b03bc0438025002600240a9899f2a8a26fc02f83ff012e009c03a403783be080a014d0cf03964372013c099013d0096077814b02a6004c0128083057e01a2012c1c70026054c020806700d10076036801d18c900060128037000100960128773007a00040c185d70ad217dc03c802906de246472f94a5102e0114013859101020292014c56900c50096000800900020094a2b84ce804b060c01280130ad20704a4d81b9028a06c40f4812d0e7e514c9254025830601bc0094001800252ec01280010052054c1ff8013023a047c0358075009e028a03ac09527da02b2035c56700c500a6a228001805215a40358001013a00a42b4801280d70db402f4001805215a402f80290ad200b40008567030601ac74d825b06b226b429e807480d74c0c03a940d04bd000601485670ad200040c1836f00d6017c04693472606075a046c3e30efe4704092406ba6aa06a2014c02900c5017e03580128053060c09a8025813a004a000c0010ad2175c0c18029004a017ca52945100c50096000856903061c9c13680251da900a6000877d005101e62b481830d2900060148013000201e439394210f0901e600081830ace1e141b680b880530dbc03c80290026000439382ed288a0ffc0c18009011a0d64048809d260601dc04ac1f503cd02360e7864d0ca61bca03cc02900f24c0c00981830ace153c39e832100020d14963809d00c901e6014818305e60d6439e873f0ace01e4a52857f01be004c0048321258e023437940798306159c48c81b08053515c014836900f21c9a014c0290ad24caa014c5690306)) (q (ReplayFast.packedGroup 5 0x38c40d7400b801e003400580430022009401b80a70dc6494c011402584a60412008c0010a1e003401282eb249a110c9c1823d0021003e00780012b5e4c4c06c400f801a0414007802b00aa4bd2015c00d0016008c00680cc80470094042807c801f0004006800b027e02bc01b8251001e02540418171025e406a007c00d001602bc00080250042213406682a4801b002ca9680010c1e00040108ab900c62c942d58b2909a600342aa800b012601e45858ac9001e1dcc0258b2d017a2bcc1b48023017e00e437182510111008e176841d281a01dc06083831c3221da007c0931616018c592800d05d200e40d3819f00a6422a006c0012b5e00aa005c00b013a00b2005c0010042003c00680d7005a069c0ce81a30496033c128869900ea00045948063001600541ac84b68017002c91887450646008c4398056805b003400780a50072003c00095ae801f003c006802b800200c4023400f82e600340319424801b00340078104802f10cc056816b032a00ea007c00f001a4bec016400f801a003a008cac715c9003e01b9403014d003600080250042009402c4001802201840128001037e00d4027815700e6024401f926b008100060088061004a2ae400680010ee6012c596806700562b22006c1b51b1650942179259001e0034062804d0379003692c81b5001e012c04781bc80030204008842f0c2a10c4006924b00020044217892300c2028a008c011002e01840014011802e01840088439032d005e02d801700c21ba403580b5032a066c0378069011a49a4051864d004a4904058888280d7018400f8061004a016c37480b7002e493c9fb806b0185016e00b806101a6016c01b924f27ee027c0308069012e20b4035c1b106ea514a02dc0d300c2016a00bc06100be136c289800100d2005c485812a802f0184034806b011a005a035c0db01660654032401780c2036c0aa805f09b6144c10d800100d2111c92581f7002e060403f849325aa165c9964039807207f2029c0051635013e04f8020808f4c4c0af403f809e014c036403982ea05fc0b38fb280670a940638ad8803703ac590400f801e3eec00d90c50e9643a200dc00f03e63eec00780a5218a05e486f400f801e006c7dd818721d1006e007801b03f6434a00dc6e9001e3a2c019817d001256bc040867b064e493c00b8069260600e429d801b0dbe120c58d81e30c4e185c0028ae301aa040402380b0806719ec0438042801f003c0198e8b216a00fc18440339f163cc432781fe801f3a2c0358fcf1b5a00cc7fb86591b1610cc007800d06120e6406540339b5a3a2c01990f30a8a1a14a42807b2496003405040338dee) (q (ReplayFast.packedGroup 3 0x500c00095af003600ca006c0030016291400095af0dd200245858b21003e03ac12990a1213e4332001c001001a0c249898002801b002c00480011652065c007800b00122b240058001001200340078049086605ac0da805f002e162426f80b9002a00ec00980710336064ca8c810700ba40c40bb9034801f01e4006800b001213040008b1b0e8a12dc0078049036a00bc0458045084a2c8457285cb01d611dc213400f83aa00a48ac81852319003600580090002003403c8b290e8a12dc007400d80160194929800d001e002458d800109822b2406e812100a1003e013801c801b0004032925302d61d14139812106de) (ReplayFast.packedGroup 2 0x10016130400480210006018c01e8b2916362ae45908b25036e16bc2e5847709a6001400680070a01003658d8b25000a134c23b85cb157216bc0db8b2d14260064280885b10e62134a5f82a90eaa42f2001c00b00120004594800b0006003400486e524a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34817 : (runProg 6 (evenMask 217) (s34817,get4 s34817 0) p34817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h76 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R (R Z6936 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5270 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),Z6130,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z3716,(R (R Z7419 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1101,Z4655,Z1101,Z1101⟩,⟨(R u109 Z1917 109),Z5525,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,Z3884,Z7494,Z347⟩,⟨Z1315,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1315,Z1315⟩,⟨Z2162,(R Z5680 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2927 113),(R Z6478 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4242 u60 60) u124 124),Z7773,(R u76 Z547 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5132,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z5966,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3306,Z6640,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,Z7001,(R u65 Z29 65)⟩,⟨Z934,(R (R Z4504 u60 60) u124 124),Z934,Z934⟩,⟨Z1729,(R (R Z5310 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R (R Z7435 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R (R Z4722 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1978,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z6352,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4014 u8 8) u102 102),Z7590,(R u1 Z408 1)⟩,⟨Z1356,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨Z2191,(R Z5719 u102 102),Z2191,Z2191⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z605 76),(R Z4330 u100 100),Z7821,(R u76 Z605 76)⟩,⟨(R u93 Z1499 93),(R Z5159 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6000,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z61,Z3619,Z7082,Z61⟩,⟨(R u84 Z1017 84),(R (R Z4554 u100 100) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1789,(R Z5446 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6240,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3810,(R (R Z7454 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1169,(R Z4773 u8 8),Z1169,Z1169⟩,⟨Z2030,(R Z5599 u102 102),Z2030,Z2030⟩,⟨(R Z2785 u102 102),Z6392,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u76 Z486 76),Z4136,(R Z7686 u88 88),(R u76 Z486 76)⟩,⟨Z1383,Z5067,Z1383,Z1383⟩,⟨Z2225,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),Z6566,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5211,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z6042 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3410,(R (R Z6792 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7301 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1042,(R Z4604 u102 102),Z1042,Z1042⟩,⟨Z1829,(R Z5474 u102 102),Z1829,Z1829⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨Z315,Z3856,(R (R Z7470 u16 16) u80 80),Z315⟩,⟨Z1254,(R (R Z4818 u8 8) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2874 120),Z6432,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z524,Z4195,Z7743,Z524⟩,⟨Z1414,(R Z5107 u103 103),Z1414,Z1414⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3206,Z6602,Z3206,Z3206⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4411 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5242,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2456,Z6082,Z2456,Z2456⟩,⟨Z3463,Z6854,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R (R Z6941 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z904 u20 20),Z4462,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5278 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6140,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3722,(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1107,(R (R Z4664 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1931,(R Z5532 u100 100),Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3979 u8 8),(R Z7505 u88 88),(R Z351 u103 103)⟩,⟨Z1323,(R Z4852 u8 8),Z1323,Z1323⟩,⟨Z2177,Z5687,Z2177,Z2177⟩,⟨Z2946,Z6494,Z2946,Z2946⟩⟩,⟨⟨Z554,Z4247,Z7781,Z554⟩,⟨(R u93 Z1487 93),(R Z5139 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z5976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z6654,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7011,(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R Z4520 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z5422 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6198,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7442 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1146,(R Z4753 u8 8),Z1146,Z1146⟩,⟨Z1987,Z5566,Z1987,Z1987⟩,⟨Z2751,Z6362,Z2751,Z2751⟩⟩,⟨⟨Z429,(R Z4028 u8 8),Z7630,Z429⟩,⟨Z1360,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1360,Z1360⟩,⟨Z2199,(R Z5725 u103 103),Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z6544,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4335 u102 102),Z7829,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5165 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z6008,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,Z6706,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7169,(R u65 Z65 65)⟩,⟨(R u84 Z1024 84),(R (R Z4560 u100 100) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1815 u100 100),(R (R Z5451 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2548,Z6254,Z2548,Z2548⟩⟩,⟨⟨Z284,Z3818,(R (R Z7458 u16 16) u80 80),Z284⟩,⟨Z1191,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1191,Z1191⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨(R u63 Z2804 63),Z6400,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z492,(R Z4155 u102 102),Z7713,Z492⟩,⟨Z1395,Z5088,Z1395,Z1395⟩,⟨Z2236,(R Z5777 u100 100),Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),Z6574,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4382 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5215,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6050,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,Z6840,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z1065,(R Z4613 u102 102),Z1065,Z1065⟩,⟨Z1833,(R Z5481 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3868,(R (R Z7474 u16 16) u80 80),Z320⟩,⟨(R u29 Z1266 29),(R Z4826 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2138,(R (R Z5650 u60 60) u124 124),Z2138,Z2138⟩,⟨(R u120 Z2883 120),Z6442,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z530,Z4211,Z7748,Z530⟩,⟨(R u76 Z1442 76),Z5115,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2275 76),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3216 63),Z6610,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4416,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2460 u16 16),Z6094,(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3488,Z6860,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z6951,(R u65 Z21 65)⟩,⟨(R u84 Z920 84),(R Z4479 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2503 49),Z6152,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3735,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u76 Z172 76)⟩,⟨Z1116,(R (R Z4684 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6336 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z386,(R Z3991 u8 8),Z7532,Z386⟩,⟨Z1330,(R (R (R Z4860 u8 8) u100 100) u103 103),Z1330,Z1330⟩,⟨Z2182,(R (R Z5699 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2966,Z6508,Z2966,Z2966⟩⟩,⟨⟨Z558,Z4317,Z7794,Z558⟩,⟨(R u93 Z1491 93),Z5143,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z5984 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,Z6662,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R (R Z7073 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z969 84),Z4534,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5434 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2521 113),Z6210,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3774,(R (R Z7446 u16 16) u80 80),Z244⟩,⟨Z1152,(R Z4757 u8 8),Z1152,Z1152⟩,⟨Z1994,(R (R Z5578 u60 60) u124 124),Z1994,Z1994⟩,⟨(R Z2757 u56 56),Z6376,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7651 u88 88),Z455⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨Z2209,Z5732,Z2209,Z2209⟩,⟨(R u63 Z3011 63),Z6552,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4340 u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1507 29),Z5172,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6016,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R (R Z6783 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R (R Z7195 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6262,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z3825,(R (R Z7462 u16 16) u80 80),Z294⟩,⟨(R Z1197 u88 88),(R (R Z4803 u8 8) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,(R (R Z5617 u102 102) u103 103),Z2083,Z2083⟩,⟨(R u120 Z2817 120),Z6414,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4163,Z7734,(R u76 Z499 76)⟩,⟨Z1406,(R Z5094 u103 103),Z1406,Z1406⟩,⟨Z2240,(R Z5796 u102 102),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z715,(R Z4388 u102 102),Z715,Z715⟩,⟨(R u29 Z1554 29),(R Z5226 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6066,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3451,Z6844,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R (R Z7406 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z4627 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z5491 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3876,(R (R Z7480 u16 16) u80 80),(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5656,Z2151,Z2151⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6458 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4218 u102 102),Z7753,(R Z537 u12 12)⟩,⟨(R u84 Z1450 84),Z5120,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6618,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z830,(R Z4432 u100 100),Z830,Z830⟩,⟨Z1606,(R Z5260 u103 103),Z1606,Z1606⟩,⟨Z2469,(R (R Z6110 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3495,Z6868,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R Z6975 u88 88),(R u65 Z25 65)⟩,⟨(R u84 Z924 84),Z4494,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6162,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3741,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u84 Z179 84)⟩,⟨Z1128,(R (R Z4700 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1947,(R Z5545 u100 100),Z1947,Z1947⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (R Z6345 u16 16) u80 80),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4003 u8 8),Z7551,(R Z402 u88 88)⟩,⟨Z1349,(R (R Z4869 u8 8) u102 102),Z1349,Z1349⟩,⟨Z2186,(R Z5710 u100 100),Z2186,Z2186⟩,⟨Z2982,Z6524,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z595 76),Z4323,Z7799,(R u76 Z595 76)⟩,⟨(R u93 Z1495 93),(R (R Z5149 u100 100) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3331,Z6676,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z7078 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z979,(R (R Z4543 u60 60) u124 124),Z979,Z979⟩,⟨Z1765,(R (R Z5440 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3795,(R (R Z7450 u16 16) u80 80),Z264⟩,⟨Z1160,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1160,Z1160⟩,⟨Z1999,(R Z5589 u102 102),Z1999,Z1999⟩,⟨(R u120 Z2771 120),Z6384,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z476,(R Z4044 u8 8),(R Z7662 u88 88),Z476⟩,⟨Z1375,(R Z5063 u100 100),Z1375,Z1375⟩,⟨Z2215,(R (R Z5750 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u63 Z3018 63),Z6560,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4357 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5181,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6026,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,(R (R Z6787 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R (R Z7201 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4595 u102 102),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1825,(R (R Z5464 u100 100) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6278,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3852,(R (R Z7466 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z4810 u8 8) u60 60) u124 124),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2107,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2107,Z2107⟩,⟨(R u120 Z2868 120),Z6424,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z503,(R (R Z4179 u60 60) u124 124),Z7739,Z503⟩,⟨Z1410,Z5100,Z1410,Z1410⟩,⟨Z2244,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2244,Z2244⟩,⟨(R Z3181 u61 61),Z6590,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z721 u80 80),Z4402,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),Z5235,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6074,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,Z6849,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z1095,(R Z4642 u103 103),Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R (R Z5506 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2603 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3880,(R (R Z7485 u16 16) u80 80),Z332⟩,⟨Z1304,(R (R Z4839 u8 8) u100 100),Z1304,Z1304⟩,⟨Z2158,(R (R (R Z5669 u60 60) u100 100) u124 124),Z2158,Z2158⟩,⟨(R u49 Z2901 49),(R Z6468 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4223 u103 103),Z7765,(R u76 Z543 76)⟩,⟨(R u29 Z1471 29),(R Z5128 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3274 63),Z6630,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4438 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,(R (R Z5265 u60 60) u124 124),Z1628,Z1628⟩,⟨Z2478,Z6118,Z2478,Z2478⟩,⟨Z3501,Z6880,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R (R Z6938 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z883,(R (R Z4458 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1654 u88 88),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2487 u80 80),Z6134,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z141,Z3718,(R (R Z7420 u16 16) u80 80),Z141⟩,⟨Z1102,(R (R Z4661 u60 60) u124 124),Z1102,Z1102⟩,⟨(R (R Z1920 u102 102) u103 103),Z5526,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3885,Z7497,(R Z348 u103 103)⟩,⟨Z1317,(R Z4847 u8 8),Z1317,Z1317⟩,⟨Z2170,(R Z5681 u103 103),Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z6480 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4243 u60 60) u124 124),Z7775,(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z5133,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3310 120),Z6644,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7002,(R u65 Z30 65)⟩,⟨Z936,Z4507,Z936,Z936⟩,⟨Z1730,Z5418,Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R Z6188 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3762,(R (R Z7436 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1980,(R Z5557 u102 102),Z1980,Z1980⟩,⟨Z2731,(R Z6354 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4015 u8 8) u102 102),Z7613,(R u1 Z414 1)⟩,⟨Z1357,(R (R Z4881 u8 8) u103 103),Z1357,Z1357⟩,⟨Z2193,(R Z5720 u102 102),Z2193,Z2193⟩,⟨(R Z2993 u124 124),Z6538,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4331 u100 100),Z7822,(R u76 Z606 76)⟩,⟨Z1500,(R Z5160 u102 102),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6002,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z6694,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7091,(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),(R (R Z4555 u100 100) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5447,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3811,(R (R Z7455 u16 16) u80 80),Z275⟩,⟨Z1172,(R (R Z4774 u8 8) u100 100),Z1172,Z1172⟩,⟨Z2031,(R Z5600 u103 103),Z2031,Z2031⟩,⟨Z2787,Z6394,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z488 76),Z4147,Z7690,(R u76 Z488 76)⟩,⟨Z1390,Z5068,Z1390,Z1390⟩,⟨Z2229,(R (R Z5766 u100 100) u103 103),Z2229,Z2229⟩,⟨(R (R Z3047 u124 124) u127 127),Z6568,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4370,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5212 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3412,Z6801,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R (R Z7304 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R Z5476 u102 102),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z316,Z3857,(R (R Z7471 u16 16) u80 80),Z316⟩,⟨(R u29 Z1255 29),(R Z4819 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2877 120),Z6434,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z525,Z4196,Z7744,Z525⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5108,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3207,Z6604,Z3207,Z3207⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4412 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z6084,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3464,Z6855,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R (R Z6944 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z905 u20 20),Z4472,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5280 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6146,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3729,(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z165 u12 12) u20 20)⟩,⟨Z1108,Z4667,Z1108,Z1108⟩,⟨Z1934,(R Z5533 u102 102),Z1934,Z1934⟩,⟨Z2628,(R (R Z6330 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R Z3983 u8 8),Z7515,(R Z352 u103 103)⟩,⟨Z1327,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1327,Z1327⟩,⟨Z2178,(R (R Z5690 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2952,Z6496,Z2952,Z2952⟩⟩,⟨⟨Z555,Z4314,Z7783,Z555⟩,⟨(R u93 Z1488 93),(R Z5140 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7017,Z35⟩,⟨(R Z960 u20 20),(R Z4524 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z5423 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R (R Z7443 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R Z4754 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,(R (R Z5569 u60 60) u124 124),Z1989,Z1989⟩,⟨Z2752,Z6364,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z434 65),(R Z4030 u8 8),(R Z7634 u88 88),(R u65 Z434 65)⟩,⟨Z1362,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1362,Z1362⟩,⟨Z2203,(R Z5726 u103 103),Z2203,Z2203⟩,⟨Z2997,Z6546,Z2997,Z2997⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4336 u102 102),Z7830,(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5166 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),Z6010,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,Z6708,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7170,(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),(R Z4568 u100 100),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1817 u103 103),(R Z5455 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3820,(R (R Z7459 u16 16) u80 80),Z285⟩,⟨Z1193,(R Z4799 u8 8),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5608 u100 100) u102 102),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u63 Z2805 63),(R Z6402 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4156 u102 102),Z7714,(R u76 Z496 76)⟩,⟨Z1396,Z5089,Z1396,Z1396⟩,⟨Z2237,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2237,Z2237⟩,⟨(R Z3051 u127 127),Z6576,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4384 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5217,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R Z6054 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3424,Z6841,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R (R Z7401 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R Z4615 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R (R Z7475 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1278,(R Z4827 u8 8),Z1278,Z1278⟩,⟨Z2139,(R Z5653 u100 100),Z2139,Z2139⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6444,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z531,Z4212,Z7749,Z531⟩,⟨(R u84 Z1444 84),Z5116,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u76 Z2281 76),(R (R Z5840 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 (R Z3232 u61 61) 63),Z6612,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨(R Z773 u80 80),Z4427,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2461 u16 16),Z6098,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3489,Z6862,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z6952,(R u65 Z22 65)⟩,⟨(R u84 Z921 84),(R Z4483 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6154,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3737,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u84 Z173 84)⟩,⟨Z1117,Z4687,Z1117,Z1117⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6340 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z392,(R Z3994 u8 8),Z7534,Z392⟩,⟨Z1332,(R (R (R (R Z4865 u8 8) u60 60) u100 100) u124 124),Z1332,Z1332⟩,⟨Z2183,(R (R Z5705 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z2970 u60 60),Z6512,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z564,Z4318,Z7795,Z564⟩,⟨(R u93 Z1492 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5986,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z6666,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R (R Z7074 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z970 84),Z4535,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5435 u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2522,Z6214,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3783,(R (R Z7447 u16 16) u80 80),Z247⟩,⟨Z1154,(R (R Z4758 u8 8) u100 100),Z1154,Z1154⟩,⟨Z1995,(R (R Z5584 u60 60) u124 124),Z1995,Z1995⟩,⟨(R u120 Z2762 120),Z6378,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z459,(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7655 u88 88),Z459⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨Z2210,(R (R Z5735 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u63 Z3012 63),Z6554,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4343,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6020,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3361,(R (R Z6784 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R (R Z7196 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1035 84),(R Z4583 u100 100),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6268,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,(R (R Z7463 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R Z1198 u88 88),(R (R Z4804 u8 8) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5618 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z6416,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4164,Z7735,(R u76 Z500 76)⟩,⟨Z1407,Z5095,Z1407,Z1407⟩,⟨Z2241,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2241,Z2241⟩,⟨Z3158,Z6584,Z3158,Z3158⟩⟩,⟨⟨(R Z718 u80 80),(R Z4390 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5227 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z6068,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,Z6845,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R (R Z7408 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z4628 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5492,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z328,Z3877,(R (R Z7481 u16 16) u80 80),Z328⟩,⟨(R u93 Z1292 93),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5657,Z2152,Z2152⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6460 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4219 u102 102),Z7755,(R u76 Z539 76)⟩,⟨(R u76 Z1451 76),Z5121,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2299 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3264,Z6620,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4433 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,Z5261,Z1611,Z1611⟩,⟨Z2472,(R (R Z6112 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3496,Z6870,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z6992,(R u65 Z26 65)⟩,⟨Z926,Z4495,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6178,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3756,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1139,Z4702,Z1139,Z1139⟩,⟨Z1948,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4004 u8 8),(R Z7577 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1352,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1352,Z1352⟩,⟨Z2187,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2187,Z2187⟩,⟨Z2989,Z6528,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z599 76),Z4326,Z7801,(R u76 Z599 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z5994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3332,Z6678,Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R (R Z7079 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z980,(R (R Z4544 u60 60) u124 124),Z980,Z980⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6228,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3797,(R (R Z7451 u16 16) u80 80),Z265⟩,⟨Z1164,(R Z4766 u8 8),Z1164,Z1164⟩,⟨Z2001,(R Z5590 u103 103),Z2001,Z2001⟩,⟨(R u120 Z2773 120),Z6386,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z477,Z4123,(R Z7664 u88 88),Z477⟩,⟨Z1376,(R Z5064 u102 102),Z1376,Z1376⟩,⟨Z2217,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2217,Z2217⟩,⟨(R Z3023 u60 60),Z6561,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4358 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6030,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3382,(R (R Z6788 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R (R Z7297 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1039 84),(R Z4596 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1826,(R (R Z5465 u100 100) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6280,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3853,(R (R Z7467 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4815 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2110 109),(R Z5625 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2869 120),Z6426,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z504,(R (R Z4180 u60 60) u124 124),Z7740,Z504⟩,⟨Z1411,Z5103,Z1411,Z1411⟩,⟨Z2247,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2247,Z2247⟩,⟨(R Z3182 u61 61),Z6592,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z722,Z4403,Z722,Z722⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5237 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),Z6076,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,Z6850,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R (R Z7413 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1096,(R Z4643 u103 103),Z1096,Z1096⟩,⟨(R u45 Z1885 45),(R (R Z5518 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2604 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3881,(R (R Z7486 u16 16) u80 80),Z334⟩,⟨Z1307,(R (R Z4840 u8 8) u102 102),Z1307,Z1307⟩,⟨Z2159,(R Z5674 u102 102),Z2159,Z2159⟩,⟨(R u49 Z2907 49),(R Z6470 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4224 u103 103),Z7767,(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),(R Z5129 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5958,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3280,Z6632,Z3280,Z3280⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4441,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),Z5266,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2483 u80 80),Z6120,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3505,Z6882,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R (R Z6939 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z900,(R (R Z4459 u60 60) u124 124),Z900,Z900⟩,⟨(R Z1655 u80 80),(R Z5275 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6136,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3719,(R (R Z7421 u16 16) u80 80),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1105,(R (R Z4662 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1925,Z5527,Z1925,Z1925⟩,⟨(R u113 Z2615 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3886,Z7500,(R Z349 u103 103)⟩,⟨Z1321,(R (R Z4850 u8 8) u102 102),Z1321,Z1321⟩,⟨Z2171,(R Z5682 u103 103),Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R Z6482 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R (R Z4244 u60 60) u124 124),Z7776,Z550⟩,⟨(R u93 Z1485 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6648,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7004,(R u65 Z31 65)⟩,⟨(R Z957 u20 20),(R Z4516 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1733,Z5420,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6192,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R (R Z7438 u16 16) u80 80),(R u1 Z213 1)⟩,⟨(R Z1144 u88 88),(R (R Z4724 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R Z5560 u103 103),Z1983,Z1983⟩,⟨Z2734,Z6358,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4019 u8 8) u103 103),Z7617,(R u1 Z420 1)⟩,⟨Z1358,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1358,Z1358⟩,⟨Z2197,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6540,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4332 u100 100),Z7823,(R u76 Z607 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6004,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3342,Z6701,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7106,(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R (R Z4556 u100 100) u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5448,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R Z6246 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3813,(R (R Z7456 u16 16) u80 80),Z276⟩,⟨Z1174,(R (R Z4775 u8 8) u102 102),Z1174,Z1174⟩,⟨Z2032,Z5602,Z2032,Z2032⟩,⟨(R u63 Z2801 63),Z6396,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4151 u100 100),Z7703,(R u76 Z489 76)⟩,⟨Z1393,(R (R Z5070 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2232,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2232,Z2232⟩,⟨(R (R Z3048 u124 124) u127 127),Z6570,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4378,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5213 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z6046,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3417,(R Z6828 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R Z7305 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z317,Z3861,(R (R Z7472 u16 16) u80 80),Z317⟩,⟨(R u29 Z1260 29),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2128 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2878 120),Z6438,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z528,Z4203,Z7745,Z528⟩,⟨Z1440,Z5109,Z1440,Z1440⟩,⟨Z2269,(R Z5826 u103 103),Z2269,Z2269⟩,⟨Z3208,Z6606,Z3208,Z3208⟩⟩,⟨⟨Z750,Z4414,Z750,Z750⟩,⟨(R u93 Z1581 93),Z5245,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2458 u16 16),Z6086,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3465,Z6856,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R (R Z6945 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R Z4475 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z6148,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3730,(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1111,(R (R Z4682 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1936,(R Z5534 u103 103),Z1936,Z1936⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6332 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z380,(R Z3984 u8 8),Z7522,Z380⟩,⟨Z1328,(R Z4857 u8 8),Z1328,Z1328⟩,⟨Z2179,(R (R Z5695 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2956,Z6500,Z2956,Z2956⟩⟩,⟨⟨Z556,Z4315,Z7785,Z556⟩,⟨(R u93 Z1489 93),Z5141,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z6658,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7069 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z967 84),Z4527,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1737,(R (R Z5428 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6202,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R (R Z7444 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1148,(R Z4755 u8 8),Z1148,Z1148⟩,⟨Z1990,Z5570,Z1990,Z1990⟩,⟨Z2754,Z6366,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u8 8),(R Z7644 u88 88),(R u65 Z440 65)⟩,⟨Z1363,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1363,Z1363⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨(R Z2998 u124 124),Z6548,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4338 u103 103),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3355,Z6759,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z7192 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z4578 u60 60) u100 100) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1819,(R Z5456 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3822,(R (R Z7460 u16 16) u80 80),Z287⟩,⟨(R Z1195 u88 88),(R Z4800 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2076 120),(R Z5611 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z2807 63),Z6410,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4159 u103 103),Z7730,(R u76 Z497 76)⟩,⟨Z1401,Z5091,Z1401,Z1401⟩,⟨Z2238,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6578,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z696,(R Z4386 u102 102),Z696,Z696⟩,⟨Z1552,(R (R Z5219 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6058,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3427,Z6842,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z113,Z3689,(R (R Z7402 u16 16) u80 80),Z113⟩,⟨(R u93 Z1076 93),(R Z4616 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z5486 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3874,(R (R Z7477 u16 16) u80 80),(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4828 u8 8) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,(R Z5654 u102 102),Z2146,Z2146⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6454 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4215 u100 100),Z7750,(R Z535 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5118 u102 102),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5844 u60 60) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 (R Z3234 u61 61) 63),Z6614,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4430 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5258 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2466,Z6106,Z2466,Z2466⟩,⟨Z3491,Z6863,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z6973 u88 88),(R u65 Z23 65)⟩,⟨(R u84 Z922 84),(R Z4484 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6156,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3738,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1119,(R (R Z4698 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1945,(R (R Z5539 u60 60) u124 124),Z1945,Z1945⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6341 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3995 u8 8),Z7547,(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R (R Z4866 u8 8) u100 100),Z1347,Z1347⟩,⟨Z2184,(R (R Z5708 u100 100) u102 102),Z2184,Z2184⟩,⟨Z2978,Z6518,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),Z4319,Z7797,(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5988,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,Z6668,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R (R Z7075 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z971 84),Z4536,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1762 u100 100),Z5436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3793,(R (R Z7448 u16 16) u80 80),Z255⟩,⟨Z1155,(R (R Z4759 u8 8) u102 102),Z1155,Z1155⟩,⟨Z1996,Z5587,Z1996,Z1996⟩,⟨(R u120 Z2764 120),Z6380,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z465,(R Z4042 u8 8),(R Z7659 u88 88),Z465⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨Z2211,(R (R Z5740 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u63 Z3016 63),Z6556,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨(R u29 Z1509 29),Z5176,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z6022,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3366,(R (R Z6785 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z7199 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4584 u100 100),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1823,(R (R Z5461 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6270,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3847,(R (R Z7464 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1199 u88 88),(R (R Z4805 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5619 u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6418,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4177 u60 60) u124 124),Z7737,(R u76 Z501 76)⟩,⟨Z1408,Z5096,Z1408,Z1408⟩,⟨Z2242,(R Z5800 u102 102),Z2242,Z2242⟩,⟨Z3169,Z6586,Z3169,Z3169⟩⟩,⟨⟨(R Z719 u80 80),(R Z4392 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6070,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3454,Z6847,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R (R Z7409 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1840,(R (R Z5496 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,Z3878,(R (R Z7482 u16 16) u80 80),Z329⟩,⟨(R u93 Z1293 93),(R Z4836 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R (R Z5660 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2893,(R Z6462 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z541 76),(R Z4220 u102 102),Z7757,(R u76 Z541 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5124 u60 60) u124 124),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2301 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 Z3267 63),Z6622,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4434 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,Z5262,Z1624,Z1624⟩,⟨Z2473,Z6114,Z2473,Z2473⟩,⟨Z3498,Z6872,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z6993,(R u65 Z27 65)⟩,⟨Z927,(R (R Z4502 u60 60) u124 124),Z927,Z927⟩,⟨Z1712,(R (R Z5304 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6180,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3758,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1140,Z4703,Z1140,Z1140⟩,⟨Z1949,(R (R Z5551 u102 102) u103 103),Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R (R Z6348 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4011 u8 8) u100 100),Z7581,(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,(R (R Z4874 u8 8) u102 102),Z1354,Z1354⟩,⟨Z2188,(R (R Z5717 u102 102) u103 103),Z2188,Z2188⟩,⟨Z2990,Z6532,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z600 76),Z4327,Z7802,(R u76 Z600 76)⟩,⟨(R u93 Z1497 93),(R (R Z5157 u102 102) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨Z3333,Z6680,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z7080 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z981,Z4547,Z981,Z981⟩,⟨Z1786,Z5443,Z1786,Z1786⟩,⟨(R u49 Z2527 49),Z6232,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z266,Z3799,(R (R Z7452 u16 16) u80 80),Z266⟩,⟨Z1165,(R Z4769 u8 8),Z1165,Z1165⟩,⟨Z2002,Z5591,Z2002,Z2002⟩,⟨(R u120 Z2775 120),Z6388,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z478,Z4131,(R Z7668 u88 88),Z478⟩,⟨Z1377,(R Z5065 u103 103),Z1377,Z1377⟩,⟨Z2223,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z2223,Z2223⟩,⟨Z3041,Z6562,Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4359 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z6034,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,(R (R Z6790 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7298 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4602 u102 102),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1827,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6284,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3854,(R (R Z7468 u16 16) u80 80),Z300⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4816 u8 8) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2115 109),(R Z5626 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2871 120),Z6428,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z510,Z4183,Z7741,Z510⟩,⟨Z1412,Z5104,Z1412,Z1412⟩,⟨Z2253,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2253,Z2253⟩,⟨(R Z3183 u61 61),Z6594,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z724,(R (R Z4409 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5238 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6078,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3460,Z6852,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R (R Z7415 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1098,(R Z4644 u103 103),Z1098,Z1098⟩,⟨(R u45 Z1886 45),Z5521,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2605 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3882,(R (R Z7487 u16 16) u80 80),Z340⟩,⟨Z1309,(R (R Z4841 u8 8) u103 103),Z1309,Z1309⟩,⟨Z2160,(R Z5675 u102 102),Z2160,Z2160⟩,⟨(R u49 Z2908 49),(R Z6472 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z545 76),Z4227,Z7769,(R u76 Z545 76)⟩,⟨(R u29 Z1475 29),(R Z5130 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5960,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u120 Z3304 120),Z6636,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4443,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z5268 u100 100) u102 102),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2484 u80 80),(R Z6122 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,(R (R Z6932 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R (R Z6940 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z901,(R (R Z4460 u60 60) u124 124),Z901,Z901⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5277 u102 102) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6138,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3721,(R (R Z7422 u16 16) u80 80),(R (R Z163 u8 8) u12 12)⟩,⟨Z1106,(R (R Z4663 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1930,(R (R Z5529 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z3963 u60 60) u124 124),(R Z7503 u88 88),(R Z350 u103 103)⟩,⟨Z1322,(R (R Z4851 u8 8) u103 103),Z1322,Z1322⟩,⟨Z2176,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨Z2942,(R Z6486 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z551,Z4246,Z7780,Z551⟩,⟨(R u93 Z1486 93),Z5136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z5974,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z6652,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7009,(R u65 Z32 65)⟩,⟨(R Z958 u20 20),(R Z4519 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1734,(R Z5421 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2515 113),Z6194,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z218,Z3764,(R (R Z7439 u16 16) u80 80),Z218⟩,⟨(R Z1145 u88 88),(R Z4751 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1984,Z1984⟩,⟨Z2742,Z6360,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z421 1),(R Z4023 u8 8),Z7629,(R u1 Z421 1)⟩,⟨Z1359,(R Z4887 u8 8),Z1359,Z1359⟩,⟨Z2198,(R Z5723 u102 102),Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z6542,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4334 u102 102),Z7826,(R u76 Z611 76)⟩,⟨(R u29 Z1502 29),(R Z5163 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6006,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z6705,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7117 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z1023 84),(R (R Z4558 u100 100) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5449,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3816,(R (R Z7457 u16 16) u80 80),Z281⟩,⟨Z1186,(R (R Z4776 u8 8) u103 103),Z1186,Z1186⟩,⟨Z2035,(R (R Z5605 u60 60) u124 124),Z2035,Z2035⟩,⟨(R u63 Z2802 63),Z6398,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z491,(R Z4152 u100 100),Z7705,Z491⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨Z2235,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2235,Z2235⟩,⟨(R Z3049 u124 124),Z6572,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4380,Z671,Z671⟩,⟨(R u93 Z1534 93),(R Z5214 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6048,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3420,Z6839,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,Z7395,(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R Z5479 u102 102),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3866,(R (R Z7473 u16 16) u80 80),Z318⟩,⟨(R u29 Z1261 29),(R Z4824 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R (R Z5644 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u120 Z2880 120),Z6440,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z529,Z4207,Z7747,Z529⟩,⟨(R u84 Z1441 84),(R (R Z5112 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u76 Z2272 76),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3209,Z6608,Z3209,Z3209⟩⟩,⟨⟨(R Z771 u80 80),Z4415,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5250 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2459 u16 16),Z6090,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3467,Z6857,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z6950,(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z4476 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6150,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3733,(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1114,(R (R Z4683 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6334 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z383,(R Z3990 u8 8),Z7524,Z383⟩,⟨Z1329,(R (R (R Z4859 u8 8) u100 100) u102 102),Z1329,Z1329⟩,⟨Z2180,Z5696,Z2180,Z2180⟩,⟨Z2965,Z6502,Z2965,Z2965⟩⟩,⟨⟨Z557,Z4316,Z7793,Z557⟩,⟨(R u93 Z1490 93),Z5142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z5982 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,Z6660,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z968 84),Z4532,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5432,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2519 113),Z6208,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R (R Z7445 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1149,(R Z4756 u8 8),Z1149,Z1149⟩,⟨Z1993,(R (R Z5574 u60 60) u124 124),Z1993,Z1993⟩,⟨(R Z2756 u56 56),Z6368,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7645 u88 88),(R u65 Z441 65)⟩,⟨Z1364,Z5058,Z1364,Z1364⟩,⟨Z2205,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2205,Z2205⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z615 76),(R Z4339 u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1506 29),(R Z5170 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6014,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7193 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6260,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3823,(R (R Z7461 u16 16) u80 80),Z290⟩,⟨(R Z1196 u88 88),(R Z4802 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z5614 u60 60) u100 100) u124 124),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R Z2810 u56 56),Z6412,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4160 u103 103),Z7733,(R u76 Z498 76)⟩,⟨Z1404,(R Z5093 u102 102),Z1404,Z1404⟩,⟨Z2239,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z714,(R Z4387 u102 102),Z714,Z714⟩,⟨Z1553,(R Z5225 u100 100),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6062,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3430,Z6843,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R (R Z7403 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z4623 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z5488,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3875,(R (R Z7478 u16 16) u80 80),(R Z324 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4829 u8 8) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z5655 u103 103),Z2150,Z2150⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6456 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4216 u100 100),Z7752,(R Z536 u12 12)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5119 u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2297 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 (R Z3235 u61 61) 63),Z6616,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z776,(R Z4431 u100 100),Z776,Z776⟩,⟨(R Z1604 u127 127),(R Z5259 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2467,Z6108,Z2467,Z2467⟩,⟨Z3493,Z6867,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z6974 u88 88),(R u65 Z24 65)⟩,⟨(R u84 Z923 84),Z4487,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6158,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3739,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u76 Z178 76)⟩,⟨Z1120,(R (R Z4699 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1946,(R (R Z5542 u100 100) u102 102),Z1946,Z1946⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R Z6344 u16 16) u80 80),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z3999 u8 8),Z7548,(R Z401 u80 80)⟩,⟨Z1348,(R (R (R Z4868 u8 8) u102 102) u103 103),Z1348,Z1348⟩,⟨Z2185,(R (R Z5709 u100 100) u103 103),Z2185,Z2185⟩,⟨Z2979,Z6520,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z594 76),Z4320,Z7798,(R u76 Z594 76)⟩,⟨(R u93 Z1494 93),(R (R Z5148 u100 100) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z6674,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R (R Z7077 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z972 84),(R (R Z4542 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1763 u102 102),Z5437,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),Z6218,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3794,(R (R Z7449 u16 16) u80 80),Z256⟩,⟨Z1158,(R (R Z4760 u8 8) u103 103),Z1158,Z1158⟩,⟨Z1998,(R Z5588 u100 100),Z1998,Z1998⟩,⟨Z2769,Z6382,Z2769,Z2769⟩⟩,⟨⟨Z466,(R Z4043 u8 8),(R Z7660 u88 88),Z466⟩,⟨Z1374,Z5062,Z1374,Z1374⟩,⟨Z2212,(R (R Z5744 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u63 Z3017 63),Z6558,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4351,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z6024,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,(R (R Z6786 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3652,(R (R Z7200 u16 16) u80 80),Z88⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4591 u102 102) u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1824,Z5462,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3850,(R (R Z7465 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1203,(R Z4806 u8 8),Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R Z5620 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2867 120),Z6420,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z502,(R (R Z4178 u60 60) u124 124),Z7738,Z502⟩,⟨Z1409,(R (R Z5099 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2243,(R Z5802 u102 102),Z2243,Z2243⟩,⟨(R Z3180 u61 61),Z6588,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z720 u80 80),Z4395,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5232 u60 60) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2409 109),Z6072,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,Z6848,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7410 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1091,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R (R Z5500 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2602 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z3879,(R (R Z7484 u16 16) u80 80),Z331⟩,⟨(R u93 Z1299 93),(R Z4838 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5661,Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R Z6464 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4222 u103 103),Z7760,(R u76 Z542 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5127,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2302 45),Z5954,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3268 63),Z6624,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4435 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5263,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2475,Z6116,Z2475,Z2475⟩,⟨Z3500,Z6875,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z6994,(R u65 Z28 65)⟩,⟨Z928,(R (R Z4503 u60 60) u124 124),Z928,Z928⟩,⟨Z1723,Z5305,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3759,(R (R Z7434 u16 16) u80 80),Z194⟩,⟨Z1141,(R (R Z4721 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1950,(R Z5553 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6350,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4013 u8 8) u102 102),Z7589,(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,(R (R Z4876 u8 8) u103 103),Z1355,Z1355⟩,⟨Z2189,(R Z5718 u102 102),Z2189,Z2189⟩,⟨Z2991,Z6534,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z601 76),Z4328,Z7817,(R u76 Z601 76)⟩,⟨(R u93 Z1498 93),(R Z5158 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z5998,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z6690,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z7081 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z988,(R (R Z4553 u100 100) u102 102),Z988,Z988⟩,⟨Z1788,(R Z5445 u102 102),Z1788,Z1788⟩,⟨(R u49 Z2528 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3800,(R (R Z7453 u16 16) u80 80),Z267⟩,⟨Z1167,(R Z4771 u8 8),Z1167,Z1167⟩,⟨Z2003,(R (R Z5595 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2778,Z6390,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u12 12),Z4134,(R Z7684 u88 88),(R Z483 u12 12)⟩,⟨Z1380,Z5066,Z1380,Z1380⟩,⟨Z2224,(R (R Z5761 u100 100) u103 103),Z2224,Z2224⟩,⟨Z3045,Z6564,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4360 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z5209,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2381 u102 102),Z6038,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3390,(R (R Z6791 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R (R Z7300 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4603 u102 102),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,(R (R Z5473 u102 102) u103 103),Z1828,Z1828⟩,⟨Z2574,Z6286,Z2574,Z2574⟩⟩,⟨⟨Z314,Z3855,(R (R Z7469 u16 16) u80 80),Z314⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4817 u8 8) u102 102),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2872 120),Z6430,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z512,Z4194,Z7742,Z512⟩,⟨Z1413,(R Z5106 u102 102),Z1413,Z1413⟩,⟨(R Z2263 u60 60),(R Z5817 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3205,Z6596,Z3205,Z3205⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4410 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5239 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,Z6080,Z2435,Z2435⟩,⟨Z3462,Z6853,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R (R Z7418 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1099,Z4651,Z1099,Z1099⟩,⟨Z1894,(R Z5524 u103 103),Z1894,Z1894⟩,⟨(R u113 Z2612 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3883,(R (R Z7488 u16 16) u80 80),Z343⟩,⟨Z1310,(R Z4842 u8 8),Z1310,Z1310⟩,⟨Z2161,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R Z6474 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4235,Z7770,(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),Z5131,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3305 120),Z6638,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4444,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R (R Z5269 u100 100) u103 103),Z1639,Z1639⟩,⟨(R Z2485 u80 80),Z6126,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3519,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34817 ok34817)
