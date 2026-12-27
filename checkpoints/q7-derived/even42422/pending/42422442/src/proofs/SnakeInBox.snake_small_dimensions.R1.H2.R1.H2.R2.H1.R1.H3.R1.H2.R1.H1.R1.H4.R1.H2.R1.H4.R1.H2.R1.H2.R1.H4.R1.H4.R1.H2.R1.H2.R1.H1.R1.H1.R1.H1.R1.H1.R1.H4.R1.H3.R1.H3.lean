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
private def s39673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 107761266884616) (lf 57349)) (node (lf 119307280507029) (lf 954857684640227372) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564861) (lf 94568469331996) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 16912449614) (lf 1728667) (lf 1728667))) (node (node (lf 11208417415) (lf 3391803) (lf 108861718052886) (lf 11208417415)) (node (lf 15369347237) (lf 1335372) (lf 15369347237) (lf 15369347237)) (node (lf 106115624304824) (lf 810734799580200990) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 1130534357884059662) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879698046982) (lf 3195235) (lf 114362497499206) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 11543904300) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 963864884029276204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 1597584) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859493557) (lf 7895981166252251250712) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106587207) (lf 1135006070466002996) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 1130538758749208632) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204359) (lf 3440925) (lf 118756651761676) (lf 1204359)) (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 8264952078723155656732) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 85221278351368) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432581) (lf 3162439) (lf 9076734915458884042774) (lf 84122371432581)) (node (lf 12282290311) (lf 1135023662652096579) (lf 12282290311) (lf 12282290311)) (node (lf 55530505150469) (lf 9298023791147809767454) (lf 55530505150469) (lf 55530505150469)) (node (lf 7315693605) (lf 1130517865612050452) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3285391) (lf 130856380121176) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 1135006071808557108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465358) (lf 819750794927980590) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1130533259848810532) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832446984211) (lf 10201096216) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 7896017195049270280216) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 954863182198439990) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498824900668) (lf 1130538759554515012) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 9530310670) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 85767142080540) (lf 12685058205) (lf 12685058205)) (node (lf 778271) (lf 137998104920076) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3244369) (lf 101166210285606) (lf 13624254603)) (node (lf 12349374600) (lf 864774701003046936) (lf 12349374600) (lf 12349374600)) (node (lf 1035945575395639430) (lf 6715398563727063498796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1130512368188047382) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3375485) (lf 7969885253729721565240) (lf 10134659219)) (node (lf 1466419) (lf 1179726) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 11677564974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181802704) (lf 1062940781927301158) (lf 17181802704) (lf 17181802704))) (node (node (lf 118209782161559) (lf 878296495940796446) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 954846689524023320) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 105558351380544) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658067521) (lf 1098992668690514000) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 114359142055956) (lf 1543577607)) (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 123155772080156) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 698140415144149006) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 86321394720901) (lf 3277145) (lf 17180917808) (lf 86321394720901)) (node (lf 24741897609229) (lf 1134992877669023772) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 7822239236948668891180) (lf 5302231115) (lf 5302231115)) (node (lf 24160051302) (lf 12349300792) (lf 24160051302) (lf 24160051302))) (node (node (lf 83418980840614172431630340) (lf 107212853870620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 8264843990133075312664) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 100067638165556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798452) (lf 138004547862576) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759301653) (lf 783720897659125804) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 963886874261880908) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1099009161364930670) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 9127657480) (lf 155655)) (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 783712102170083356) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 138552693194836) (lf 1810525) (lf 1810525))) (node (node (lf 1122313) (lf 3350935) (lf 129752439291926) (lf 1122313)) (node (lf 99517413499013) (lf 116559171977294) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 7084369466302363254814) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 698140415546802196) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3178857) (lf 130855172161606) (lf 87420906365067)) (node (lf 1062952877763674252) (lf 95667175915566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139655) (lf 116559775957036) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944442740780) (lf 17181139072) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822230220957885309074) (lf 774708756306296856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 6641611576436974796824) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805995245751) (lf 936856480001851419) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3359007) (lf 135249326424076) (lf 1335435)) (node (lf 10478020865789331144716) (lf 819754099167117364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 7822239228152575868956) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1062934733338279944) (lf 16980353181) (lf 16980353181))) (node (node (lf 10268778629) (lf 3293511) (lf 9076897045045469675542) (lf 10268778629)) (node (lf 127005875364007) (lf 15033720928) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674949) (lf 10603823134) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724123619464) (lf 3195253) (lf 15838576744) (lf 79724123619464)) (node (lf 131403384971431) (lf 12214992950) (lf 131403384971431) (lf 131403384971431)) (node (lf 184723389923404) (lf 100067235512366) (lf 184723389923404) (lf 184723389923404)) (node (lf 16040943791) (lf 91269867372582) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181778) (lf 878297595318222876) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424633258007) (lf 819738700165857304) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 954863182198456374) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 108862053875782) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 135249460641806) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 100060793167926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 1134992876326453276) (lf 16980091037) (lf 16980091037)) (node (lf 123160269340830) (lf 1130512367516958732) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 134151559610406) (lf 7453250302387237781643)) (node (lf 7181017131) (lf 10201727000) (lf 7181017131) (lf 7181017131)) (node (lf 14564335815) (lf 7895990184446622285868) (lf 14564335815) (lf 14564335815)) (node (lf 6912794663) (lf 85222218334230) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3473789) (lf 7969885260326791331908) (lf 14161207443)) (node (lf 3691405331) (lf 14362476630) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 7896161322331974303790) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 1098969578946330662) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488007) (lf 86866519416862) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 954846689524039704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1135012667535753280) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050817) (lf 1071975468972752984) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 134150351650836) (lf 2617368583)) (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 6715389548831227346974) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 738675560569667598) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 702640716170477700) (lf 3473755) (lf 12348883000) (lf 702640716170477700)) (node (lf 59926672416805) (lf 864777999537930270) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656485138570) (lf 9297978762848117375020) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040960235) (lf 16845930564) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 95668451541038) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 6420178589958019465240) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 7822284277342989189172) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 135250333057072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846103) (lf 819749694678155308) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526453) (lf 711654508132024348) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 1008923970718318668) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3449251) (lf 1108019656671526939) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 135249057988616) (lf 548883)) (node (lf 972878684850667668) (lf 864786796906020910) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 95667980976156) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 137998641618964) (lf 6510321693) (lf 6510321693))) (node (node (lf 145137145552902) (lf 3473729) (lf 140747555733526) (lf 145137145552902)) (node (lf 1368103) (lf 138546787237955) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1130494775867523092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 3342697) (lf 13959495760) (lf 96217938927759)) (node (lf 61026184060971) (lf 11678122030) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 123156845821996) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 137999715532836) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 864774695634100248) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 783709903281045528) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 138550545711156) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 1130522266879852612) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 872488965) (lf 3490079) (lf 7305586271203111387150) (lf 872488965)) (node (lf 85837127663780156267462668) (lf 98966985867316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 9297978754052024352796) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 698136016963354636) (lf 6510338127) (lf 6510338127))) (node (node (lf 1187977) (lf 3457357) (lf 101166076067876) (lf 1187977)) (node (lf 12416508069) (lf 16912769148) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358941237384) (lf 3211639) (lf 135255768875116) (lf 114358941237384)) (node (lf 1071961176664260774) (lf 954868683783176256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 7822284274044454305838) (lf 15101206673) (lf 15101206673)) (node (lf 16040960209) (lf 891803996086911014) (lf 16040960209) (lf 16040960209))) (node (node (lf 87421443301523) (lf 89620667269148) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 7896161326730020814902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 1130534361642156102) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 9076770939857856561166) (lf 11074117765)) (node (lf 855771350710796430) (lf 12214255651) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 10469621788) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1062934733606715404) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3539285) (lf 13153894448) (lf 42333143932933)) (node (lf 15772000427) (lf 783712106733486108) (lf 15772000427) (lf 15772000427)) (node (lf 14027366537) (lf 7084360466799689891884) (lf 14027366537) (lf 14027366537)) (node (lf 16577781959) (lf 1098963531296833558) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 3383707) (lf 9076897071433748742214) (lf 29139004465171)) (node (lf 16308936883) (lf 6346382606463792283672) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 117659421818926) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 107762541953072) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 1008893184392585246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1134990677303214104) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 7896161332227578953792) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 138004682096744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3473717) (lf 7969885233938512265236) (lf 4765048839)) (node (lf 55528894341157) (lf 13086867532) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862534705) (lf 9297933719155262193694) (lf 70922862534705) (lf 70922862534705)) (node (lf 827459) (lf 882790748645785614) (lf 827459) (lf 827459))) (node (node (lf 774704907479523460) (lf 3375457) (lf 108864805060676) (lf 774704907479523460)) (node (lf 90673421238059478307651620) (lf 10604380190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 7896071249239915102252) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 13959299099) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657349) (lf 107215269789760) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 7895918115857467949080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9298023803242437673012) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 891813891691561016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846089) (lf 94568939356204) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 86871887822876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 963886874261880910) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 7969660047360073564168) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 972852293282758664) (lf 1204357)) (node (lf 1269787) (lf 107214061289518) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 810733699934355484) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 10402988040) (lf 8389369933) (lf 8389369933))) (node (node (lf 9731907719) (lf 3195205) (lf 7969822184643240591382) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 14227767331) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 864777995108745246) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181))) (node (node (lf 711647915559436422) (lf 3309933) (lf 135253889826896) (lf 711647915559436422)) (node (lf 25841409253391) (lf 98965710798900) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104501263) (lf 98967723868206) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413930598572) (lf 1130512369127571492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836387863) (lf 83568118751256) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 95667712540696) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 7896071254737473241142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 1130534361507938372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 9529851918) (lf 1409392645)) (node (lf 846763051944411276) (lf 963869282075574307) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 7896071240443822080028) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 738675560435449868) (lf 778327) (lf 778327))) (node (node (lf 5033517067) (lf 3457359) (lf 134151425392676) (lf 5033517067)) (node (lf 101166211170440) (lf 774702708455473176) (lf 101166211170440) (lf 101166211170440)) (node (lf 12027736550504384708614) (lf 9298122870339612098590) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1130504671606538262) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3342711) (lf 8781397866791225835556) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 116557896908876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 95662746730542) (lf 5839167571) (lf 5839167571)) (node (lf 17181819116) (lf 972868789379727398) (lf 17181819116) (lf 17181819116))) (node (node (lf 100615985504407) (lf 10940022812) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 8265006119719660945432) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 117659958689846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720445433782452286) (lf 1130538759688732742) (lf 1720445433782452286) (lf 1720445433782452286)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 91269397528596) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 105564055633984) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516151) (lf 9298113862040845713436) (lf 516151) (lf 516151)) (node (lf 12987084341976316444752) (lf 1098963530625744908) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9887797121270128132100) (lf 3473751) (lf 15838576688) (lf 9887797121270128132100)) (node (lf 1417261) (lf 85771571265564) (lf 1417261) (lf 1417261)) (node (lf 114362498449544) (lf 9297969755648862617644) (lf 114362498449544) (lf 114362498449544)) (node (lf 197919140266084) (lf 11141341222) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801155093) (lf 3506559) (lf 9076897081329353392216) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 7084252369413516525592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 7084369478396991160372) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 118757658394672) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900678) (lf 1134996726899245086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 8265105198911463276568) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 123158187999296) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 138005219033192) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 91269531746326) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 123156241842252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806492703664705601584) (lf 95668115193886) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581))) (node (node (lf 43433863536651) (lf 3490145) (lf 129755526299716) (lf 43433863536651)) (node (lf 130303739125901) (lf 864785696119324716) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 954857684640301100) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 1269864) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108257235077) (lf 116557896908867) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 6641602569237720039448) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1135006070465986612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 138001058168888) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84628054252196339615170568) (lf 94568939372588) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516139) (lf 774704903049543708) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1008923970718318670) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 90169080578056) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 108860778528776) (lf 90117)) (node (lf 101715094462601) (lf 1008900885470511148) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 117661971955796) (lf 2056395) (lf 2056395))) (node (node (lf 13355901063) (lf 3473723) (lf 114359276273686) (lf 13355901063)) (node (lf 12148056197) (lf 622659) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151800) (lf 8264952079822667284510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1098963530759962638) (lf 1925351) (lf 1925351))) (node (node (lf 9961593105863866925062) (lf 3260771) (lf 118760544075846) (lf 9961593105863866925062)) (node (lf 846771849111306380) (lf 1135001673762045996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 11543363628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590572) (lf 16509747227) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283269) (lf 138549405024380) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254355) (lf 7896161325630509187124) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 891820483057057819) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335431) (lf 3473693) (lf 9396092940) (lf 1335431)) (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 98966515908636) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 828747552714588168) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907717) (lf 3211591) (lf 972859989864153110) (lf 9731907717)) (node (lf 15503646887) (lf 14362632278) (lf 15503646887) (lf 15503646887)) (node (lf 11953940565911115702338) (lf 954849988058906654) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 972862741596012564) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3342703) (lf 134154915053656) (lf 79724190736521)) (node (lf 91277957943850287122169894) (lf 864791193677463606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 7822239238048180518958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 1071946881670430756) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327047) (lf 1134996726496591896) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 8264952076524132401176) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 963870381587398710) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025498824769596) (lf 936857584546742342) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 129751902421006) (lf 4630814725)) (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 954848888547278876) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3162451) (lf 114360350015526) (lf 11476787339)) (node (lf 1400875) (lf 83572548010008) (lf 1400875) (lf 1400875)) (node (lf 14027382981) (lf 7084333445201925619756) (lf 14027382981) (lf 14027382981)) (node (lf 7449927719) (lf 936833944711200790) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3391869) (lf 9076689898154307928120) (lf 12013707411)) (node (lf 3691421747) (lf 138548129792078) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1135002771931103278) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 963853888912982040) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 954868679756578880) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657838145) (lf 1107999867945271376) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 118757188632596) (lf 2617319431)) (node (lf 417827) (lf 1008911876090257472) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 138548935098396) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1130485979371716622) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3359067) (lf 107764488110136) (lf 95117487743109)) (node (lf 59926403964941) (lf 774706006990356510) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 7896026213243641315372) (lf 5167996939) (lf 5167996939)) (node (lf 24160051300) (lf 16845832248) (lf 24160051300) (lf 24160051300))) (node (node (lf 83418980840616371454885892) (lf 94568939913260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 85772107743256) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 9297978767246163886132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 130852286480432) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 878297596391964716) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 6346391615862070296604) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 1008922871206674508) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 1130537662861443182) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 129751499767816) (lf 548871)) (node (lf 119309428007061) (lf 11543273516) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 783712102304301084) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 123159664394326) (lf 6510321749) (lf 6510321749))) (node (node (lf 1188963496369373188) (lf 3375425) (lf 130851950936086) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 639011) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 819741998700740638) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 16845537300) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387275) (lf 3211625) (lf 135253218738246) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 95667175931950) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806795) (lf 9298113870836938735660) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484331) (lf 17181925504) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230218758660702340) (lf 783709901133471768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 6715398552731947221016) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 117659824472116) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805189939383) (lf 936856485035114564) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335443) (lf 3408159) (lf 140746884644876) (lf 1335443)) (node (lf 10478164980977407000588) (lf 864790095440904244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 7896026204447548293148) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232471708) (lf 1071941932593037320) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1122437) (lf 3342663) (lf 9445840933719586553878) (lf 1122437)) (node (lf 127005338427527) (lf 15033172035) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295801989) (lf 954849988058923038) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933))) (node (node (lf 936828446616682632) (lf 3277173) (lf 16509747304) (lf 936828446616682632)) (node (lf 105015105872015) (lf 1135007171320184886) (lf 105015105872015) (lf 105015105872015)) (node (lf 184724396580942) (lf 9297978763947629002798) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040911023) (lf 137999849750566) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 810733698323603484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 819738700300075032) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1008906378532208694) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 138001997692998) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 140747018862606) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 954863187500105782) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 954848888547295260) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 936833944040112140) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3391829) (lf 135251071254566) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1134990678645768216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027382921) (lf 95669054717996) (lf 14027382921) (lf 14027382921)) (node (lf 16577847527) (lf 1130533258909286422) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 972885278631592004) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 15033565280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 8265096203806836424750) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1130537658029604902) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 86866653634590) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 963853888912998424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 954868679756595264) (lf 14564384981) (lf 14564384981)) (node (lf 141304224555201) (lf 1130538760896692312) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 135249863294996) (lf 4764852231)) (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7084324430306089467934) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430691536) (lf 747682759824424974) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 774698310208405636) (lf 3490139) (lf 129754720993336) (lf 774698310208405636)) (node (lf 59926672416781) (lf 86871082893342) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 864785691555921964) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 13288128539) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 98965710602275) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 6641539518842936737816) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 7896071253637961613364) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 138005219033136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759285257) (lf 864785697394393132) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 711654508266242076) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 14362001484) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1153055653616320539) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 140746616209416) (lf 77978150488493595035746308)) (node (lf 7969822186296669536392) (lf 95668450983982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 9297942725255005323292) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 138005084799003) (lf 6241820749) (lf 6241820749))) (node (node (lf 145137145552900) (lf 3506497) (lf 7305658333195195957270) (lf 145137145552900)) (node (lf 10846928735012479320070) (lf 963886874261880899) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 100066161770526) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 137998641790996) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3178861) (lf 129756331606096) (lf 96217938911371)) (node (lf 26941189316623) (lf 1135002773273673774) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 138550008840236) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 828752501791981604) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 864780748853870616) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 7822203197156533583896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 864791189114060854) (lf 52232641372183) (lf 52232641372183)) (node (lf 1112522164304265398) (lf 107762542248004) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 7969669057857863204878) (lf 1409359877)) (node (lf 103914386137229) (lf 98961147322420) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 864776895462899740) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 698139315498287116) (lf 794719) (lf 794719))) (node (node (lf 1253513) (lf 3490125) (lf 114360215797796) (lf 1253513)) (node (lf 11208532105) (lf 16912449603) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 116558836432926) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 738675561106538518) (lf 15369543845) (lf 15369543845))) (node (node (lf 114358941221000) (lf 3252619) (lf 135255903092846) (lf 114358941221000)) (node (lf 1071952929991475342) (lf 12886081600) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712273) (lf 7896071250339426730030) (lf 1712273) (lf 1712273)) (node (lf 17248936145) (lf 1130512369261789222) (lf 17248936145) (lf 17248936145))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 9297978751853001097240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 8265096208204882935862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 1098987171132375110) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3522861) (lf 9076897040647423164430) (lf 13221601413)) (node (lf 999886538786652302) (lf 12215148598) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 532543) (lf 7896161312436369653788) (lf 532543) (lf 532543)) (node (lf 12987084341976450695256) (lf 1130533258238197772) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 42334217674757) (lf 3359063) (lf 13959299120) (lf 42334217674757)) (node (lf 11745452171) (lf 810733704497758236) (lf 11745452171) (lf 11745452171)) (node (lf 14564237449) (lf 7822230229749414133804) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 3408255) (lf 9076770976141740277840) (lf 46731190509587)) (node (lf 12282388627) (lf 6420169582758764707864) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 9298122879135705120814) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 108862053597232) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 10603487262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 8265096191712208519192) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 116561118134336) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 134150821412968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9002983966861419020308) (lf 9597689991)) (node (lf 10773132750418740527108) (lf 116559171977292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568176) (lf 6641611579735509680158) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 1130511268139532302) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 3408225) (lf 114362363281476) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 783720902826508332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 105564659515436) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 13959913552) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 10939924556) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 86871619387416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 954862082686812212) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 936849887965347896) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330428896601853558792) (lf 94563100811308) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516157) (lf 9297870667660967264284) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1008922871206674510) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 82472499068936) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 81373255860236) (lf 1335429)) (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 810733700068573212) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 16845438984) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778631) (lf 3227973) (lf 9076626829067826954262) (lf 10268778631)) (node (lf 12282355879) (lf 14228414548) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 7896071241543333707806) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 891797948303196180) (lf 7047258149) (lf 7047258149))) (node (node (lf 783705509597364358) (lf 3211631) (lf 140751448047696) (lf 783705509597364358)) (node (lf 61026049810447) (lf 98965710815284) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 9297969756748374245422) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 972867689868099620) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 954852741401444376) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 9297942723055982067736) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 1098986071620747332) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 108861181181966) (lf 2483134469)) (node (lf 990878240020267148) (lf 1008905279020367907) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 8265006121918684200988) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1130493675819008012) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 3539279) (lf 135250937036836) (lf 80396297311661228071944203)) (node (lf 12349391012) (lf 783709907710230552) (lf 12349391012) (lf 12349391012)) (node (lf 15503909063) (lf 123155906297886) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 882790749182656534) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570207763) (lf 3449251) (lf 9445480653445977653284) (lf 5570207763)) (node (lf 35737416622125) (lf 1179724) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 954858784151928878) (lf 5704933395) (lf 5704933395)) (node (lf 15973843152) (lf 1130522264866586662) (lf 15973843152) (lf 15973843152))) (node (node (lf 118208171548823) (lf 10469531676) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 105563317338136) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9298122883533751631926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 114359612014672) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 7231862348606289805445) (lf 3522863) (lf 9932505108) (lf 7231862348606289805445)) (node (lf 1335331) (lf 105558217089088) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 8265105201110486532124) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 1130537656284774412) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 86321394720907) (lf 3490135) (lf 15972810800) (lf 86321394720907)) (node (lf 26941055131685) (lf 85771571281948) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760544960648) (lf 7084369473998944649260) (lf 118760544960648) (lf 118760544960648)) (node (lf 197919140266084) (lf 16845684774) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 29139004465157) (lf 3539327) (lf 9445831962804215513176) (lf 29139004465157)) (node (lf 1482805) (lf 702645109854011416) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 819754093462863924) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 10402725936) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026205551422750854) (lf 1134993975838007326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 117657945423896) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101272217) (lf 138551351017536) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 1071986464089030764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10066722838) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 123151745384515) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705568816) (lf 9297942726354516951070) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925349) (lf 972862741193359374) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750407) (lf 3514795) (lf 134153572876356) (lf 25840603750407)) (node (lf 103915460010125) (lf 94567664287788) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 11543347244) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 2056296) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136316053) (lf 123156242235488) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7084324427007554584600) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 954862082686828596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1071957876786708536) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 94563235029036) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516123) (lf 7822194192156302082076) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 14362001486) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 91268592222216) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 114358336749576) (lf 548869)) (node (lf 119307280507017) (lf 1008900880973979692) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 6641611578635998052380) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9298122900026426048596) (lf 1663131) (lf 1663131))) (node (node (lf 13356032135) (lf 3506491) (lf 118757322850326) (lf 13356032135)) (node (lf 15369412773) (lf 138549404860492) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151800) (lf 98966650126366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1107970730014720014) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105864873598986) (lf 3309923) (lf 13288407110) (lf 9961593105864873598986)) (node (lf 1062952877763674276) (lf 819750799357165614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 1135001672419491884) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 16846340214) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6641530511650192507012) (lf 138548129792067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 94568200896536) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 8265096207105371308084) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 891820488761327684) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597575) (lf 3490077) (lf 129751768203276) (lf 1597575)) (node (lf 1269899) (lf 1135002771931029550) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 819740899189112860) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 882790748243132424) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731907717) (lf 3227975) (lf 9076770944255903072278) (lf 9731907717)) (node (lf 15503515783) (lf 14362001475) (lf 15503515783) (lf 15503515783)) (node (lf 11953940561512599404548) (lf 963857187447865374) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1130522263658627092) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059469) (lf 3482023) (lf 135254426697816) (lf 114908697059469)) (node (lf 91277957943850287122169870) (lf 100065222443062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1098968479434702884) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371463) (lf 1134990677303123992) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 98966247473176) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1008906378532192310) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025498287898684) (lf 972886381565771846) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 78582687194285503361908741) (lf 3309863) (lf 130851414065166) (lf 78582687194285503361908741)) (node (lf 10551816850382935736334) (lf 864791194952532022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 963856087936237596) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 882790748511567884) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 3293523) (lf 118758396592166) (lf 13624270987)) (node (lf 3154485291) (lf 83572548026392) (lf 3154485291) (lf 3154485291)) (node (lf 14564253893) (lf 783720898263105580) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1130517865746268182) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3416479) (lf 7969930289725995352120) (lf 14161191059)) (node (lf 3557187603) (lf 14228258900) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 11677581358) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 1071947981182058534) (lf 7852679251) (lf 7852679251))) (node (node (lf 118208171532435) (lf 864777994370547742) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 10201169944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 963875879145537600) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926889394241) (lf 1130538760359821392) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 9932963860) (lf 4764803079)) (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 6420241643651337650206) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 9529679886) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293082253) (lf 3391835) (lf 114361557975096) (lf 95118293082253)) (node (lf 33538393350181) (lf 783713206245113886) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181295691) (lf 8264961094718503436332) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 13153894427) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657363) (lf 94567664214060) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412501) (lf 9297861658262689251352) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 864790089602433076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 134150821412912) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 810742501865848876) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 6715326497336932417564) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 14227767372) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 1108016360619688046) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 130851011411976) (lf 155659)) (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 7822203199355556839452) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 138552827412566) (lf 6510321741) (lf 6510321741))) (node (node (lf 145136138895364) (lf 3408193) (lf 134150485868566) (lf 145136138895364)) (node (lf 125905692565637) (lf 1335374) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 819741998834958366) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 738675560972320788) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 3228009) (lf 140750776959046) (lf 87420906365063)) (node (lf 1433647) (lf 954858788178526254) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 8265105209906579554348) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726061) (lf 747687708499165220) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 810737553325326360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 7084333434206809341976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 9298122882434240004148) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259798) (lf 972885277557686299) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 81373390077966) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 864790088998453300) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 8264961085922410414108) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1098963530357309448) (lf 1826911) (lf 1826911))) (node (node (lf 10268844169) (lf 3375437) (lf 91270471270436) (lf 10268844169)) (node (lf 127005875298439) (lf 1135030262339436640) (lf 127005875298439) (lf 127005875298439)) (node (lf 15369543813) (lf 1008893184392675358) (lf 15369543813) (lf 15369543813)) (node (lf 15906676901) (lf 1130537656821645332) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3309941) (lf 17180917864) (lf 936828446616682632)) (node (lf 131403384938639) (lf 105562780565568) (lf 131403384938639) (lf 131403384938639)) (node (lf 184724396580940) (lf 864786791067549742) (lf 184724396580940) (lf 184724396580940)) (node (lf 131407344877742) (lf 882796796832153638) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546408279848181766) (lf 810737553593761820) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161703) (lf 7896026202248525037592) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976533143) (lf 12214452278) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131196) (lf 1062958374113345606) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 7969885230639977381902) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 954863182198366262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 963856087936253980) (lf 4362592311) (lf 4362592311)) (node (lf 70925010280529) (lf 972862741059141644) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 24740957888523) (lf 3424597) (lf 140748629475366) (lf 24740957888523)) (node (lf 11745468587) (lf 711654512695427100) (lf 11745468587) (lf 11745468587)) (node (lf 14564253833) (lf 9297942734051098345516) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1071941933532561430) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3539325) (lf 972886378143219782) (lf 1220629)) (node (lf 12282405043) (lf 16912613500) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 116559910174766) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1107976778201088038) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 954852741804097566) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1008889885857792024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 963875879145553984) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248821441) (lf 129752774836328) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 140747421515796) (lf 2617434119)) (node (lf 1351717) (lf 1135012667535679552) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 774706002561171486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843877) (lf 1130494775464869902) (lf 843877) (lf 843877))) (node (node (lf 774704907479523466) (lf 3539291) (lf 135252279214136) (lf 774704907479523466)) (node (lf 59926403915789) (lf 86871082909726) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 864785691690139692) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 13288824902) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670547) (lf 98965710725172) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 6715326495137909162008) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 8265006135112823734324) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 882806692436803640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945329673) (lf 864785690951942188) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 7895918118056491204636) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 15033172044) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 78074452492296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 7305658325498614562824) (lf 1106053)) (node (lf 972878684850667656) (lf 95662612439086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 6715425576528734748700) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 698134917183275016) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432583) (lf 3522881) (lf 1107967979624464406) (lf 84122371432583)) (node (lf 10847144912193109418018) (lf 1008922875703066708) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 9297978755151535980574) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 828747553519894548) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3195245) (lf 130855843250256) (lf 96217938911367)) (node (lf 61026184060967) (lf 819754097892048948) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 6715425586424339398702) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484269) (lf 882795697320525860) (lf 16980484269) (lf 16980484269))) (node (node (lf 17044108140551) (lf 89620398833688) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 7895990173451506008088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 864791189248278582) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805122822326) (lf 1062957274601717828) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 9076473702282449567758) (lf 2483101701)) (node (lf 121506572181645) (lf 954862087988478004) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 864776895597117468) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 698140415009931276) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3359055) (lf 118758262374436) (lf 1006739467)) (node (lf 12416508041) (lf 702645114417414168) (lf 12416508041) (lf 12416508041)) (node (lf 47834057990151) (lf 9298113863140357341214) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 747682760361295894) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3277175) (lf 135256305746036) (lf 1204243)) (node (lf 1071961176664260750) (lf 1135012668878323776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206673) (lf 8265006131814288850990) (lf 15101206673) (lf 15101206673)) (node (lf 17248919761) (lf 936839992360697894) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879251) (lf 1008895937198424092) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 864774696439644184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 116560447045686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720445434319454302) (lf 1130537660177088582) (lf 1720445434319454302) (lf 1720445434319454302)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 82473304375316) (lf 11074183301)) (node (lf 999903581552459926) (lf 12214362166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 8265096193911231774748) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695248) (lf 1071941932861472780) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 42334217805837) (lf 3408215) (lf 14496235568) (lf 42334217805837)) (node (lf 15772016811) (lf 819740903752515612) (lf 15772016811) (lf 15772016811)) (node (lf 14564335753) (lf 8264952087519248678956) (lf 14564335753) (lf 14564335753)) (node (lf 15503777959) (lf 1130538756467507222) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3441023) (lf 1098992666073170000) (lf 29139004497941)) (node (lf 16308953267) (lf 6641530511643681980440) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 123156980039726) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 114359611818032) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 116558433779736) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 8265105220901695832128) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 138005084799080) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 9076897043945958047764) (lf 10134560903)) (node (lf 10773348927599370608674) (lf 116553870311491) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 96718788228421268288241712) (lf 783713201681711134) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942147) (lf 891797947900542990) (lf 942147) (lf 942147))) (node (node (lf 25840603750411) (lf 3440993) (lf 118760409858116) (lf 25840603750411)) (node (lf 90673421238057828838834188) (lf 810742500590780460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 9298023798844391161900) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 14496235547) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525703317) (lf 9664299075) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 9297870665461944008728) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 1008905279020564532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 1130517868027969592) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330573011789929414664) (lf 107213927055404) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499739) (lf 6420241642551826022428) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 14227767374) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 90169349013516) (lf 1597573)) (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 7822230220953321111580) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 738675560167014408) (lf 8389369885) (lf 8389369885))) (node (node (lf 10268778631) (lf 3293509) (lf 891795196571336726) (lf 10268778631)) (node (lf 11745419399) (lf 14227767363) (lf 11745419399) (lf 11745419399)) (node (lf 55531042086981) (lf 8265006123018195828766) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117))) (node (node (lf 783713206245908618) (lf 3244399) (lf 14496366680) (lf 783713206245908618)) (node (lf 34637770711055) (lf 954862086713409588) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 7084369475098456277038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 90170356203556) (lf 7449960527) (lf 7449960527))) (node (node (lf 30238650327059) (lf 10200834072) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796951) (lf 6715425574329711493144) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 105565330604086) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 1130537660042870852) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 114358739402766) (lf 4630618117)) (node (lf 990895282651873428) (lf 1008905279020490804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980123837) (lf 105563585773596) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 747682759690207244) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3178833) (lf 140748495257636) (lf 9597722763)) (node (lf 11141415048) (lf 810731505474502680) (lf 11141415048) (lf 11141415048)) (node (lf 14430036103) (lf 138549069316126) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422740499) (lf 3187075) (lf 1098992666072973360) (lf 3422740499)) (node (lf 167129056133164) (lf 138548129792076) (lf 167129056133164) (lf 167129056133164)) (node (lf 7718232147) (lf 963865983540887598) (lf 7718232147) (lf 7718232147)) (node (lf 140753462198480) (lf 91269867831334) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 100615582834823) (lf 774708756708950046) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 9298023787849274884120) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 1130533262801600592) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3178801) (lf 101165002326036) (lf 1105927)) (node (lf 303139) (lf 954868679756505152) (lf 303139) (lf 303139)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 141302345490641) (lf 1107970729880502284) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95117487743115) (lf 3539287) (lf 16375513136) (lf 95117487743115)) (node (lf 26941055131661) (lf 954848892573876252) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761216065672) (lf 819749695282135084) (lf 118761216065672) (lf 118761216065672)) (node (lf 197919140266084) (lf 1269808) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46731190509573) (lf 1335363) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638579237) (lf 702645109988229144) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 7822239241346715402292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300533) (lf 16845176880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1253401) (lf 783720896249823267) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 9298122867041077215256) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 123151745400908) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 1130534364192292972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 101165136543766) (lf 11208351879)) (node (lf 12148121765) (lf 123158389325900) (lf 12148121765) (lf 12148121765)) (node (lf 11806492703664571351088) (lf 7084360459103108497438) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990885) (lf 85221681463310) (lf 1990885) (lf 1990885))) (node (node (lf 43433863536647) (lf 3539297) (lf 135253084520516) (lf 43433863536647)) (node (lf 130304812884133) (lf 94567664304172) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1135001672419475500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 15838961772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626117) (lf 1335440) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 774702703892070424) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 1008905279020580916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986896983) (lf 1130534360702631992) (lf 7986896983) (lf 7986896983))) (node (node (lf 84122774184073) (lf 107213927071788) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 7895981168451274506268) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1135024762163740750) (lf 1728715) (lf 1728715)) (node (lf 3457291) (lf 9127198728) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 118756383326216) (lf 90119)) (node (lf 119309428007063) (lf 11543085091) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 6715398554930970476572) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 123159530176596) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7305658333200028598407) (lf 3522875) (lf 10067181590) (lf 7305658333200028598407)) (node (lf 15369281669) (lf 138546787221571) (lf 15369281669) (lf 15369281669)) (node (lf 140750441922748) (lf 9297969747952281223198) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1130538755930636302) (lf 1892547) (lf 1892547))) (node (node (lf 9961593105864873598982) (lf 3342691) (lf 129755660517446) (lf 9961593105864873598982)) (node (lf 1062944631225090188) (lf 864786795630952494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 7896161321232462676012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845393964) (lf 17180917787) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7822122132367603810436) (lf 734172511369134104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 9297933715856727310360) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 116560312827956) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 1130512371275055172) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1204363) (lf 3522845) (lf 134149814779916) (lf 1204363)) (node (lf 1286173) (lf 1135014320159031342) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 819740899323330588) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 891797947497889800) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778629) (lf 3260743) (lf 1107967979624923158) (lf 10268778629)) (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 1008893184392658974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 85222084116500) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3178869) (lf 140751984918616) (lf 114908697059465)) (node (lf 96218744414351) (lf 954863186225037366) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 8264961095818015064110) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503516619794991923246) (lf 1107975678689460260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47832447049751) (lf 774708756574732316) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 9297969744653746339864) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 12214435894) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088509751603462204) (lf 1130522267014070342) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 134149948997646) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 100060658950198) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 10469605404) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 891797947766325260) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624500363) (lf 3342675) (lf 130853024677926) (lf 13624500363)) (node (lf 3020251147) (lf 954846693550620696) (lf 3020251147) (lf 3020251147)) (node (lf 13356277897) (lf 783720898397323308) (lf 13356277897) (lf 13356277897)) (node (lf 7986798631) (lf 1130522263792844822) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3441021) (lf 9076770962947600744504) (lf 12013723795)) (node (lf 7717953587) (lf 1135023663994601556) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 1135002771931119662) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 1130534359494672422) (lf 7986896979) (lf 7986896979))) (node (node (lf 118209782145171) (lf 89620801486878) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1134990677303197720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937112) (lf 12885524544) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17249050849) (lf 138003205652568) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543626759) (lf 3277107) (lf 129752305074196) (lf 1543626759)) (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 6641602572536254922782) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 10403037198) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049477) (lf 3440987) (lf 118759604551736) (lf 95118293049477)) (node (lf 26941055082509) (lf 810734804009386014) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 100067101294636) (lf 5302214667) (lf 5302214667)) (node (lf 7449960523) (lf 13154607172) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190675) (lf 107213927612460) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 6346391613663047041048) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 864790089736650804) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 138005084799024) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945346057) (lf 810742495423397932) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 7084261378811794538524) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 1135023662652096588) (lf 680011) (lf 680011)) (node (lf 3424517) (lf 1130538762373087342) (lf 3424517) (lf 3424517))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 134149546344456) (lf 286739)) (node (lf 972861642219094152) (lf 1135001675037114412) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 7895990175650529263644) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 138553498501216) (lf 8389402717) (lf 8389402717))) (node (node (lf 1188963496369373188) (lf 3440961) (lf 135249997512726) (lf 1188963496369373188)) (node (lf 8412526040113556504708) (lf 639043) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 7896026205547059920926) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 747682760227078164) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 3309929) (lf 118761215164496) (lf 96216999387271)) (node (lf 26941189349415) (lf 963865987433283630) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 117659287601196) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639725) (lf 90170355744804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 819744752580083736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 783709903146827800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 123157382692916) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259766) (lf 972885282054144068) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3473695) (lf 82472901722126) (lf 1089541)) (node (lf 10478164998020038606860) (lf 98961147199523) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 100066027552796) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1107970729612066824) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268844169) (lf 3391821) (lf 11006246948) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 1135030259721961539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 10603839518) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1130538756333289492) (lf 16443547845) (lf 16443547845))) (node (node (lf 114358941237388) (lf 3162487) (lf 134156257230956) (lf 114358941237388)) (node (lf 855780147877691534) (lf 105562780581952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843409) (lf 864786791201767470) (lf 1843409) (lf 1843409)) (node (lf 17248936173) (lf 1130511269750145062) (lf 17248936173) (lf 17248936173))) (node (node (lf 84023517546408279781031942) (lf 864776894858919964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1135007169977630774) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 1071965573368102982) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 9076689875064563744782) (lf 10000375941)) (node (lf 105014031999119) (lf 1008906378532118582) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 1008892084881047580) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471084095537232) (lf 85221547245580) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 42333143932939) (lf 3473749) (lf 12348489776) (lf 42333143932939)) (node (lf 11611234443) (lf 774704907478728732) (lf 11611234443) (lf 11611234443)) (node (lf 14564335813) (lf 6715425585324827770924) (lf 14564335813) (lf 14564335813)) (node (lf 16040911015) (lf 1130534358420930582) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 3359103) (lf 1107994367903989830) (lf 15944596496403)) (node (lf 12148170899) (lf 5829873772398985314328) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 8265105211006091182126) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 954849988058832926) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 10201186328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 12885540928) (lf 15101272279) (lf 15101272279)) (node (lf 141304157438144) (lf 130852286480488) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 7969876226739257507860) (lf 4764917767)) (node (lf 29140078338053) (lf 5235114051) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 94568603549726) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 85221681004558) (lf 876645) (lf 876645))) (node (node (lf 774704907278172292) (lf 3318163) (lf 140749837434936) (lf 774704907278172292)) (node (lf 90671650296583557193433100) (lf 954849992085504030) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 7822284272944942678060) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 16845946950) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 105562780491840) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 711652309108768792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 105565196386356) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 1130511270958104632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48932092846101) (lf 878307491996762156) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 8264852999531353325596) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 16912449612) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 81372987424776) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 891787499989942280) (lf 1138821)) (node (lf 972878684850651272) (lf 107214061273134) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056371) (lf 7084360458003596869660) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907719) (lf 3547567) (lf 7305739397988488773654) (lf 9731907719)) (node (lf 10847144907794593103878) (lf 1008922871206674499) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 864777994974527518) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 134154378182736) (lf 6420178585566483398790)) (node (lf 61026184060943) (lf 864790094165835828) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 810743595539005486) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 83567984533528) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 8264925054926368129048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 7822284278442500816950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 1071964473856475204) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 91268994875406) (lf 4630585349)) (node (lf 121508719730829) (lf 954862082686738484) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559221) (lf 7822284264148849655836) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 10403020812) (lf 6376054863) (lf 6376054863))) (node (node (lf 5033287691) (lf 3408207) (lf 129753378816036) (lf 5033287691)) (node (lf 12416491657) (lf 711652313672171544) (lf 12416491657) (lf 12416491657)) (node (lf 12027736546106338197510) (lf 117658348077086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 85222217875478) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3309943) (lf 140753863966836) (lf 1543675923)) (node (lf 1071961176664227982) (lf 9664315468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 105564793733166) (lf 1728595) (lf 1728595)) (node (lf 140753462198480) (lf 1130517866820010022) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 87421443301511) (lf 10469269532) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 864774696573861912) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 8265105215404137693238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720445434319323198) (lf 1107994370387132486) (lf 1720445434319323198) (lf 1720445434319323198)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 90169885884436) (lf 13221666949)) (node (lf 999903581552459918) (lf 1135007169977540662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 116558702215196) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450662480) (lf 1130534357749841932) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 9887652997285959254020) (lf 3424599) (lf 852016) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 864776900026302492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972891882010476680) (lf 98967589650476) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108016365720617126) (lf 11007123492) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46731190542357) (lf 3473791) (lf 1108004263508639832) (lf 46731190542357)) (node (lf 16308920467) (lf 6715317487938654404632) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 138550143057966) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 138002668585008) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 10603749406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 9298113859841822457880) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 117660629778496) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 135250333057128) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 90170020102166) (lf 11208302727)) (node (lf 10773348923200854310916) (lf 117653516156995) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664705601592) (lf 8264925058224903012382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794827) (lf 3473761) (lf 13154189380) (lf 43432789794827)) (node (lf 130303739125925) (lf 819749699845537836) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 94563235102764) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 14496784472) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190661) (lf 13087408204) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 6420241640352802766872) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 12080218164) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 1130522266074546232) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560988180) (lf 94563234840611) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 774704902915325980) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1135023662652096590) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 7305586267904576503816) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 9395634188) (lf 1138823)) (node (lf 1286299) (lf 11677319203) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 7896017197248293535772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045))) (node (node (lf 1122439) (lf 3342661) (lf 9076689879462610255894) (lf 1122439)) (node (lf 15503581351) (lf 1135023665269669972) (lf 15503581351) (lf 15503581351)) (node (lf 46734412128261) (lf 105563719991326) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637))) (node (node (lf 783713206245908614) (lf 3260783) (lf 129756868477016) (lf 783713206245908614)) (node (lf 61026049777679) (lf 12080775220) (lf 61026049777679) (lf 61026049777679)) (node (lf 100948774286038799349235726) (lf 819750794793762862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960495) (lf 1062939682415673380) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830836371475) (lf 10939990040) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508531) (lf 810731501045317656) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881943) (lf 9298023804341949300790) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072701) (lf 1107993270875504708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 118756785979406) (lf 2483200005)) (node (lf 990895282651873420) (lf 12080930868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 9298023790048298139676) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 85221546786828) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476770955) (lf 3211601) (lf 11140464678) (lf 11476770955)) (node (lf 12349390984) (lf 819738704729260056) (lf 12349390984) (lf 12349390984)) (node (lf 15503777927) (lf 6641611587432091074604) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 891797948437413910) (lf 7986864231) (lf 7986864231))) (node (node (lf 5570224147) (lf 3219847) (lf 1108004263508508720) (lf 5570224147)) (node (lf 167130062790702) (lf 116557896908878) (lf 167130062790702) (lf 167130062790702)) (node (lf 5839151123) (lf 1008901980485681198) (lf 5839151123) (lf 5839151123)) (node (lf 17181819088) (lf 137999850209318) (lf 17181819088) (lf 17181819088))) (node (node (lf 118207768879239) (lf 774706001822973982) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 83568118824984) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 138550679928886) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658067553) (lf 1071971070926241872) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 107762072190996) (lf 1006706695)) (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 516127) (lf 9298122869240100470812) (lf 516127) (lf 516127)) (node (lf 141302345474265) (lf 1130538755796418572) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293049483) (lf 3178841) (lf 16509747248) (lf 95118293049483)) (node (lf 59926672416811) (lf 10470162460) (lf 59926672416811) (lf 59926672416811)) (node (lf 118761216049288) (lf 819749695416352812) (lf 118761216049288) (lf 118761216049288)) (node (lf 197919140266084) (lf 2056240) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 46732801187861) (lf 107212585435160) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 8264961099116549947444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 129752774836272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 783720904101576748) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 123155503644696) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 639052) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 1130537662727225452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 107762206408726) (lf 13355835527)) (node (lf 11611185285) (lf 622627) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744825) (lf 810734799445983262) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 1071941932995690510) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 3162467) (lf 140750642741316) (lf 43433863667727)) (node (lf 130303739076749) (lf 954857688666898476) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 954857684640317484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 59930162339885) (lf 15973179502) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117108525670533) (lf 1179715) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 774702704026288152) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 12080234548) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 1130537659237564472) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094462613) (lf 954857689941966892) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 8264916049926136627228) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 15033172046) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 101164197019656) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p39673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12343518555094d16de2db85f50b714b462e692cf8a8616d2966c74b0d5e1a42965c557094d4afe1d792be9223222448886daa5931b142ca84b8a58f4a9403287f9921e023c1e6c8ef0ff10f2e1e5840b07994b1602381232525491e12e9246a57f097c95f480592662012961c019002a0742960c01503a54afe35e806d05310e5e490881287270e5c2018392a57b0874319845f0f6e45d412452bb8c3e4ae63218662a56f06ec32385b4a1cf05d431385789ae333646b8843319a133662148423084a33620ecc1d920ba07b487341d983d607c483141d583b200840ea52b588a218d491952b382820612958c75f18ad1de630f85d50cc51dd63bc867d0ee94abe310852f255b1f1c33352ab85e64aa64a4884f924a213a953c23b02824642429c89710a54a9635d86dea5471acc14752a18e961abc3b94257880e10043228256a53f0ee41db841e855f11a423582aea53b119c1e2529b8282074a42bc85706494a66444891084ef097401d82ed04ed4a5e0a0818aa52b06041c85293817a03aa3cac7990f9d1e463c886850f29469611091a50c0d4a160b69284a523099c947c6d3055d4a3623191f28cd7125430f84ae8cd319ac2f58668a517256c443c3ff112e221a944c3b512aa21ee49d887aa50f125435784af0c4e15cc23e52858c4e11f211fc21f047d4a0e3228662a50302f4074527f844a087c07445458a8a1d5a494c93f125149f605e811886f30de40c2527b84d20b3c016525980ca496293cd17107de061293bc3a3053149d62318480a4e7008c34844b7891e12da938c48f00e212e2495c921125549be1a6841ea4db099c3678690a4d70a64934c11f0fe1499e0468837906e499649f87f2a4c72434430c93310c1498636e829724bf047c484525d927a217292dd24d1179496624784b7011a495e450893d0fe1495601080270231494e166832ea4a31574927c947119b24ec46647518d221e6c3a886069287113c23a47e592861f944798652894b1234252524d927a2282925c25d04ed1d363cd874ca493123434c84a48e9b1d34303524786ce1a6c01f8278a48b1a6436f52438ede1eba920c141030d48fe270860d09fd03c60dd864704b103b6076801701e1461e2349186a46748cc329523d843a115c0cb8248a477087422d80ff049548862279220a4731dac3b28690a46f10cc38087a4a46b1954919c4790a0f23e447d889284ab088412a45018a021784283459b8b361ec63f4882c8917086c32985590459063e3cc87af0f621d2c35486908313062400c818e8913122c20084888faf009c010864702311f5600987d70fa9130604184c0a4631954917c7b9245b253c478481992762062260c4970b5e1b44260522b8d6e1b82914c69b04ed489e2b785dca44b0d5420f5223869a0f1a910c42908f1487e01381d2a43b24f44845203843e480a90dc14103ad486624a826500b200b290bc54f0b8d485635584aea427483c36f492d859a0c0a3efc7df125948467408e7f0c0d483e905890aa41b23bc44e520b927e20da3c9c74b0f2548261ad83f0a40f050c20f5205828220f602a838b03151f8e3f1883c901b1f8c40640c9844a0322470c92111c1480e30384090481480636686d5066147de13f802c905347dc41451858e360cd2417c7eb105d22e68c288b8a3ff099c15751fd828e07428fdc14103a145963119164a3f3111411e51f792a223c28fac17f02da00b20bcc16902f200b28f9c2cd066908f6313823ca3e31b448f7c497098147b68eb8654a3d7125c36a84c0a3d3099c36a82aea3cf10ec24351e5913620064998800a3a710f42434917843e474a45ac9511169202e490880a90eb24cc48b47ef8fde21d28f1c621088647863cc87b0a3bf24fc44c51dd8016000434f8705094a245c499889aa3b723c4469c95111a5476640f88f28fd71fac45c484d928a21328ebd17d11e5475646989511281236e47d88da8fd31fa446b51c5843e47128e9c43b047d474644e88ef1075473e21c91aea39b21bc49d8820a38b18a48e251cb8dbe472644c893f1215471e110822502314716224823ea38721bc49d8946a3830b3419851bf8cf21e3a8dec7ed129546ee06586f3235d46e64a78940a36f10e424051b587de12028d9c3eb22dd0ce61e78413067146c6134826b083d46be1668308a35b01ec08c518f889a463a8d5d19508ed46a6446881f928a207a8d3c27d087e0c0a8d2c14904a921b64a2886ca34714e42cd51a186ee466a8cfc14d0eb215e28cec34d23370b3421f841ea333086c30e822ca32f05340fb5195a2fa22328c9c44102e611f28c8c23f047611040c5518f86860ed28c6c3e70429462e30e87a2a31305ec10b5187844206e412a411f927a20fa08ec11d003e047a47fc95b08ea22563f7889490b71fbc42d47d38fa623fc33b485790ae1ee28c2c92512ad215e4ab892510ad21564a88854a307050401651818442095a8bfc5430af145f64a28942a2f701cc08c5179911645de4a88828a2eb2564418c8fb1061253e4a8894ea2e7032c184517187d245be21b8480a2db0b348b5c43f060945a623c9167929e25444455165888a08fa8b1c6310c6a32ba3f6c7ed1049458658080d5167508f610f8175047911f610f823c88f711f41f9847aa2bf086c30884270459457610e863508a2092232cc0b3042d195e32c85df0cad) (ReplayFast.packedGroup 6 0x118424148bd807a13dc45e5365909e212292dc65310d223ca45ec529117e22f48ef924d24b5229603588df062e22929b1c34d07194d862e18b48a6bf0b543484107a39219b2082c803020e001c082535d8b161e1a9adc573095d4d6605f82d6a6af13ac441535588ca121a8f2c69f016a00f417580d923ca12929a9c57503154d4627a9248a69f101411f534d8d9a47ba9a5c61f0aed211e0348846a487490c91446e1a452047c37052d78d7612dc34c92d6a693242495253478dd223ba9a2c39903ad05be0b7814a928b00f44a253438e964cd29a0c6a3094d4cfe0cd84b8a67b1a64482532388020f3a3ecc7d902054bf621d847ca5cf119412852e5a5aa19b2966c46904a120161a7814a8fb320143ec48c18bee198a371c8c111351b86484866d8dc619b437052c98c8a094a953c50f16813c6678b8f190c0d0ce62338338a4c3104c1e7525b894a19b425b5243a4be491291fc6bb096d48a60349322a3231af414b518f88fa03ba295c6bb096e496c295495185ba0d7c3fe494589ee492249fc467078d24f606d802c908f4cf43648313108d24ee3e68488926b19148c049338c46110411f49258c4608ea423c8ab108e0a5a405c80b0025122e308848a9243087c9534907843e4642482c6bd24c1240e36092e491f7017c99148f980c64b9a477c495259923b603892fc91d7123c964437982860de2474c25d2451239e3cc924291cb149c91f422d843608b2122c21d0489092e10e824a84eb097413a427b84ba09ea139c25d04e509e612e8278845f086c1174231843608c2114c21b045108ae10d822a89471234251489787a6463a126c21d0499092610e8248848f0874123429384be0a4a25cc48f09710a5e12f8296852b097c14a4833912e20ca413c897104d206e44b881a910323ec44048b391f623e2444c8fb11651f9e44487e68fc322243f048079112201a3fdc8890ff5219647788648fbb23bc3ee48a991de22a205dc925017522c649288b0808b24ec022486f927621ba434c94510d11ff64a287fc915f2514457488392a2220a43bc95110ed1f6e49087da91c7248449a48c1926623021a5c93f06950b2e49f82ca8fff24fc3ff4867927a219a3e8c93d0fa119de4838676918f241433b48c5920619da2f4c8ed0bd1230e47385e8910b23a42f4488391c617a2440c8eb0bd121a647285e88a83231c2a0486791861502432c8c50a810ffe44283fe9093220c1ff47fd91020ffa1a5c86506951f9e434834a8fb7219c1a542cb90920b2a05dc7fd017501163f3804480271f6c00947d98fb2004a3e8c7d100251f763ee80128fc31f84009533d8d9201c428784b6a61f087c98748df80d6237a99dc62325054aee2e492baa5d301c497442af84ce0aba951c265254515163cd854484ef1a8413b40f1844203c291dc63f24754ce623191b6a42b125490a5165843e45920a5c22302951d5e3cd875685af09a416b44e9893213a211cc21f047108ee10f823a8483087c120428f84ca0a3a257c495095d1bc63ce86f08f5f1e643d747ad8f321eb23d5c7990f550d66135835884a70884129425984420962128c22104a11ece3cc87b2a31710d48c551e9810a47a299bc413081a0f1a185c1b100590a6635e825f25be0a62183c307080a0c2a90ec041259520fe35d883f243a4a928cec4672339209641283ff11f62212450c35b0315211e4448846907f097c247883f11420a6425c83990afe075a989c5ed26254cd6365878ca4c3097c18a9260a667010492291c925954cc634c92a4a65f23cc465c94511954b2e246869925954cb68d48472a64b123c99247938da60ef43c951eb810647aa995c08523d5129e24684a6a6531a5c36f532784be0a62972c25f11be0c7c972528f8102099c1e1928ea64b162425c52d384be4b4a46bc5e911ae24ec47353238d7a4b9a990c0c10c0d4c7e03f91eea63b1a6497bc6b70db94a6634b92a4a4631d2c35792f6922324443fd4901a5321fea2d5d2690115169e2d585a6801b003408148158c6648c2007c6bf0dca1e1c4988939127e222448088150cee003c0d54915927e2452401c93d10052476499891ca60b0bac34f84fb26094c6e92e833ca61b009c090487f84be4c32409c95110fe0ffa3fbc81312421fda98cc43f07294b9e12f92e6a62f1d2c3c653159112205246fc6c10a3612da2e3c8a1127a15f646f85c68af715ec2f6857ca5bb01c496e53138bd616c2988c439060524de49b8786914b040c40288a4a61f189c11d530d852e0cfc92ed25d107d4c2e202832ea61319f43c6530788c20f142018480901f24f440752e1877e075296ed2e125ba024e12f8092a60b1b943825303870e0622980c57f0f214bfe186811aa5fb123c1d792c925d24b7696e88a88b4f169c30352fb80ca4b8297cc74f083d227649f89010ced1f7e3ef889c925f24f449752f78ae60e1c3bb5277804e03ba049c6c724ed0246048800101254bd62468037094d4bce0ff921aa5e3032c09952ef903e20aa932c2d5083d22669328898a5db08cc0c652eb84be1b1c1d78298a5d3097c3648298a4d7097c0f283a124d60242973c313052d4b9645492dd052d4b8e0279240a5c3123c362858709714b7e4888846a5bb23bc42252db8d2a1b7a96cc6cb0f2e167e345872c8b3b167c2ce8606a5af1b7c96ad24d12114b4e18a82968b73)) (q (ReplayFast.packedGroup 6 0x53f632381bb04a953ee22e872510ad53e623481c904a153de8ec8652a9eb476432a54f38bfa17dc2da54f1849653be4148652a9a71734a6946878d0a1a1c3448777250a00b2a76c29b066553ae33c86830e321ceaa74c0970261539e22487aea9cb14e42e08560a93718a4a4d54c98c525322a6ec42506765372a71c0ad02655386358828ea99718a4a6545e7853a0ae2275c3e705420ae219bc5e709d6157a199c337081a0ccaa6fc175261d52d622094b4a46f1834a1d9236a9bb0b1417954db8de64782440c4e11101536629c8882a9af0a6c1e554d5805a1a3427454d382ea15daa68c46705364cde99b8330a99f188c8c954cd92aa1edaa65c1732993112423e43258e4a0c92a63c6430ba2198aa62c8550641530e2a5814aa983118c8da54bf88761bb2a5ec43d23c152ee21e87cb090d52a6320845f0f0a52a2a45d48b128d52e622f86410f7152de056812aa96b05cc11c544d829a5132a59c463236552c621894030ebe209c4a6949ca95f0b6c1b754ad877602048fd54ab886e1212a54c1a70f7645d4126518581e64612a53c325106221621b1c36304614fee30f93faa94b053411c54a385360cc2a50c7c90911527e35886ad0f65527638086190f4d526e22491e0a933186491b5497889208f2a4ac3fd05b60dc2a49c75f28d552460a6855e8a071384281548f815a0fb410b548d8c86199aa45c8cd0ac15226153929ca90f1c4c3868690a90b114c3db46ed88c21bb2a41c42f0ebe1e8aa31c44728c552060418214a8ff038c06e802ca8fb09f415c547b869a0e42a3cc883119a13ac2ae48819102252aa3bc191079551d615083c4a8e746543d2547189c213f2a36c62328d951be0a68191041d51b68b2847d009e037c0b2802ca8d710bc8e187a2a8d321ec41654638c42518aa33c62308f9517e222945ea8cb151c0a554638f8e50f2a30c7c72891517e31193f0a8bb18fc07f824ca8b710d430e86f30f4951660b98390a8af1ea4182545584fa0e3aa29c439281151462a185b2a89f03948e2544d8eb20e42a25c0e50471512629a8668a88f13842905445829a0e4aa21c17b0721510603e802ca87f026c16043b3861e0ecaa1ec71523c150ee4a588b30c9d50e61c38774a86f020c8fd543586260ec2417c82f0a4150ce3229186a8634aa4178540b8f0a0d0ca05542f887a50229ffc46b27fd50b622f87b7285745d4125542981fe18fc3928521116e22ec3f588691066255c12685910f75509e31e84e11171509639287b8a8470fbc99c542182aa08b28e1d1c306e5507e1f4848891731ee445c8520a83b0e54a0dc413060950660a6822ca82f032c1185415893605342bb5413830211f2a08c88912b1503e4408958a81b23342ae540ba5161eeaa04c463090d501e31192fca80b1e143db53fb8c864feaa01c42b0c260354a00c15f04614ffe0888934a7fb0fbc24453fb8b9219929fcc11106694fde458882291b7236c4ac53f59112252a9f9c4e90c0d4fc6072823e902f207c40b53ef87c612029f6c46107ba45ba9cac1910ef60f2292bc29b065d424e3118916a02b188c11f4ff788c20f942424ff5a1263fdc038806f1fe93fde849901500da3fda849c06100c601948494abb80c61b24047925709712126353939689cf07f494d43ab958a2aec07f8ab6874f017c04542e583d64e5441b8090846b013c0c6821f046a181a05dc25d091e1fcc3f8920b023e493492592e9096e12e417282db07560e9c0d088490faa139c05d518380f6460a9f5c14124314fa63648296a7cf499c9cb53e580fa4daa986c07b261a076a9f1c03524ce4f129f0c64704a94f7e35e93dd8d361b729a0c55b268122168ef806304be00dc34c87d5094e129427386130a421fac44253db8d7a1b7a9ecc6bd24890c7621d848086331a6c01a86bd00be1fcc3f8920b023e23a413c88fb23224c9c1a1842b06320c74425c81310960bca9ebc03326fd4f562d191eea7a70f3404648a18d4e22829e8c64723014f3e09880eca79b107c9e5c74f06b14bb602792eca79323542cb53c78b5a47ba9e2c69b272d4f0e3598059095d4f0623091b2a77f4e1404853bd811a4e161e69384a7771aec01a93b98d364eb216bc2d7083d4ede01b808e8cf71a2c33d8776a76b1a6c35b9213272d4ece01893b180be02329d7c1410706062a9d6c91101194eae1e6890f24554ea60f88090a74f1a6425384a50c2614e49d2c50311622212969c6c325a54e8e36188f8a7431a9c25253998d8600c49cc539f8d8200c42869258a73b0d341e4539b8d86018c9ccc31f0b3b023493482968ad315a42ce51cba39612929b8c073024602f49b8539780760b9c925539580820d9c13c43a180da0e849935393919a230a9c8c34d08ce0f22931c33d24c619b29c7c5eb0b694e3621f91aea71705ec8bf5389836a052a9c3c46322e14e16487866c8a57143c29553838c3e15dc9c0c5f50cc54dfe2ab84a6a6fb242c36e487f80d20c4c35e887ea6f7149c56245c7a64a16242e353798d36484a9bbc0430d361b74485920b24964dd616c92c49143010c25382790a9e2282921c6bd24854dce43c83b4a68b047c9b892e9004e4d129b8c6c900e2047c97f8296a6df2d245a5936d8b7e2d129b5c32d0d9e47fa9b4c46907914d6634c91cb12894c9603793248ddb0f9424042f9883e0be43769358a6cf) (q (ReplayFast.packedGroup 6 0xc3401d840706121fd40178863144e3854026804b1c8a27f471c869f13c5289e175833d10be2454905930504ee289c02c804d1c39289e712804b1e29218e72a8e2b05d601347cb84fb01462bea3fac419081e049c198830d007600bc3fa89fd10c61a844f1d24b13bf20e4430833c8feb10642078127066200ec02a830d005e277c3fa89e2941b0eec96147f5844a088c90c808d0fea218419e82eb1c8a1a7c9e98e4e93c70c3472a82eb24c63f3a4efc225044648644ef80910fe61fd48ef886100ca0cf41758e451c66391c34f93d7094a393426489f893bf018403282250446486411081dd13be278c0e981d1141a0eec74d81eb1ee1283603089e3056228342d181eb03e23a8a4f1c6e51c6a278c75d4a0d8dca390c7b689e385d613ec8ee49df9d5207ac1588f7a90c727f471c8f23067a217c4318915079a4c1478a80571d1a02444d4c223044207740f581df1e263acc33fc3bb03a1049e093867f1dad247631a94f092332404046467f9232049c77f89fd04ee20e4430867f044a08840908e66923300ec0938eff13fa38e4350802f2496482c48592f71c9d19fe18b833c824f3bfc01d8055009608941119219005e049c175867f1c4a3a5c48c8f2d062a1b0c031833d24ba0a5a48cc225044648641588f6d1f2607ac35b8843a5b62404048467f89f61a7c9828919241a1292093c6e500aa012c11282232432391470a8e330d3e049c71e8e4f0d6e54a2093c22504420c543618063052e210442191df123a4f5c3938e4d024238c428d85111c8e1324725403b880e10641848223044a049c01d826504da486433f802d13be26a417595312a5e393a4d4c4970832087c2078e511fb63e547d689e306623d0418a8a1701aa26a24f1c6c1007a0acc7148fcd00ca54e24efcefd080e10641848225044600ec132802d0cfe09b4093840f2a620cc4538403b824e101c20c83090446103c11289e313fa00ec1988267141a00b201dc9fd044608944ef8a2714e23f6c78f831500763d041339535005929c64ef822504420484111822513e2099c01684952a8d289e4ef82250442395418b81211c6127f64fe952b1ca127f617382eb1e3d27c64f8831706263d124f8c6050bf617cc3008e6b062a48424f7c225044204824f1c40708320c247af89e31c7d049e20384190612049c7af8e3f0cfe278e78782ed044608944f884f909f63d547a88495005a099ca9f467f9c7e3d7c111822504ca48640168f51092e13ec34f803d1ea625dc25280b1113e38843fd9532824f278c20384190612484c11182250cfe0ba41758e3904ca486401684971c8e049c4fc8e4b14e2143c71891c7138302c426c412785d6125c723822504460ba471c92191c8a38f420c840f024e0cbc71889c106261c0450b412780e21b240938e15006e26f24e0ce3d0832101c20785f3065e38c4189873323c2289a4dec22504420484186859c917749a4046467f880e1064184921313c6548c4de89f113f21494079871b0446103c11282212a860af4132802d0cfe27f44e0828f0c7e13848b8852113de22ec22888330495551621389f588a211da4f8c223044a27c44fa802c93f327e427c84f51c8927e672584fb1f1526f620c8223081e0894110832f13be551c01689f9137a55144f85547844227f44fa89c12a8b03fc73884fb1c61550e11182252a8200b40588966aa47101c20c83092426088c11284952a4600b2aa0c0b112c554fe26882bc824f049c8e349e3880e106418492130446089472889e3005a099478f82e7080e106418495238d1a1a243478223044a258c0589522aa7b131c15e553781620af24f1c40708320c249098e510e363f347a084971f5a01c436484951f2a00f420c8219043e103c34c9537241a22a425384a5128a12dc25c861309e214e431b8869116e14840798313065e26a406a89e2aa6f1b2448786dca427088c1128267005a125424b92131ca23e547d6803d2a6e3c7c1598e291f9a54ee03286bb2a731a649d65537892a3e5401e82e72a6b3f344b384971f5a23a441d80b1079a38a4a99c0650119484e24a84972a620ba435089f52a66391472380432426393aa99c495007613ec7c982e9092e12547c286a124271aec90988e8aa63125c24a953105d627d427d84f91f1614cc4b355318446087c7228e471c721a7c15882b31c863854727803700ca1aec36e890b121e477c1e684a7011e153c0ee81eb030e38caa97ce551ca21a542038419061238fc111840f044a38f4198831513be0ba471c8265005a125c723952d80e224124efc223044a278c4ef802caa570ba471c53d3844a088c90c8e450d6e099ca94802d092e391c15986dd1c2a243c01b806527a554a602580551c2a38cc36e890f079a02440f582b11c85239e312844311cd549e06a822eaa4b0a6c1f382beaa470af4132802d050e1a429fbc5270c1a035411793f70a0554863e2860f23561e92a8fc79d0dde181aa8ec26904ce0cbaa8dc627018a02f43038409047d54663089420aa2f471402794c8aa2b07140e5802caa2718cc10d861110d154462a185cb0aed543e1c594e0aa1b0b4c19a45038c1a140aa85c7110e161a42a84c7670eda1a42a83c4690c8e073412a55058d0a19e43bb5503a38a18a4224847d009e12bc94387110f65540623481b904a153fe32381bb04a5236628f87eb11b1) (ReplayFast.packedGroup 6 0x101c20a804901463a7c1c6836715e925de01d80d904ce286476e8223044a38dc1598977092e38b24bbc9771f263c74753c4f71d4700f417386a72496474425249778c0a17ec2f9860112ee25149ac889f0d761f8c9e28f1892ef3e1478a86bb117b4de49e247ff9c960b9c859400789ee001a294c8bd1c6d036676e803b0a52101c20c83030ffe03644bb4e958c0a17ec2f986011c8e0b9c78c4e519cfa0c4c79e4e399e1a0c4c7344e2f9e1a48a478e4e2d815600b250cc223044a1254026802c942f143c73447ff8ffe101c20c8529060600ec76e89779c6e02ac1118225005a3b5c1739540917b0b9c76b47ff8ffe00ec1128221016204623ffc419092a3bcc76e840f065e1ffc45e89771e7a3cb435d935892ef1b241898e7126b239f245eca17143213dc2878e708fff38f4718850f06262862294cef3007638dc112822304ca012c01692191dce13dc058897681b3125c7764007807a14a445e88bf000e1ffc06c4e2b80620232714cea303e23a52713c08d24d24b4a2d5c0630b564b4a01dc03b1df1389601880371c891b0636092589c4700d40188e389c430154a874e158afe2102538d31d11be39c24b2cfc9263a3e3a2d0c05f099239ea0c6c11f11f500ee76e8e19031a00ec112822112ca29c401885a11c2a388435d8065144e4964859850d0a1e3c8c73489bd02420cb47864e218c0a17ec2f986011e324f8c9da806300be01847d78f311cea3afc9b58e1f87760b0270ecf85144e3c5270ac223044a486426c45a19c3200ec76e818d12ca29c411182250b42385478d921909bd385e3fd80909c2b4f8c9da806300be3f2479c88631cf5168601d8edd031a38645388e151dae259401d8edd1c3206345388e171c2a125c111822504ca486401680550b423e5c74b922b0062242c48791df079a024406b81dd100238722d0c49700621684485890f23be0f3470f89450122035c0ee88011d85168698e92450d6a1ae42d08fe49c2f4e1470b4e1f844608941329219005a015474f89451d2d387611182251d663b0c90c89451d75385e0188091276602340ee806300c2200475a88631cc1385617393c527c620e441d805f00c221841e6833d01220c340ee880113de3982538ce4d14e2385471c8035270a024404681dd00c2385a70aca71092e088c11282650d5a48640168e45005e01547198e150122035c0ee8e17900238d270ac7f3079a477c4879341263a491472c8e550d721af43748e5d1c7a1d2c9364a71844608947238a710d76019490c8e4513fb00dca9c49659c32259401d87311dba18142fd85f30c0227f45388e151e324ed47d74e1580620194513808d27563c8a538ce391c8e289e03293ba93fb00ec3988223044a48644fe8e451caa391c01b931d00ca24624fec225044648645138f971f5e1aec4fe4a27844a088c90c86b71dce27f60189245121e0f344f1c08d00ca3bb24b2c18d09923bda452c0b50f27146c45245a18b4247ba33fc5a10f25063676e8223044a063433f8e151c4a48644b28e1c8cff3b9c76e8223043e089490c867f1c721a6c01a866d1216243c90583cd04f202441ad81dd03ce07b471a8e3300ae4aca33fc965044a088c90c93850062088c1108091011a07740f881e700c63c4c759867f1e1925969e2920b12c906360c68edc9223244436786cb1e9924467f286d31e89210603284b8831b4e140c68911020e00dc34c849b243a129c2dc854f1dc2024404681dd1082018c10f8f4926063a3a420c08d00ca02440f381dd0446089413382b113c63a6c02d884093c7087c11094ad03120e1c768418d92223854711818d0d6a1ae435e8e2f1c3e0ef48ff82b1061a38741739262831b00f434c8223043e1b7c999890b1c2e477c90584a70b7221242a78e2d1c3a0e1c02a818c92231a64111821f12221b7c999890b121e477c90583cd2752385470b803d1092129c2dc8e1d0a9e38b402a838b031924464888965921619b2488c6bd0d76088c11291df24164874336890f079a4ea470a8e271c3e385c42482671c3a0154420c497005920d6374926c9003088c11085a303a51fd634c869b1ea2016478743a78d721b7a13bc6830e31049e3e08d9080773b7401d8efc81af01840ef808a8077101c20c83090076035c70c8127009a3b9c17589e2824f00bc70a804d0096012472289fd1c7238cc72788e9107648349a892cb1c96135472640d79c6e049c01d802f080e10641848965074e019406b82771cfa27bc1968f3d0d9226f213bc0650d2a1aec9d640d780ca123c175802f016a21043fa8f9300b2015c78e8ea704ba09dc41a883910761f4440083cd01ae053c04548418d2a1aec48893b2874f00bc51382eb1f5238843f9884110be0cf41868a7100ae3a6c4f78e7524520e9c79881df03d61b3c8ff8ebf07763dc2538ca711f09388634a8605044617ec2f98601044a477c90582771e3248647c284fb89f61292513c4c3144e388429991c69c430bac7388a7189f614cc57d4a278fea3e4c4fcd385276525961758089007600bc20384190612289c27c89f91f760164859825d278a20d441c883b10c20f3419e830d13de04b473c805f12ca0e9a513c2eb0112101c20c830902662bea4b2c02f043e2bec567896509f227e406780570fa2053c74f49e389f633ea431c22504420cb409047f589f64792093c419024e)))) (q (q (ReplayFast.packedGroup 6 0x7ac9718e9a914b3bf411182251f0a1254029802d112201749dc45ab9dfa087c11280650d76496404687f3079a482c48788a511be16ac47482d901dd237e35d8053248a3e5a452cefd0a36143498e8a27110a014c0288e1c910b087c112851901d203bc092879385fe42ca001c2671dfa088c10f8225005e000c01b80350b5622443c9851900fa00b424a88851c392246302821f0bf617cc3008225110a3c622d5c21f044a22147914519843e08944428e68853306840558efd043e08947a98f630d760a642d58415805e224214ccf5304ce01f414c925912c2103e09291c68533088c112802f006e00b424a8f50834302ac77e8419043e103c11283310342018c35e82991ea63d8c4818e6f082a146492c8891806a3c3c442c2ff01dd14661108961024a047220ac063002a00bc4de4299834202ac77f8063043e08949698299108a0b641e6808d005e03ba0d0c0ab1dfa087c1128f31144e3c34080c2ff00a203ba055c03b00ba040420a807d00f6146444880ab1c7a3cc475a8f4500621aec9cf808d1e6a1fc41e6924d121e4c940c684cf1e7102ae01d841500fa1464080889100f6017435e80ab1c4a00c40198e3f1c8e38d44528e551c6654b493586971c8648c472c40ab8d7a00ec03d805d011a1fc41e6811f121e46440d083151ea63adc92c80ab12c23d6426792451ea1068601d805d0d7a02343f8811f264e49343f98419081e01f4198807b01e6022410c82211f5e3b344b8848f24b212e431b858f034204740998525099e22147cb4891807601747ad8e4f1e7a3f3c0188e268a333bf4374803b082a01ec03e810100ba237c4768891061a00ec02e8101082a01f403d851911de393c71e88a50d7646443a5811f1cb2242499448ef80760174018808d0fe2047c01d841500fa017477c91911db123b601d841500fa008c01280891dfa1a4435682bc91bf1b2c46f8fa91c8e3cc475f8fb7006222ec95f48df914a00c49de8f3d1d9223b47eb48a59c6a38f44768e5c9123105477e87310112088444845199f52391c01893bc882b040420a8fa91c8e27e473a441591be040401d805d114a1aec57280810a3200c404692590fe20f34926890f11de39849928e7b1222105473f84cf14e1244602e80811cc223ac74286bb1dfa1ab401286e924da3a0c36e48ef8076020477e850f0a3623bc76187311d9923be35d805d1dfa008c4759325266223bc58787311f9123be14889111dfa3e2c7df8fc30dd223bc94c8fc0961f3bf426787311f2d146635d82191c6238d471b87f30fe2477c92684b709724c9428a85190a1e393472584cf1c4a4e9c7224ae58076017477e8ae5006238fc7188e3d1206211c72a87311c952b9601d805d2779285e3988f5491f31b2447c48a59dfa3d6c73e8e4f114a3f3c0448731025a4a9c7dd48df820200ec02e8e23011a1fcc90588df1f523d4c74a88e91e2d237e01d805d1c4602343f8924d15ca1aec92c8a17144e237a50bcefd0e62289c50b90b295cb00ec04482bd054a020402e8e231dfa02343f8924d0fe6482c0118f5b1e3a393c73e8ec910924f9c45288eb1f261a947e78fd7268e3f4a46fce6911be3c8a2d5cf531cde3d6c7b186b70a364962080c03b0112021415e803b00fe021402e8efd02021cc426185ab1ec63ca473793991c7d16ae2d58e7f1cfa39ac99e8e708b5738dc3f883cd023e243c0c688fb27463f3a0c6cf3d1e8a4c747964101811200ec042840f00fe1064197812d1d6601fc041808500ba04047278ec91cfa3cf47288ef682030174042808300fe04041108f1b13e22b9458584bd161e06347358e611cfe38c40cc80310b55063671b85110fe206347a241019cf23b0c7258f351c6e00c405a831302013c6e0118efd0dd21ab401286cd0d2201fc041808500ba3c6c7358e611c621af4018808d0fe20f3408f890f257e1b747428e838d2e1d2c7414f1b810a38dc3f8811f24523b6271bd3b31c6d3ace01d807f010a020c0118efd1e5239bc7ad8e3f1d6e3d5435e803127364ecc7b187f30fe20f3437486cd23be047c4878945257e3d447b488ef26523d92470d1ed0f49003600681aa914f1aac24a8f1b04ce181411185fb0be6180411280571dda00b478c80810d763acc0f38589264a229c4709217095d3c7e28d8b409e2707041084ef780624ecc05a810182021fc2779c419080e087c11280e901da01441824eed84460894133808500593b86353804324ce492a12fc1e50121040612f8803023e0a5c14981010ce606743e84ed78d7a4ee2768c641049527be03f89ee9d471b8c2524e2d80fa048255dd5391f1528665a589778f862cca4b8cfaf1d9a3d140558fc892cf187421a87a492c33d542868f5292bf45e423b489182660472405c88d08e51ffe42788908a53458456f44158c0a17ec2f986011cf248442868e7485330c5498d92d281b3202c0b040ab83ce162455d403b807602c40558edd0832088c203822501b200b413283030a52258a06cc0d90076132c26880b301623b7420c8407043e257c4b08e371dce3be4776869905320c0c20a80d512cd0a66203840f05660adc76c84811dc201c44b883d70531105676b8ea31dcd03664bb8fbb007603641338a1912ee3e2c34c8e4b1dba10641118407044a0ad415983030ffe42cc9cb920b12161054016849726623e8a20ad0b31ee6) (q (ReplayFast.packedGroup 6 0x45f4116944d231529c630a8157086a08b250bc29b2539283631c940493f319048bb894f04920e943db49f18f8618cc32949ef888a51b24f1c0e5296926f614f872b238126a60cb915c92e318bc30886528b37166c1244965881a10041824961888208f206cc0b500720362488c63b03320922482c7c923a5240e32287cd0ccd23ee32988efa45a1eda476c5bf2345237e233925691b3138430985e8917706e423483c4914f104c201827d060922961988335017a510244fc43f28360e3a44dc61d045d22462c39032910b1bcc39e439b84fa0b02190c44d06760b1423983ff07360c82431c05105fe0a3a400c6a910691f8e01b8699258e1aec34c92a5006e242c48491df249a129c2e088408f271b548f786470dc30abc12a46c18c6e14e446c85988cff00d434d92c68467013c119927725d918160a193ca8b43018c8c84519a3be482c450441580ae4d6a207c075028207f40eb43c38332066c649405d8446089402e431980a603ba172c36d04f10a6696f8296843301ec09040038006386410c809f0075086602380b124fd068602186a7249500960129272831b143436040d781ae2af40ab8ad281af057c0ac8ab48157385c44f405d84ca014401640039df202ac0448efd043e08940018497034201740178037006a00cc776829901de130c3c9405d8342000c0558efd05ca017406b84151dfa125c77680530e623e2a06bc0ab00060b9424b818d1dda014c027805101ad0636055800303420b9402e8223044a063490c84c321663efc7aa8f350d3614620c6cf2d081e018c0468f5113e2063202ecefd0196086410f8225002a0174042807f01de168417f84c31e2a023479683191ce10b960d0800301563bf410f822509360f0c172801500ba01fc2d0873101de0b6417f808d1dc23c3c71c818c8b433d543028f3485cb0f0c0d08efd05ca10563988f3500c6168435e8415137a181673c88bb11f5168650b8efc85cb0f0c34c849b0342000c24b80ab01120b9479480630b42180602882bc8b43088c10f8225005a03bc13282d91dc23c3a172c40f13e20b9402f808d031b1fc41e6811f121e46440c642e59cd60b9428cc0631209103e07991c705ca049435b8f3500c62aea1e1c0ab0006125c7768051009e1a640d08efd0dc20f0c74f931d0e623aa21e1c003092e3bb4055804f00a21a6437080850342022410f83c30fe6477c905921d081e218c20a90b311d20b649e744158e623bf2207c49b263a25942648fbe8787125c776804f00a21a643708085011a024402f81ed0786218c98e82e48787017c2d08e7885cb18142fd85f30c0248442078fbe8343000c05581a1082a0054029804f00a2146476e83c310c6035c34c86e1263a49147918ea90d720b947f28f7b077a4a44186867f1136227c43087fb0fc60cfc048827908de0774904467fa63a4d0490e8fe10cfe2592370c0150442242c48791df24160f34253808d012201840ee86e11d1228344008e288dc322444d440d784423c5474b869b1f2e1adc36e890b121e482c1e692470122035c7b681dd141a3aea1e1c05300a2013c24b8efd07863c5474b8e710d36017c04687f3079a482c48782790dba0db435c86b71f363e7c3708f96878701440278525092e022477e821f078604c407682d9114a1fcc1e6920b121e23a498e92451d1a1ae49a08884914b023402f8e668787088444f91df0ff6242c0468091248a017c03081dd0d72398474283c3258522460ac8278910b3c8c7938f250dc31ba43a586a924d914660558415009e00540d080030a320234048806300c207747478eb5100207b479c451981561054028804f00a6006c0d08003079a243c28c86e10feb018c76b46e1879a243c3f991df092e3bf4796818d1d1e1ba43669341248a3d2435c86a91e9a1d2c34845199e2a4f6478644158006125c77681a10156087c11280ef05b21054474883b079a02340318ed8882b3bf4112821f01de0bfc24b8eed1e1e3c34031808d0fe2047c47d841523210686001849701563bf410f8225005e00d40d08eed01de0b6417f8f0d0dc2498c20ac519061a27ba14ccf151d2e1ab417f828f07060afa001c0ab01123bf40018299082a00bc01b8035006622443fa8525043e089407782ff1e2a3a3435584af0ada13723facefd043e089444280ef05fe42cc78a8e8d0d5612bc2678573114e3c94717925f253110563fa8415114a019404687f324163bf410f822501de0b6417f88e90e6242ca452cefd043e08947d1927f024a03bc73a82d905fe017c78b808d106e23a23fac4150fea1fcc4f147f59dfa181410f85fb0be61804112920b0fea3b9c07782d905fe23a4a9d8f188feb14940448efd0c0a087c2fd85f30c02089435584af01de13742b582d905fe23a478c8f2500ca16ae35d869727591056028804f00a6088420a87f3011a0244032806300c207747c28e9b1e2e3cc475f869905ca28347b844159c3a482c8ef8efd0d32129c2a7953b1d363c5c9a082791f660d6c0ac86a901221ddc1e6874b121e3edc35c924485333bf410f82251ea6019435d81a1011a1fcc1e6920b121e0a6407787f50db90a6677e82d905fe23a478741a1843e089420a40038156088c10f82210342099c14c80030b563ebc35b88a5263a1a64485890f23be0f34253808d0122153c02e806103ba3afc0e883bb1ee2) (ReplayFast.packedGroup 6 0x11644fc881ca7e3190422f8248a7d3110c3b786250f654f9e22f89f89da3117c7684f459e8a37629ebc47722f245829e9c43724e94f3e25d84dca78f1d64a22517b86620ccc169917aa7771c6c0798332a7733efc3dc53b58f8229829d9c26904ce0cc29d5d4b908be1904a1552a98232547217ad2a905e94e9e039927ca7470a7c19953a18f0a1eea932c79d24c94e7e193929ca737253c9cd871b29714e6e22b821d22ee253c76883a901e6204c1618334839307240e1802c875311643208ae507520922770c79b1dc13f360278fcca733005408d5291a52238d29cbce0f272b1f046ec538d8a96181a9bfc44102fa3f328cdc34d08d2466a9bcc42508f13cf63b78f3ca6d720b49b4c81903ed4d7e3ac814d29c929f653c8a7d00593ebe320845f22ee253c7d7535b871a1ac41c853478ef616ea9a0c469078d474623491d09d2f0d3474b52578c76170492b533d92b21eea03bc2bb058201dc8ff533388a611e27adcf5b05e54c760e69246a63701ec0e85305858a0bba981c64704b14bde8ca8478a5db46548c552e388ca460296dc647039a09628b7c46522dd4b2e3f68958a58f3d6c17752b388ca46ca953c2c510494a8e38a87b2a52b1c5473d5291870e532240bd1a908ed166e29c863b0b3507ee40b81faa4ef185c93b48b98c7a22e293fc617084e49de0ab822ca4e706f4a44526b8f3210fc1bb83050be60e143d95269887e0a248d1448588ca1212933c43f0eda1c5c3d64fb78ef606447db525f8f921c5439c525d8bee037c0645259886a466292bc5390b353ece22f86411f6652e28f6c45f23d93e6e21a8f9aa48f0d341e2523184aa01ec8c0522b887e05f40738238a1b725044a78a0c863f42fc81c831f21b548763b8838ea42f01d40e85213871a104c18152118c76117c50681a71f650dee1bd841ea41b10fc144817d0719482603a81d6a3db0b3419791c101e61c6c8e98ed0a3cb11948b851dd829a0e528e9d175297147460e49474a38f15643d1428b8e260a2a8d1c0e7060546862e091a2a33707341e45191832e0ed275bc6271d6d46160c883cea2c3190491e50e78c3213e43d25033889a0f5c23b4f17829a3c5a7f2c7cf21c13f8621487a297ff1e547854709859a110c38a87b3070a0c12383c427084a2ffa114d32d045119be384866f0e0d3f6e0bd83929faf1dec38d87ba9fa709f41834fcf8de60bca7e6c28307193f260bb838c9f8718f4a124fc180e601ec1074207840e09527dfcea912b53eee0df84bd0b6d3ede5728fb3a2ea09227d7cae5272a09227d6c88d08f13c6e1358f1a9f530aa48e04f9388a63e4a7d1d4b9230a3b427cfd1bd11353e6e8be881f0c3a226c3d280cb0de64e327cbc60923253e563ce82d1083d3e4e4a0894d13f23aa2185c1b706153e2e3ac8e509f0b06c4a32489f84fa1bcc3ac889e9ef717342a190e69ee718743d24f71a2fa1e927b6c223069e466a7b1c61d086a3d8c1164f698ba60852792c1151e493d963de94989ec746f48c54f5fa9ba3d6e42788229eb31d643d14f55a30202f476c4f53889e488416294c511153d4670585c11c0d3d360b5817d00593d263b883929e8b36f41eb8bde848b45e41224f41a35211e279ec44125293ce629c88d89e6b4f0c1604f31aa2a0952796c43f08260dec1814f298196226a793c413080a0e3a792c11300593c8e14280b305813c760b3802c86a30d443ab4f1b869e00b278cd23b08b6529a78bc75907293c5614e811506653c3e02984de9e1b11f477c823e9e1346c49af841e9dfb11442268c909dcf113c7734ef9809e03aa77bc23f08fa013c9494eed84fa0af2773c44d1a4d3b861a8841e86ef10fc1bb4edd92be48f276cc255230201ec08d4ed780a612ba766c02703ad3b2690582749d870b3421f800323420c0a75fcf0923390dde1828377083d3aee3b1892b11893ade0c082409c33189c70c4eb5853602cc15f4eb3889a46aa754c89508ed3a7e31d824a9d3711441254e9788d2107a74ac84f29b93a3e13e88a707193a360c882108de30b4437848eb888223aa744c1a70c760922742c2850581222673c873890a322244284e83869a4da273fc44108f939f6059839a851710fc1458e7b859a0c1273cc7290e561a4273ac6bd25b5178610f951a866f178419b4e718852548224cc49929a939be21893f69cd710aca4a4e6980c649aa476c62f11d91e4e0428792874f1a5c1d342e58d4a0b92275c09b09d5399e2a194d29cc3043ca7445038a4e140a72ec6412859396622094589cab10b4a104e51887e5152020c04126fd2196249886490cf124c4334541892615023f3c2630fcd1f6e13187da8697098c1a542cb84c20b2a713c4311c4d2b963208ae4941b1164506489b886a226a727c0432741393603893e89c971854a414e4780824d02722c6cd278d390e0ff94ac89cf01d42734e3f8866527271ec44527e123ae313941280df01bc4754e3988ca24d2431c43b04791816356886286fb0df430244158d5e105271bc4971dd938d631494e69c6701649514e2f88be45dc4a78e2e9c631194a7e4e2f8c8238a657282490ef606442da4e278c36549a712c61b265a549a711c61b08ee46a4a934e1d847e545c0754e1988fa08fc05e91f49c2f05fc1204b0f8c8225044a69177129e225412594b9062e4882572c45f0f6d2aee21a861d103e))) (q (ReplayFast.packedGroup 6 0x2052061c0c3083d33d621a8cf48a8f110475b416f8a8e05ba74bc2211d2d388e2188e22ac2f1c549f456159e9a11f2b09c427045d58461348304ac1f18343058dc2ac1b1bcc00153898a964e2259cc60d0c162ce2b05c1c1248d582631491c5017a3872b03c3e90f9d58163c28dd6ac0745e49bc5601941a365aaffc6110c1a182c62155fd996616fc65b55fb888654243d955f98c6623ea78dc4411e360e441c782651e9957de94785b0abeb0644aed557387da05ecab955f3a00a44448808a27216557c6af88ae2abc30994af055f1959a389c575496392d20cec4b155ef899a04c21a7cc6b1c4e2f9a0b7c34f02dd57b6340868d0e314e261a7938884ef19e413b54ef8c6a53bc12355eb8c1e18443068c48abd3183c3068b3ca6c34d845644c598c1e18443058c58abcf371c6798e27187957960588130abc7109c2148c629e3b013c78e55e184ce0ae27a9c33b1ea5507621f941cabbf1aac76b4c03884e10942148c02abbb20a412455db8c6a53bc12455d9ab6e2f6c2df8bd4abaf104c2028394ab7756ec6eb55d58376174c2d955d380f601f492355d1884a10a450755cf8c1e18346f74dc98c1e18346e450c7862e0c4c86355cd91661952ae5c64b26dd572634286790ee14876132826b2439571e03d807304254bde21492f71fc157165b985c51965487634786812439570e8be9498ab8318d422895bf8caa20a412555bd977617146e94de78c1e18343058de6ab7716fc6e955b98bda052aa78c63508a253c2adbc5c30b8a380aadac62f0b2d56ce2e18dd69d9b007c7664fa3929e45dc16684671f4556c63138e3cab5f5254ad6d2ef1d1156ae71391a926f156a60568130aa1f086c0af950f2929559631292390f5d51d60af947529293dce21a881f22fa226c7b980cb2ac9569e0cc936b122156968dc87a4ab470d0cabf55a1837a0a9c1e5559f82ea0902acec6b10ee5399e3138e66ab37189c11f559980f6074a860d0c1075e41f208bc1172635468e13f91a2a733039c0b88238877f0efc1f84017802e4e62acbc017002a046208bc0270042045aacac1571b0951a622b9468a80310b430b9400ab27086c10e8beeab2303cca80551b8366546a47fc8ff1419563e21483d31c9656368ca8942ab170f94244554d834e4a22a55c3e929553cc60df807304290ff63238f3085df086c1fe82ef0461529e21c8463294d385e313844501ce385a0d4c459035152b60aa954c8f43191c967435d88ce52b2170c42b05c20da41ae87a0ab13032c8e251cd86864732ac3c42306e5561621487a4ab074714a8b8e1d252654328e1d1c30f4d53a614f94e88ea31b443a8558182b25392a50c3ef294155fe162842b0ff946461a183d523211e9e21787a68b3f1a142cf557d87aa0dcaabdc017004e062aabcc6490c0d54aea64951703154d5622493549f6f03cca954a1788ce0a6c22f8641142e3edc1e3557788764d52aa7c5432a9d54b6a968d8ea55300a401192a8aaeb1c6caac55738bb21962ab8c447083d55be1b5882a82930524303556d85020c1aab5c2810575473621691cd292955a60148023022d559e013802102350ed61ea83b4aacb1bcc183474f8e9e1dcaab1ce5508aa55861a18824aabf10b40aa94751ca91d56027818486b31d542a58358aa633764a988dbca7af117c9eb555d86aa0f1aaadc29b08ce47b21b8c34306e1556614d955788ce47029dcc453277115362a68756aaab55043dc55538f360d5c20f5551804e006407453efa2ee253c7d153a18ebe18540ac946a9bf318e431e8df8835b11849f741a98c724e82004c1ad001206a2aa7c5cd0af155360ac8c54aa9705648365549a92a46f47255541886a5502aa3c3d9102e3952aa1c0a7058155064a9895b1d530dac75453b584ca099c15d4aada76a2ab28e6c15f239954fe02380e8a36b11948da553b83364a228ccc941103a10b48cc8365231554e623295358872121aa98c3d31b1d54be1718812a9d30aeca7482beaa5b37641ec8bdeaa5706443bd871b067154a623083e3090552763ac949ca6cb100c1e452db88d24b6a177c36706be4d9417743fd88560ff23a5c74b2a0a1e3aa93c4651209548e14d8338a66f117c320846305360f8ca91933710621ef44ac8483080610141e38fd706614cde233829b07c6548c418895915ca52e43bd871b266d548e1f1952188be1904768824901e60644a8ec8df0826285a9b4d36910410dae21a836aaa370d4c50b550f903a2084409886f295d0ff640e88231026213c1fe54e9809653821fec3fd06ba0bba944c4590f0a4a24506415b82a2056c3f054e785b60ffa443c3d51b791e86443894d0f415356153832e87830f0419754d386a6107aa62d2ef1da152b68bb894f1f5e104c7d154a7859a46ec4a9882b1f455276136837086d7207c8be919906d6462aa4ac42d0c2e057c11654938c3a057ca495489889a11da8ddc4350c3a207c8be91ba9f47117c7d14e8988ae3a228ddc89b23761e92a41c81f045951d6410886f06dd51a60d3863b076a51a4124546d90de20b2a2cc2c3102551562318482a39b47341b9544d9b7a51163c28e0aa8834584a16d2ef1c4d50ae2318904a84b110ca6042f1884a0bc2a10c42505e5506e93e941380fe01cc26c401d88860074a84839100aa0e3aa02c01f002a03aa7e4c2831f914fde9cd881c93f3) (q (ReplayFast.packedGroup 6 0xe8c77d841d1dbe243c1e68909249a4b4c91486bd264e0e642d0830d1f3239cc3a892bf1d7a01ec46b8f8724e215fc979808d00663a6246bc79d2d091d467cc879d2cfa3e8236bcefb083a130448783cd006e598a366c82704551306b3c93da883b3b7c0318efb0d7a0e8c96984c1083a0e141c18fe31d561a5c01984a38dba2404b31441d80c64b4c9148e810d66125435e932707321e74301841d0bf217c413284a31fce1d447d886d71c56024472b86051fba39d4484924d24e2066c767807b0d991b5e3f8924d260249c2251c06325a648a4740967b0f361e643bd92bf0dae3b3c03f86cd1cae38ac1e6890f074e128a366c0630c0a02f47ee92191cea05044878eab079a00cc04644c19df648a4b3d86bd00c64c9c1d1879b0f321b2c26093851c561b3446b8e75074e391c72486052b3a396a724c79b0f3256747ef4e478d661e743cc838504fa1c647ef48d79df60e8c35e8063264e48a4b3d86cb09824e143668909249a1e1493846cd80c638ac1cc8e871cbe0234048803303ba3abc1c18605226239d4484924d24e215fc0cd8ed500f6486a260d67b0d961b34914879b0f3239dc7dc92bf1d8213041e6890f074e3ed43cbc3852b39130603d80631c5602347248033017a4fac74e44a3ab3a3f8a1d1c093057d0e860f881eb1d490a5e30988d681270a5c04983a11f55024e14b9681023e0acc79f8f5d249a01c472692e924e24b4c1868399012615fc96c8fd087430acc15b82971eba125cb40811f1ef23cfc3ce8603083a17e42f882651e9e3f4426586c3062a0a541d083a30ea23f621d0c6ad0e750a5eb40924d023e0adc159879d0822105c76f866d1216477c26083c51cda1af491483a1052e1e6c2fc85ff1d72398c76380731c8e3b542518ec10b6601c43cb92d30d963b3a251c79d0c0610742fc85f104ca125c36887512cf61ab43588ebd1d963b4c25184cb1d89391e76385f90bfe1dec1d192dd0b6a0a547608315269a3b3a1d0c3a11d72391c76a83a325d213347604e47899a3b040388e4d24e24b4c186857f25b23b3a1d0c6bd0f3a0a5e03683a1257e0a5c9698f7d1f020c34b3e44c1856619b448591df09821ad435e8e471e651306b408edf023e1e6c2608e6d264e0e640498e910da216bc3cb4e91a49a047c969932707320a5c18687910f3a15fc25c968281270adc7719681023e024c7824e6d85663b6a723c41708220acc15b8e6d078e125c025879d0f3617c42ff82652cf61a4479786b1050a3d2c7238e91081e07f40a085a326a539b624b879d0c0610742fc85f104ca1b4426687512cf63cec26586ad0d623cbc79b8f4309463d2a260ce6d09823d1ab41d67d1f613d1e1598f469cdb0acc7368f479dde01c476d4e6d85660adc7368f471db53d3e20882b7099a125c3ce879b081217e42f882650d9a1a4426586ad0e82120433187949e8f3b8c1d18f049cdb105c20882b3056e0f1cb408edf023e1e7420d8f4f065e5a0c7369229062a5a147404e6d8f3a39b418b96851e8d5a0e0588b049e9f0accb40811f1e9e0a5476d4f4f85663b7c3ce830d2d063d3c18a8fe72d0b1b34396568385663b6c15982b72d023b7c18a830d082e10441e38075125e02cc05884970f3a1e6c132811b1d9a15fc25d87870d221cb43a186b11fc55a06484866d1df559fe33c878cacfb1b2c396567b8f3a1e6c13284950d661a42251c69d0aaa13d42514f338d761af479956798d321a5c7ce4ea389ea1a7c751852c8f9710f43e5567785d2492ab3ac06906260a62370c3bb0dc159ce3e19484ace310ec11c566f8d9e0af214cc6bd05314cf6392883126790f0620983c0acdb1f0c4f8850729114da60ab936924ed59ae44688932cd3207c8be88b30917122c8c556678c8a119412a536b832e48f41ea936a8ff300dc35d87f92489599601a808cacc7018c04652718d9249c213dc04304f559867a0915eab9b5734a42565f8876566a477c63311dd5976115965ba3b21942b2cc43d0f59595e305862f29ca4cbc32843fd88ca0ff2b2ac19708ae576a3e5c7cb0f5d45fe30f85c922fd594e30e864f23ae462ab28d25925de0922b27ce5525de2442a9dc3432a75510e1a683e12885593621c86ecac97184456f548b9c961d7ca455649885a08b2b23c45d2bf14e563df93949d6b0f9c75a452b80d614aa67ac42719e9546e1f3951a9bf318cc6fc5519887612127c2c1691f093f0e22e8fc285cb00fc1724e45885a54622a6c3570a9910660418e44880f106400186f3080e0c2242cc035216502ee03880ba86432164190483f80e220fa343c6790d0d4d1603d9344914b4ecc452540b88b2502aa14c45f285138962188e24ac8b12ac0b7802cac87116468e562f884e58baaa9c2232aa52c3e2278b0ea45f18cc9178652ac7b58f40775641970a170c687563f88661e8ab1ec027030d58ee218822eac73112c20f5637903e584a945c2c5251558d620083c8ac673e4ca4c4cf5886233d27b8c4291ee158c600f801501dd58be40b822ea713059c9c4562d8d5e12ba8ded1bd293158ae2288910a2e72aec44d841322e523ee31a845f11f558a618b8ed0ac4f526457c56258daa1a42b11c633246917f62fe85ef0af15886218822cab9b57344ac48ef91de1952b0fc40b08020e3ab0ec027003203aab08c2652c21586e31487b2ac33176426e4eb788a6) (ReplayFast.packedGroup 6 0x1f1c2b79460a433183c3199218aba714e4a45c6152915570e01a8061011d52264a093d7929e3f0a28cc14103fa012428c51b9a3722b927b0c3d329113c461eb93d69c83012403a814103ae4aec0c54e3b80de38ec7888e4105da3d829efc0632cc94b969729270a41f01bc7884fbdab8622327abd3c5241e4f7a790c6bb27b9394e7ab8fbc9c7701bc7298e3b1e41394e17482e71ca5107618a80318062107271dc2eb1c7556961d78db8ab3b05148d2840108f9536e1ec8fb8a983150c2e48574a887055c11551f7892a0c2418280bd23ed3f3624a8467059a0d348ce8f6d044a101c7e6802d2ba65352a1ec413080a0e3249ec49501c224f29fcc4950d5a20d202ec49500ba00ea960c01925814fae3e18dc6a7ab108c1e9966ca2eb3f0c8ba923aa7230f849c853d187a20d729dbc59522050d2e1a58812a75f11a40dc83e127394eae0889500820f18e429c860b0c9e23c44a788d30f6e1ed42cb83fb020d40f688a903d22013f1e22986330c1e3f1a283c61113e2141c97a536b91e627c29b3c11108d647ca9b2c42326c93b568bb894f22ba3b54b39536587b211da9a9c42513e94cfe288922ea6631c94917532f88d64fe2980d4f1256a0c5c91752fb8c8e3a1a97ac4271cb5463e29a81329d0304cc740918ea5d310d4118431f81e60c7a969c46125a5431e23191c0863f431c18f52dd81ca0c0a96cc7bf29314b5e2189276a5a70f749ce52bf88c60c72929c45f1221492689b90b90e6a4374174912ea47f0464199503d8a3640f290dd3650dd948663f287a49eaf01bc85982e91ead48168dc94989303185429c81592915125624a8980a39310eca6051bd84360ffa8d5c3e526713ade3e18eb69e9710dc7a551a988b22052840ceef1c893b162e28ec49fcf18cc7c04fe3887246d27efc0f327553a1e0888e869fbb5694a5c4fd987a24e727eac28f057915be71a856f29913f46a7a8e269f9710c4175822e883701bc20d840906093f1e21492329f8b18447c04fb9ac5645e44fa4fb5884e4da22cdc1a70b3507ee93b815703f53ec645888f69f571f147f04fa18a0e11da7cfc5270ca93e76a6d8e6e9f3314ccad44829905248ea7c3c15926d53e0632891d91c8920a641486509eff06440fc4e1d8c52112470e949a9efb111c38a87ac9ef3111ca1e4e1d8e2a387278cc2c501fe3c627bbc55520c53dd63128f6f8f921c54a5e4f5d8f92239a7a7c44904813d2e1ee93669e6710dc7994f4788860e4224ac53309293d0e1f584889e7f191caea4f3b815e085a453c8a71ca13cde8d4822c9e670d341ee83909e5f10a48194f0f869a0f7423083c49e0b149c91b4efb84fa0e4a777d1d90cad3ba622e922e9dc722d440e4ed583221dec2db4ed391e63b3e8be8e4a9d9706448ae4ec78c6659ca762c1572cb93b06916864e9d7b209c46c4eb988a23892758c55721093abe23293d092471034181480788c6494a081c923100e040a755c6450c461992752c6210c861982750c46b29f93a762f5847c9d334cbc2af4e9187160c1a743c46b23013a0620d806f060939de0ab90629ceb46f47134e7387c2582a736c26104c61ff2731c437092f0d341ee8aba892b125c24a89c09cbf053492c4e5b88a611da72bc4351c9b207c8be90e71135392627b84f51c21391e3ac8e1b829a3d8a709c6f3019638467cf896693fb011c7874901823e493446bd33f264d1fe621d94088fc7191433247cb8ede510a3cbc43b1c310e8634f83a08aaf155c840858b2215155e2c48587211d15562ab905f0aaa41a22abc5590aae43ea369c6a12ced171e30f86628b7322cc32945ab8c421f2a2cec4352356259a289c5d52785128e35e84a289f70c5493144b78a22377a20ec0630b390e8e2dc91c9248901ae035850f247d0e8601e84fa850f14e49c994e484bf07a42e341078a26220a055c6d3077a1e3a049c15b0ced01be3f18265074612dc14282870d62021436a879700de1074158809301563bec0838eb900c216ac33641078cda243c1e6825f1d6102ae3fc85f10bfe13242ba8107006e3de47ea8fc7074202ac2dc4107806e235c7bf8f77020e16e246bd3bf0743077494b83a08f2f3ba4037c06f074609943cb48418a4a137a3fcd3d509bd1f8e0378eee8f2f1acc77784b78f3a1e6c24b9624883b024c70d406f8126386c77d866d0f2e0e8c20e967b0da60a94151879d0f361acc24a926d0d76242492688410afe243c1e684b700de4bec78244b78d760194484924d096e1434780406f80ca0234019806f012207740eb81410742133c750406f8fc601bc7e584cf1f891f8e76384cf1d891e5e1d1841d2cf61b4c3ce879b0d66125493686bb00ca0ac47be8f810cda242492684b725f614347bb84cf1ee9107635d806507460ac420e89fd1edd16ae01b8918883b16ac35d80650f2e00dc3f1841d1c261fe40f589008ff301943fc441d80ca1e6c3cc86b111ae0e2c70893b70fe6477c3b8854f083938463f180370d7601940f58e1112034cc496b890b1212477c926841d2492210430985390ac2138431b939291af1e6c3cc959c8f2f16ac7ce93bf03ba07c40f581e51f223a6475e856f24091d461c586048b573ba403280370b551b5e02a93ae87470e8c76d44c18c0a04ca1d1c0931c360e8c08f9680883b1a6497a43a387461e6c3cc87971df6107426086d700c6))))) (q (q (q (ReplayFast.packedGroup 6 0x39d44ff568d8d121a3c3c783d125da0f7c8ca809313721a0400d802b0d1e406e3b9818522fe406c4c38a9f0c2e3cdaa60c42714962ac28cac0932d9a26e41f686810d1e1dcca6092ed232a2ac2a60c5d10c86187ca60917f03fe514426185c6a32b2a6caa48a3e9e0318742138479232a4bda77fc26904d63bfc780841eaadf032ca0053c7887e3c5a80dd01b130e3d8a98cc26b04ca4c62954c3df2d7146563ac888d2d1a0e4a4b1d2a912c53c5e13582651d770e3c723838c84b7114c213861d0f82096a4aec453084e09ac132861d0f82292c78b8f3684b7292c9e38f36812726e4213868904b61a3c3c696cb08a64bb44ae8ab1154618e4ab78093133e205c99392f50b3a292c445869d129e1ee4a4286e50f021df475d40938c722ac430e895d25da114c213825b286627544fa895f0b3a292c79b962f111606440d2869d22ee253c8ca824b15ca52e451f80b50f021df43728092aadf2ac4133826b07a20f2c1e3819126821004234902d13aa28fcab78248a05b09ac132902cad9726e497696cf25ea222c4a796caad9f294c1eb83d1133e5b36af0897cad972a8c5068a52a5db1f0455847e38c8a006c134802b00521f8c94192ed0e664ecc76c56bd8c3e172497653bb91164e868bb894f14894bb629a9282a32b099c135826507c2491c200902d871a05ec90e447ba76a0f441358265029a0e5422190af08f6223440f917d13722ac444d896705da282280fc5cf0cd1407685b90252d7a407c80e43f7a32a0fdc9d04fab86864e827a7c60f1f55292e9768476902f109c40b927e948b3b449dd94b89437280c19d8a1a946b18d430884772c5e222c44980cb22ee22cc125865501e628c6292812c8cc3190c2e4866093cb05348bf49b393ea222c4469177103e49fc525923d0c7e2a224d8c26704d211ac81649ad8c661ee24cac9b1132a3914518499b8b8a59724c3c9ad130e266a4d6c9ad136628d24c9c6291e9d263e4c98a29148a0f644c7403b93ca00eab64cab10f7e2aa2af6c94f10260c443dc403b807657b423289d4abdb00ecaf68463144157b6b64803b08c2294c01d844b147e0874af656c98076112c320882b0496118c346868904ce1cb418f54a98e4a03fca5455ed868655fc5044825904a500a729c78515452a3638d873c807700ec3cc95ed00762824b648aa9003600a471d80eb150214cc729852715195b2601d84090f9a121a4f2c3e9276921fe29887788077006c134802304d600a443f843d13ca107c077803aad8f194c8ec963a90ff282443f8ab10e022a02832cab12037406c51f502d82220cba43fc00310fe46c280dc75f153521feb06843b276a26e421d843708de006c01583ef24f228fc504826704ca25f44cf815520b6416482b906505ce406c43f8123205958361338265057939de134826b08725844b06841e931b171473b4987931a057c4c349b382aa26ca9a0c267004600ac13581d32682075ab62c33b1f86459c4a156c383224a2249fc26704d624faaf0c0ad2bc151a63c29468876b1e141da56c188a61f048cace4b232a4d924d6c15702b226b286cc21d0c7e4362b5fc19127e1436627093a490171ff44054a2b885a551a4c9ca2b07aa0f4c4c94a2b931a0f5c515501f85d2407a2d2c401078e16941e249e5843e1e6422491b0934f1a24133868f0f1a0f2a4c4c9e5131205544d350b7ad7a42dc17390d8ad7b0bb417590ae9487268c52183d914d55aee53387c515610ed61a183b4a39b0f4c8e640a7814e09fc15c538b8ede4e2ab5cc29b244520d619a8835065d2bae576852715d54ece19a93b31e495ade9f788f0914b1cbc45256b5803e005407454bb88ca52ea4afc95f04910e461a683e107215ace30a8868ad63113c19d95aaad5f11ac49a56ad8332170caed56ab88d6044412856a9828211f2b53c70128e55a962359686a2f345e491d56a38676250ab50c5c30ca538e621d8623202a38e423e569fa30248c470c569d8c5e5972b4dc54b038a16d2b4cc5c312e15a5e284850d10d2254c3da56958c2227c271cd6672cf638e2a39c42928e611e2b49c6330c161efc3f28e4aad231f0c9b2567da9ca59f448856818f865a02b47d5890a05238621488e0a7f30b348f9832f235e4fe4181410382061c9a79bc4271e6e4bd2b46c14d2d17207c92c5689a2ee4572993c453084618743e09546a497242c484920b023e492c0009326ad0f191449a849504a9467e40f917d24b2467c3d1568588861ebab41d17724755a0622995f8a4af066492b567d919a20b217bc2f705fa107a054c0a9013a00b2b3dc0bd009e1252b3cd1812cef100411f56738d964784374818e9003200437487650e31570e0ef95c2acbb182c32940d9a4b2036444d56458a7218bc2cc55dd8c6a57743285625824a4a4a8c1c6eb018213a224ac49523051e5e24a879687fb12541fe5615892a5912b05c4952c293c6e24a8f1aabf71254afd5565892a559278ec4951e393d3624a8f4c839312540e4430b892a0c2a792c4951e493c2624a8f089c33125470c48a5892a229241ac4951069200624a880093df12544f75487892a521a73cc4951cf1222624a8888aa2b1254a8a4179892a05e2a85c4952a15542624a9508a3eb12548fa547f892a51fa93dc49524f549b624a926ca473125491c418f892a063a348c4950d2100b624a802cabab) (q (ReplayFast.packedGroup 6 0x1fd689587f52416242c26388479e42442a3fad3c511d24dd481440bba25602ec85d869b0fea404426384d12216446403592d525491fd605d90bb00e2432c895906b007e017c9d893e30fea1fcc1e690292262482c48786ab2bbe23a417282d9226a2004422d1330d6e4f723fac0bb217641ac01f86d310760f349d844a38da60ba44ef40bba25641ac05d803320220acc25140bb8176404415980bb202244ac251d0cb2452211445484c7221601ac2689118817744ac83593bf03d643b415890cb245221141e69662811f437c038c08f202201c488580bb098e43f205dc4a301764462251c4a32092023c8088ea7225640a435e93768947490c89540bb811e404403884cb2215023e01a87f5225501c6895869b00e2404401a84a280e344ac3648847223222f489590290d361b240388f032692404401a93ad023e23e42d09049061a049405e811b00f6423c48080bb011d4eb634d89090db94d2634d934923d7047c9b892292091211e3648847209244ac34d92a5117a24249b89028831b1adc133818d275a1b748858061121e423c1e6967b012241ac0f691eb0b464492a21c1ed03ce41acb3d908ea853186427085e8a8171124b0d53f987ca1e429e3c25304a217acb3b53bb8ada577a9c5c019002a075a98ec137074a07840d55319844651fc20351b18f861efc5de5191859a237a89dc4530c66555289cc45126c942b623382cd065e0a9c3cc8447215a51fc11194d2a15b111c3cc8467059a101c91293f8a037109c9194fc9884e222c4469177103e45740f1822c9f4316f42bc4f718b7e591217bc06f05ed3c8e2e6938a9e03108ca6d4eff8c2e510a1e0c40b078138ae0318e2a9db70f54a9d46618c3e198272dc6472d351f2e22187ca8daf07fc36b427b8d4e09ea587c641048d0bb6218950e85c30bb417042ef88620bba190c89306412a1631c940a94e70874a144a438882582a00ec01b0039284e1f68f22938f1f0458749a388ae46424c1c3ed1f9125a6230890486d30d543ab43679f42194a1b0c4471e010c7e23f93b4861f28244e3830f0872584438a84392c2209a4132830306c20394510826714e61194ab483670e5e0c7c80d4367a19a0c4c8254361956209a413284390606032cb0886f31c2226e2187c9c7141209a413283672c220c1c8b58421088e11145338a3f019626e40498a21089e25f496e83d1061e5784521430f8436032c133826511362074413894d23160d841b48813061e42b21b3c9c71412299c1b3840104d2099418180cb0de61c544be826904ca46544dc8e1115610d9e379800304d209ac1328a7d12d2465450989b90c36288413582690de6000c53e8265232a26e42138267089e29cc1b3843f147e551c4d180ad057925a6379826b04d2000c53e896914e6260c222836694fb1e64ab84367889e26e4213821b0de6099c13289670b3a25044a583d10fda4f1c92c8a3f06be0d9c409830f062244ec3979138942709941349195012626e400d8023005600a45428a1314fa38444b3844f1ce2032c4a583d10fda469caf0899494e71bcc00191b104ce3b6c78583150e5e3bfa4e3c9c714ce282413390c714e6396c20d49c7938e282272dc72f1e15271e4e3897c93b33dc444649c784d209948ca89b904ce109c94a9185136209a4135826513b21e6422396110606271c37980cb0c36000cb1c962e93b3109c13289b113b23dcc4468e5aa5bb006c011802b005258bc7a4861114f940b61f6902ca52b0f449da5195888a4b728c2d3bb13e93f7e38d8fdea2ff3b4418b94b8a07314c42ed9282a06f0d0caa649cd863e273280dd045062a40da7a4c61b2c5d39de73b803a9e2f0f4c1a195869e031c54b084a9f8c6653d254dc447252929ce2318e76939b40dc8228315207126ce2139660930f114c3e1962292c70e1c1f8495d88ce0f3a1c0c73106650dfe213861b0459096e3df8a0c8127006c0158093232a096c2e4818706fe261c2e490650d021a3c3b8906886ff26e41bf92ed232a024c12d85c90d021a3c3b8802b0036061c98c8a73133e4bb48ca809304b6172454483d11372114c40b437fa5da4654049825b0b922a241e883811371096e8ca809313720dfc558895d13662a24976826504b6258c4cf83d714a5258e1338265139a3c5c20084531e02258c29a92ba95131a0400d802b0d1e09940c38f48939b11a498e49b39562465404989b90d02006c015868f136525765589195012626e4340801b00561a3c4ae89b38ee606148bf9065130e4bb47b1495d95620dfc4dc92ed278d0dfe1e89195012626e4340801b00561a3c976837f20350e061c089a286ff46541bf899e8703114c40b8a9e86ff114c4dc80931512109c97683d108ee222c54d877b0c8626cc2a18e2f13b225741bf838122fd26ce4dc842708ee222c8bb8817232a1a04133801b00561a3c1358265030e1dc44e6839527e210048c289b2953726e4049919525da0f444cf897d2d7a114c40b8a9a951326e4049919529824bb422983d1084e11dc525888d0eb2207c92c814d22fe2a24538899e9513109c23b888b129e2a24b46c63d29095306b469195012626e4976845313460f44321842708ee205c4468a9f103e150c2da81912d7207344ec895f0bbe530411689e58eb22792b5cc64307a2268c40b8a9f0a8616d4011802b03a25af44c14a7394e6) (ReplayFast.packedGroup 6 0xfa43c781870f7a294c00096c9280e062c9fd8e52830f00ec16c830f1dbe438418f8e768127099c132809300760b640c3830f1dbe438473b847f0575061e01d84390cfe032c1b087bd2a524ff42438465156226e444d881d133e294c4ea917722c1024e4dc8a6706da0b9c0498519075a4a54213875108f2223440f8361003600ac0c3818520b62624ad584ce830f1d442138479111a207c8708361030e1ea426a847b2cc1061e1b0801b005609949f481870b46416cb09899f02ae42dc4ff4751861e4a547118a80875b146404983ac8a331464049ca67003600a4049836112fa03bc29a86dd816204ca173c2e714ce1b744be86e9815a463a36ec09306c2006c01480ee85cf0db453389b90a321b741b08a0905ce1ba413280cb01aa42dc39a94e312e51ba694a92dc85cf0d8400d82650052438485e830f05ce03bc81546dd8a320eb613287cf1562438485e830f05ce0ba4708436d86da00ec35d436d8d760d8416c844b0d121a04133801b00561a3c73b91710872121c24087bd07c649e43b9830f0f1e3a4c7b3920f1e563dac1b683ad14511aee2298a668d6f191434bc6210a6a4ab233fc26904ca4c4401d466da2f248822d1c6110c2e2a5228cca670f862aa226ac9b51406389453c44d181aa3d7c71344cf932a29e21e6ca1113d629ac52c82c508661c049559498874710cca4c870128610e869768a6685cb1a0400d80230d1e00a43b88f1b15110ace307943b1c950abe220902c8533183c3e2947284bf150c2e485b4849f03fc5a041f188d629f20f5d6bb155906861408e7a831b07a40f29006822f10a478840718e7e1ba43a0406b8b9e4ae2021c2bf00960aea020c13700ce1f4201fc067016a1f62000d0df0082432c0009011007e43f401b8043121e0f349d8904900fa01c426c84df0daa01aa05dce9d04a901c60009011007e43f4021890f079a01c488584c9224a010c485803f21fa00048088037121e0f349d8904924160104865826701224ea4a2190ed20520ac442490ba80e300dca99406b811a01848f785a3211d010e336912a808300048088063007e43f401b891922561af401f924521f90006895803f21fa010486593d900024464265910b2256010486586bd21be00fc87e8909022e47ac01e90288003000489890df0082432c03890bb22561af401f90fd26b2490c814904905fe4b12000d12b0082432c35e90df007e43f434c86dd2cea242c484904923be01cc1d0902926e2048c05e910b099644649a8800125fe0a62020d12b00861aec88584cb22321334892803f21fa1a64336890b23be482c020894520d640a4159818c8087010c01f90fd22561a6436e91cb1212493408b911909ea4d64898902901761334885806b20924ddc96282ff217502ee01f90fd2256010c34c86dd022e44649ac90291216477c90591250746010489a906b0176063685d80b303420b6402388a10162587208bc03f21fa44ac34c890b23be129c2a78909249a1354265912522160e8c0209325226a41ac84781fd0a32050441e90ba808700fc87e80430319030e1a994c2817700fc87e84a5008213d427b906b22621d44814408f80f6030c08b403fa25607c485d80bb2022134488c84d3224a07ac88586bb007e093c484924d264a01ac8479049011e432c133967b21be22f4814424f83e242ec34d81eb254a442a0f8c03f0d6e07ac88586bb01764044269912503e2423c99288a9121e4ca20f8c0bb202207c415990ca83e302ec808803f028207f40f891350d2e01d40f5883f221507c62b9883c83d702ec2639010817744ac01f80bb219607ac88586bb082a44d412784cf224a097c85d867f253207c40f3890921da423c926808107763854979425f849e133c89280bb219607ac88586bb055e0ac49e1808121da153c12f908e849f02ec86581eb011200fc26e824f0ada4f0c85d424f8176432c0f58a27221502ee05d83cd121e00fc20a91350d2e4f6a05dc0bb1c5640a4132803f049e0e0c30291310d2a437cb3a9049278615b48929443277d093e86f90ed0112093c81482bf03d6442c03293e321760abc040908f03ca4efa127c2e5049e07ae04281ea85cb022415f424fa21643b43fa82af0102423c0f2824f05ca44923fac08905810abe0f582b1055e43b235bc41522690b9635d803f2776210c89842af807e093c892856d2785093e88586bb007e07c404883cd082a243c994913483d707ac26291250daa4efc133803f00ae07c40f390ed211e050472183bb005a0abc8ff8f252a1907ae26291250daa00fc0f590ed277e079c8478e430776106415793e5230107ae262912503e24efa0c6c2b3217502ee04790ba807f437c895803f217606340f5910b017615fc15992e5219502ee0c684d3007e42ec05d93c28187046c12780c2817706340f5910b0176412401f90bb056e153c89591250d7643b412f866d211e242405882b301664d1486541eb898e063683590110066063480890cb00c64ef4895418da2564e1401f90bb20d602440f582b121d900fe05d9049225641ac01f80710d36432c3fa90110d6e44c435588451216482c9e288e905ca40a416c913500a6577cb128801223206348994845a256211c03890cb2256211436a832d0dd21cb235bd01100e2432c895803f04da1b4c41d920b079a242c9ee95c30d6e423c8998e1f27c9))) (q (ReplayFast.packedGroup 6 0x7bc0b188f9101224bc3c39484921f05344bc890e927f246449f497b885227d24bcc919043a124c248861d110621a440e882b24b24fc449fc48d091e078c0ef8663a1ea440c26390068ab3188c33140c19232030429789948183246401186410f7a2acc060821d0926124429789a112f626244a9882b11062b9440e89411fc224fc54e8e4b0ab22904a679259137524fe95d8aa50b164fc2461c0af041d12660a6821681832464246893f134225e455386431186187c2a18499097a25f47c78f912a22181c060817892fb130c3bc44999232190c30f8543091a123c7d394511f4a452430381bf036a12ac24c80c1818a03044d38984918725e448c88c314da1234247910321ea130c49ec7cd0cd1230e4bc8aa113422a4431f8451123224f410e848d0926123c248910321ea17a446184c710662334124946f0abd25e64d0893f133e25f44dd94cf12f219044da497992f22a4a4dac21d1363123424984910c2a230c466855d0ebe29024bec91912fa2a924cfc61d134208742498491133e1144547863f12f617a441588270496226c079897f0196269e29894b6933f14bc48c89958cd21f34534498f815e084a4bcc62300d614c44bc497d891a123c88190f509864aea49fc63b043a124c247849113422acc4be8a5512f623542cc8191131217a44618827119a24644c7893f1375263e2468493299e29044c78a9d0ebe15724c7c17507ce08424c4c973156525ee559821d12f525f6559863b043a124c24781a70b3223544bdc84312e71864541493f891a123c88190f524b2131c0a6820e927b184c54349198bb626842e785bd154a18ec47c88dd1066494a487d40713752406a0688c291f3124c24781990b3123a63239450917b4e5c3e193970f7e376a454c34d07be4dfc8e8802c91430f7ca3d480b88a60b14212880a91130b342018353060a46bc028802c90af119c14d8331230a104c1e88a16909345dc4a7917e908f13845394845869a3d1a421c491092621a22f2c5c51c96522c4a585e51166266a41fc4490c52560a41ec44501ca46ba400c4291d663f823fac7f507aa0f5c6b747f5974a0f4c5dd47e3883a4d3c06447d982ca10723e8cd8f1c0e1d7c70747978c8a072412a4771a2c619521fcc1b92a020834084810d02f10b8e1fc82e305be3d041174751843e5674303471994e2171477746c3ac6e23ca35dc4492c111a4637987bd29351a3e21289868d1b162c2c390968d1300b40c2818b01be566a340c445047d0c4e08883328527425c84d8587213101a61898069052519fe3a1935c8037006c85645a580364c622d1c01b2cf502a600d80a88a33006cb3944d580365a92267c01b2d0d125600d969e88ff006c71c447b80363f3223ac01b23ed107600d893c87fb006c24a43cd80361e5a1d7c01b07f90eb600d9614874f006c52143a1803657ea1b0c01b2ac90c7e00d8f1c861f006c7a641c980360722185c01b06150b9e00d8f2485cb006c70c42b98036521a157c01b1cf109ae00d888884d3006ca8a4179803605e2133c01b2a15099600d950884af006c8fa4207803651fa102c01b13dd07e600d9238831f006c0c741eb80361a42016c01b005901b603692ea83b74be43d741878d861072049c2390476100401dc5eb04a900a63928f18804714bc334401b8126008c0c3801b12fa076c325803b04d209948ca89b100520aba0edc1870126006c01d864b03d63f92015c45d10ad006e01180930076076c00d897b04d209948ca89b105c9006e0c380230126006c01d89b107420c3c014ca670676288200dc52f0126008c311933b00360814200847d04164ed200dc0930046188c32286670f7a0c3c16c801b005600a43bc80eb120d076e554897d0126008c0c382070c8a00ec13382650a6a4cec2de826b08021084220825704aa0af40c883a10d7602240918925029a39040ed83d1057207e44cf42b99032223c23a8a6684d7024c01181870c4614d41348265232a081c133823f08fa0c7c23482e7057209ac720812325910c7e1338265126a4b1415e42e7812600ec01181870c460e8435d826904ca46544d8823f01960f34ae883d108ea223c40c847d029a14d499d85bd040e5834044812325923dfc4cf42078c46099c1328205080211f49da820905790816322826704ca09543f18207040a0ae2172ca1b14c10abe4f58a0f14061f14187426b91d60b920edc62304ce09ac0ed92bb0c860abc2d28662855f006c015847d243a062a0edc6890d1e1e349a089a68047008c0c3c093089258343148361005202c47864023812600ec01182af11d62ac44ea82e507be0e84533899f022e294a011c09300760e8434486810d1e1dcc5588187004641944ea8a670002114c3c68f7b133e2b944ad889526ca28fa011c0930076008c1cc86810d1e1dcc1d0818714ce114c21482e708f20c7c0ed8a08863f099c85f86c704ca42bc35282d924960e9c86b42e7861e10cc3bd833b03b611dc1e8893f1441076e446917d29322a020c3c68d0d02099486e90b9061e0ba416c8719225d008e52986890d1e1e3c00086810ee60e841338023005609940c3831f21ba44dc173830f0f9e076c924836d8c46531a18fc6810d1e1dcc83289d51ef6484455142e7a1920ebc846418784ce008c015898f03a20fc4860403b8d12006c015868f00760d849da83ef07c6) (q (ReplayFast.packedGroup 6 0x123c7b8819113ae235651093c68f63030454b89cf144e29343d8878507f51b060608493091e1b0454b8aa1139e29d431788d52ce208e40498a5d088a06443e28a010b324754a4c48d581c2036c49f89e08d8303043608aaf14f6274446a80e101b6214449f8a6291ab03042468493296a08e451e84450ebe28142ae924f1c7d2146060848d0922032c07080db01ca0c2c50296ab0e022874282885129b91b06246899511aa276c5438a6d0d82032c07080db06165aac5128a910f8627a2360c48f092208ec11c80930bd610040c8918101e62a4429386c091ab18bc249848f13c252d411c844513ce23542cc8191012627144e187c51201279e2468493119645f42ae875f146628b44f387c52931278631780cb01c2036c072893d06165aac4f08a5b13e6285453787c507f60b14392833b0f0a00acac88a4693c312344d889ed13c227ec3e289e991ca50447e149b1891a124438085051162252496c493d891a12444e289bf13921f1449e4995ace2038406d89d7127f0c2c5044809879a202433883cd101224fc31d89b1115a232447889e9150e265432849e9891a124c24891c52992032c0a6855f14ea14143488652936318ec10e84930922220a4cac5271521202649f863b043a0304246849309222abc54b8a7b2992184c0a68808927f18ec10e80c1091a124c24889b1232652d44f186090196220c4ca893f115a25043bd8191034e27a44ff8a11140a288c53d49ff891a12444f68a2314b527a69698f43148e3d944f449b18f3e18ec10e88dd1bce27fc49f81a7136252fc52648dd81822a5c46e8a3c944304345104a27aa0213fc510c109005927fe10e860f13fe28463e2847093ff297446e8a2c935f11ac1738250920318544d748dd891a124c24886150ebe240240dc48d0926124430588088ce3182c54e43cd879a26822b6c4ff08d2189c1289181038617dc20e87e313d513fe08694f888e3124c248821d24b50fee3178493091e56d44ca87e907f653321e6c3cd13750fd624984910ca613fc47883f511050f36238819913de18bc33883cd14d2206c54e89d7033606445598a550ada4b3240dc4930922183c3e28a1124b515b622494c905ca01fc2b644ff892612441b383fb24b50f3621d819903220f3423e86271412273a1e6c199103618bc2468491079a273c4e486270c1a245c06589ff09fd0f360c881991442066c97388dd079a2a72510c43b02fe013c4e7823f08ca00ea27fc6531f6213fa46ec191004201fc03e856d03163c3c526456d891a123c2b6481b8f7a206a2b6d0f10ada440a3d8c7bf154111c64f787b1137628843de8471103755dc4eb456f8f7e2aca238ca210ce227bc4dd87bd091a289ca6484711c6a29742b7857321e911c624784930c5e166446e881b299205340fb95170f7a38d4224848d08e24a1c8684a27891e124c31785990fd223d45138a1b1565289e3df8a6c94471c042824a2193de18bc24784930b321fa447a86530c1a2a0a50dc60f0f8a194a3d8c48f092618bc2cc88dd103620cc10e87b1127e182430689bb0492112c52d92fd029a07dc1e8831c93d7095c987490b85223d4a36cc43b08ca1252338c9ef1422182c31c854f0afe19d424684930ce619c4247849113d624fc464855f0aba05640ef925b0f7e1d84494890b14361b6451084c5098e4062510d01709a6453250dc48d0ce619c436c914b01821772508c48d091e283e77a8eeb098a3b92504c46500764bf2501c7c308ed27fe06089d10a4e272a4f7c0c1155527ae24984910c72220a4cac493091e26524f2d4b913bf1444768493f8926123c49f49d5a2fa207c92c89e52315097e321825e8cc7198c4dcc58b15c926d60f7968a89ab11148b280df08fa039c26a499f8c42267a4d7c48d0926392c4d3c75f24a1267e3e38664932b210c9e4497da3061d424bcd4c9156524be1cc897c91f31e440004809a726157a3d8c63b11f21ec4b1540c1951e25fc2988995125e1914743877912fe14c440480c1091a124c2488ab314462a743e0863d1f8618544a988cb22fa5acc725821b148225e44dd84410b7a188ca48847c932b24bc35b897e931312aca88497d8f221e14000497993ae4cec4dd493f908623542cc493da9321c044a488b10a092026297893f14d22acc4bc897d127a173c2ed861d044e086c55289a10c7220224bec92f0c8a1de454e49798182275c23f89ba92df19143118666927f29a4a5d892f8182275a48cc0cb122d243e379940a8bfb05343b785fc8183030448c852f0f8e19a2060c52f01822464334480989261244441881d14e226ea331c21d092612442f488330491058e297806a81832acc32087cd018225e40b189bb14d210a410e84930922188c33196b31086186453a81811012066453b89750a6201aa404c4510f7a257c1ec8a408cc711443de891910562234124897b03d20794246848f0cc5058e06089790f7a246410e84930922058c4d7845f101221a44a9882b15ca092c12489110ef603cc0c88a5f0b6e190c25e85b50a9625bc298841d025d202630c8a5a82c703043de8163123225cc228821d092612444418869111620ac4bd8249091a123c0f481e520e241bc2638ff082c725e43de821d0cea004400284930ce6124449f890f27e220ac416917710625acc42187e91116256430c8a5b08521144797895f26ca) (ReplayFast.packedGroup 6 0x4ee24bac453084a3f0c19d91689273183c49c49738102075a4b6c2af066924fe293893d8e4a3ada49cd4991233475c7cf490188a20cecb01923a8753117c10e9177129e0ea4409489f87a2227a46ec34d07be285a421c2cd08ce46748f68ee108360aa415c481b8c3a20744a08fcb12cd15be3e687f88927186c22f8f4913f2584a248c0f329fd123640e88f11282226c873865488e317644c7400593de18cc23880050c22124c248951311e62a3c7cf8a8288e300144f786110922124c319821b1106232440d8827108615bc54187bd091a389c5058f6f1efa18943ac8a9d292a15745208f4308e122b620689048adf15bc4f74851887a0d82421c9ef0f8629a240dc00513de184410d8493092218cc2f4480587ba4f4a339ca212301123e21381a70c76257a060c54906a10016060800515550f360a6899284b3119432388511d5d05fe31c93b88257191c1348258823727649b24005937618cc0bf811b000a124c248848f1542261430585c50b7e26945538093015e276c10e8843110622dc4568a91150e12344728527079a032c07985330255123e0bf80050ce611c4246848f12fe53248e287d92a0612f487847b1883a4712331c23d080253f20bfc11b1566001408d8663089216f4246848f29924714942817f0196275c54787b121e212f420e897e8f63124c2b9940b15061bcc306852721b119d64a988af2b122392331cab3154a170c46e44719342171454e43f5a49e158a08dc60f000a18cc3df811b154a16fc23883f50cc6183c55284710ce647e4a6f80cb1362282a339caa50b7e2a72331ca75139225d41fdc23d29be100c20080e101b60fea238c5c313410fd62498491043a503c22f866282370fd43df86330c1e124c248811b10c608f48fc94df1ef6100421080cb0eb253f43d189411106087449e411b87ea1efc31980050b7a2a7423881bb29fa53fc0498401089611ac339867500fe046c05e823f0bda4adc3bd87b712a645f4725896c8ceb1efc3198493091e12442db877b0f6e254c77596b28ce753fc0dd8173296a4e2427ec20f017a02a2238c5bd08e2464c2f585ed13ae1efc319860f0926124410e845f10d2254c4158e2888e313f43df86330c1e124c248888308e1177e0b99389296a10740df8095041d13f610e89d688e325047258a408127024ca7f817102ca28821fac0051342171454e87bf0f3e030447583f513ae191ca8386d914aa1f3c53483f107ae43ba1fac7bf0c66183c2498491043a117c4418869151e23c44a9882b001619520bfc6470a8605b40bf81ff0bc209a401684bd11d107fe32385430c4e087c12991812cf209a420893208017277c3dc400593de002c00241f5888a512a049c1bb29fa53fc049840b0802043423e95b9083906be3238a2104a62014b3c400b8c1e1efc319848d0926123c2488a0f24b500160ff8aa513de26ec0028ab3119e002c4eb40118eb23cca005ca83043a18a4319848d0926124430687b111061ef4456949b0de6246428240059566177c4f789bb03fe206c53484530f860534319848d0926123c24880050016183432788f111e6220c45784fd0de6502c20a8f8d1f0613247c4400b932e24fc32b8a7511fa202444a93651465001622987c3029a18cc0028997127e29d44048a3307b2108cb4893b91116223c8bb894f10323b1c0fb877b032229bc2888ed11392172c3d040058c1a149c4cc86330f8611c433a80110016001433986532d020fd447a83d710321e1c49c87fb262a02340d781f4903753244dd45df937625e42ef8a6903fe2a944f78633029a26ec0ba8e31153a275c10e881a8bbf27bc3e1846f0c6626ec0ff80c1092612444b985df29922404550860b24b61f3c7834901a99203042e689008bbf1f0c319814d02e605d449f8a370bbe11c41fa89cf07a6541c526493f891a124c49f4973891a124c55394c9292e0534549893f8c163a64b2e49018f9e449a46ed4971341233e3238eaf08ca4714a6488518b460952404c6290a861dbc0c085cb0af1201606d82688fdf18c478247b18926124410e863524b51b06a4c833b2b19178e2a581c502d620121e6c48f092218c428f41ff937625fc1e680c103fe218ca4b91f9047a537c201840101c2036c1fd85e312e62a1c3068aae8bc7032c060848d092612442f18aaf14f62744502821d0c761c0444188ad0a09178e0658493092218bc2f1821d1566284444188ad13fd19c60d981bd0839178e4f089da87f73e14510830b04a107fe1e6880903fe4714a64951701b605942ef85e30ce2273c5108a2706164b9c5268a5d0f0a1f0c1fd4671a99247140a680cb091a124c247855f1192233c46988b12b6a19c44e488e5139519c6a648165238a032ca8b848d144e1e1452388e51491178ea648165029a545c060848d0926123c54b89d10abe289c4648a4f11a618e43c285968bbf03043388a970c2629ea0ffc0c103fe18242ef85e31bce464c46e8aae83ff03042468493091e1b040a6817102ca07fc4ed8aaf1542289c2af8a571192234c3c295b483ff1b040b28171029a123424984910f62157c46488cf11a2234c45887ef03fe032c07288511392288c4df485181ca036c06580c114420c2c97389e113fe214453d41ff82e605940b8814d018224fc4e88a3d144e2354480875f149e07fc3de8f172a32298a49fc16502e2)))) (q (q (ReplayFast.packedGroup 6 0x1f3c893805b048f0b9c781405b811e132426295e901e60b9c073807f0c961f3c2f18a7300b611ac58390ff225a446c81586b926b1016e04784cd098a091c144817d00b5091eaf480f305ce039c2f1808f099212ec03f864b0f9e111410f927b1dc22ccc15c84530e6e1c6c91740e78c66194c47891771da22bc2047c0f3088a023c07387d7048e399c31381751c2e3dec12092a101be2ac42db4247848e191c79f918703761fec52085490a9616dc06f878f01522ba2123c63315e239743bd85b70322091c5a2882b22fa2acc5a647fb9e7e17b434047d7811e192c3e784450fae27643fd807b05c91fee07985b711d21dec93e9127212201cc80981e71cba2ada073c08f0c961f3c2bf88ab01be039c3fd8aa127122ac427e4ae98cf212bc26d4aa191d61f5a455d4b50a8e1f5e32587cf224e0b9e7878b44811f03cc32587cf0b7a172c2e98b39011e039c55088ab0c66194c47891771da21f5c1738ab715de552c57342e78b7a2ce43238ae90b76152c1738b3308a62c449178725158a2d0c58d85e5167d2ba62de877b2d022cca3ebc0e7031638e43eb8edd166522ae07985bd0b962ce40478aa101ce037c32587cf088a15fc3fd847d115617b42f59346954306447728ae891572c1c70f8aa08ff7168c187910d212201cc03e9013219a1b249388e69115643bc3fd838327be42f2047c5cb011e16f4781cb4d163e5a4c5a2408f888a08e42e58b390ba616f407986810bda17ac0478aa10ef616ec0c88ae9a9de2bc2550c6330ca623c4781845f2d022ba2047c6810bd617b43258bff02d605f459c8445043e541c1738aa11dba3cb40474f19869a0f3a583d6812c8e2c1a787c5c515912d1e307860b168d00963c5878900493c1622996909e07253c3db437b80de0dea77dcdcf1deb1c9469b4eef88a61174b214ee581be3b922f2c1590bc93bae39a83069dcb039c1344edf8bde03222f3c2cd0bcd3b762dd8edd0b651d5e2a487569dbb16f475dc77b2d013ace013854b27e5179e22291a281370fb413e809b0bcd3a9e6bf8dad1d3b108c7b04e99990a4f546494ab1837e2ac2749c24114e7037c5394e79888a087c1668467143a1c5454d940b0d621dda73bc715235d394e6fa85c5179d390e1a98a7c9c83182c3068de49c7311142f6854b0d0211f4073818a801f253c572917722ba3d3cac2897b0e861a749f3800e953b09f454d468396e64d946424495aa0e191c222821f0a86189c47592851c2e2a7424a85e108fa1a241fe841100fe181c2dd84e90d161a0c3c74e2b8e2a502a714c40d246249ea70fc64708d6460412a81c505cd328e305860d194538666c08d1b127e35e270ac75f194520061e9875f1001323e6598b2f8ebe3212559ce4b163d2ac60da802c955f1efc5a64aad8f7e32f2555c4bd09ad2aa6a448e4a9147116c07f89a08973228c25c4aa78c62149c1594a97960e116c59780ff152d2a962938b2e95471d7c5ea4aa195822a840798b072a0e2c8c22a8a969543541c59186472302094c54e840d16622a8c134951724562cd45508b169547037c06485ef0d012a861ea8faa953b385c0ff4a97960e2cb44d08b2e952b2f6c7228d8a952750f4a2b839295230aa41994a8fa30655e2544c021002a062a543c2d304ad0b5e013814305ad2a0ea70860528152a06aec8e0a92bb0aa44ae4a7b84024b22114c3d902aa08a253cca2917b5056e0ad8676828f051c1974a77abb225fa53ac60b0c1a3782539c0e7005929be2138423183d29b6137827114791406379849b0a010e5e0d58013872e004a535d227224d29a6308860d1889299e38b870f03d5298e1ef827d069a3a5ca1e91d1241a0b3c0b5802c94c3119ca514a5f8f9a4ff252ec42906d627d252dcf932b0929660b98efa94af11ac1668445148202ec4d782e7061649748c040bb8362059405d4a55885a08ba529c3432925293e6a88a4d9f8637ea524c5d70b8d291e2008f5494873f0c6e64a3f947e362a520c445273128fe3af8e02947b1f744634a378c1e19548eb94989467207c8b94a2d88ca0c72514c3d91b15289631e93b894471a74495c7631256231250ec79b2449285e13e916a942b052c0164a1188ce4fba507c74314171e1c504c8e31189276e22889da89ab188c26a40419f863132002c005008100fe002803e81b3001406c415b800a056a009c00500251f8600287e0801f001400748c7800a231a44ec005113919de0028676918b001446247d3800a1f4a3eec0050fb91f5600287d4940b459c7e14a0187ae36e24ffccc91f8634023d3c6150ebe1e9a4fdc457032e055cb2849c38882270a4fcc61d1ca927ce3188dfa8d8b1c843da86c50a390456166844508d608841458ee124d20abc19a93b3022a044c7b685f1074d27be3c89445000127b63188bca93d310ec31392851c2e11f434482e7053a201a4f3c6330ca927863088c5e93bf0f5c76e49db889a323a4ecc6270d01275eaec85dd21a9274668789cf9cea37aa4e5d1bb11e527263df8e0c938b191495749c38c46405423e804f137f11a43cb80bd126926eea6485a3238926c63809499134b4fd42814889857222224d0c7250a4e509a4ccc46107c60c724cbc6291edd26569488488931f18cc417c52709c248ec07f8725105d261621f827d069a3aea4bfc5dd224d25ce13e8f72828f051c4b949798e4a) (q (ReplayFast.packedGroup 6 0x122a2adcf772246156c87a4f1b8446481a789c27d1e4e469a787c60f0c1a2f1a038c73f00e21cb2772d5df09bd3b765c98b892d262e6a764c5ed075650dc2d846ad86121ab418143598bfe0d6420f40c9805a29cc0644ebb91e245dc9f84e698c1e18346a1400b8c9628640054e2996661f145a64c3f8c9622f23fdc42f085a30fa35cc34302aa55f2005c00b16651a4e21a86928d4303fc387469392a659a44ac42e793364764538408f8c4a3c8a02dc35b05b209f419e90bd225a217c34d8ec88017023c173805b00161a4c39c8715087e592c4ec8adf0c6619544e58b4c8d271c6c02d964b1cd10b9e047800b0c9602a654e87ce811f016c05485bd05ce1a4c0478f790bd61c54350800a811f02a42de805b05ce02a42e995070152016cb2585cb011d1a867e98a17081a3d52349c0a90b7a016c173864b0f9e1c54005805b087e191c3499567002e4a0471483088d27191c00591810717103450b42e7ac961fea139d2c3248102a60548aed001503c61c58af08153016cb2580a90ef6276474940a981e22cec139854313b202a4a838af1162209ee4c78b408153446c02d964b0016114c054862d0caa23c44a787b916221c945a040f1801609ccb0b80f084e7016cb2582e71d760b9c893800b0c9600043e78715223e09f413990b5223a482c35086b926f909ce1ad82d904fa42d413d827504e643d4349802f095d3a3e21f8e8e9dab4b2c7634e6993b23ada078c64b0f9d02a62d891e909963bb2005cb330016172c58f84231daa03c473488f311fa207c44a915f1d3a053459480a915e23c4c1e889f49cd3016cb258e6916813b560788b1f1682002c2a1805b2c9639a447888f311fa22d440f88951c8a3a7476a8edd01e63cfc2588b3b0a3f18c427085270a3d39a63188f9f167503c602d8ade8017016c58f8adf1dca03c402d8b410c622c7c56f964b0caa2bc42288b45292a20748bb894f001503c602d8b41163e2b7c7878e69168a525440e894f01e23f0c5884f0f95be2b745a24f039c96318a772c8f3103e52545a24eddaa0e2afa76ad2db1651323e6478cbc9d4f18443058c3681e3111c2358a9b1cee39e40784e998f9e44da749c6332b9907c616681f09cfb18443068c469cf301449404e698312035ca8383f1055a417271cd49515bd385ea838b1d87e20ab48774aef91e623f444a8a5c95bb55245a64ac784464e32026c04d00ae083a06bc0d715ba2b1c0aa8b1c95db0fb473e4ab3888a00b4539817104811fee5998b4115e22c4407f94f08feb2d0c2938b3c8e97111423e470f8c6a56fa378c2ad07e24392377c70f0d1319eca0546758dde031427442ad855a1fd46ce42ad8fea0ab20e7c1cf038e00b2156cbb107b2358208acdef1aee2f142f28de481cf0f5c6d6409d9ade376c3af8dd280b7125402d8b33013a38ac08a85bd0eca385c229863301ce399c0ba849b1326037c5588b3b055a3b1c3dc877b0e3653cc2db84bb03f2299c37842ad8cea2d02073c05b1666027408a80e70b7a202470b86330c521114942847d0d1212f459d80a91116224c76a88b31f3e2bb208ac05b013a20245998115055a12563068b3a855b114c9178aef0e362d0459487252ab22c4208ac09d01cf111411e8494813b016c59c8b331c5604542de82e7013a039c5788b3b055a39e41c5c38b16810ab6594863316822c7c5598f9e81cf19ec3148799043e191c8c381bb29fe3acc3a580e6813b18a43b381730ff600540df8fbb097a02741098ae907c21e3a08acb391666016c08a82ad15de2ca473c8b11167227c4583c8f1129e3f0c5a04aef93e20e6474c8b1f1567108c54b42ad80b6532c156438ba2ea2c42156c05b1c561d9c08a8b3316725a043bd8629088a11f4340816b070e0e2c5398ab3039e0f2c9ce82ad081a299c8b54ab396522b24b2a8af0822b2ccc59c89f111fa2254229922f00b6191c08a94cb230e295c7538725162104565998b3913e223f444a81151566541c5944ab388a61fd45018423163d04565998b3916762d0408a893f16212a8606588e4952f114c47888fd27ce22545014919a6f62b0a3b4c445043e107c7ca82cd0e591d3e56593651641039e2db83ab00fe02ae539868081532ccc5788ac922722c7a02dc05b088a039c3138e170b96246473381751ef61abc12080df156202a4950874f1f76530c53940a99c2e111431381750482037c5588f7b0b964e243fd8769015212f47dd80870156084a48cc0e70b96385c3138445123218cc475928508fa1a2425e8b3315e22b2458f845126ca3b544454919892a039eaf4863301ce2d3459d8b41123222aa073c05b043e039ca7f8af10ba657a455084bd0ff617b42f58e2f11e22a5a550c05b043e039ca7f85d315421dec7dd93130ff52a8657895e915ca25644598a978ee2276659d88e98a4e2d023fdc44502e64e2474943ab8bda4e3a073c64b2bd20b9c0478bff01ce467478140e7abd2023c96d82e70c66194c57888f1129e52e48bb93f111fa225432587cf224e039c3fd84cd09920eac54b901322360794288897b16851fee8868f1f2971023e17386330ca623f444a8b33169a2b247978b2880b7111402d823d0c961f3c04787fa91572c7c7258b448ff71dd489b87d7968a2d343af8b1e811f016c047807f271229cca5a47378a4e570202dc08f00fe111417282e70c96) (ReplayFast.packedGroup 6 0x33da09dc57f06be04ec6a2860d0c623e7c47e88950e1a304c463842908a63a4cb488a0308d207343bd8fd918091c3630686311f3e23cc8be881f11e213842bf821b22be49fc72a814f1aae56147f088830df61d1443389270ec504ee3068b5313162e445cd821b0c62138475b8e931f3e1c7439088f111e6220c40f917d0e8e457cac28fe102761bec2a9870c86bf0d7c49f8c510c1a113c5158d7f1c0218cc32a897311e5238621f84fa86bf113c306893f06be2f4431986f311c13b166638d471cea302a6b8cb7716a639d45cd4cf79a06380473a8c5098830cec5c24b9f87a213ea463cc131e5e301a25cc0f90f8603e446384b911ee2e7c6a08ddf12ea2bea5cfc8c711ee2c4430688c7097203e449f86330caa23f444a8d031467113c70b48f78c9628ca463c0f9118e350447b8b9f17ee25d46204b9f8c2235c44c38cf691ef311c47b844f0c222e7c6b8c6110c6224f629d865491ef2d6c5df86111279231e07c8d710c1a23dc6a286311f3e23cc40f88c69d832ddc7138b5291ef183449f88f717f2261e212833b130d385e19d93789ae3183407c8d7108a6351438a835f18a22e7e38a863314561954479881f2c26032c183827d1afd0d7e5ae821b084e18cc75b89870caa0c4447888f311fa204c40f889522be584c23b80cb06be3f4c5cf4d71888e183407c86311f3e23c447988fd103e225438a893f1ae21c5460884470f32191c110961324fe032c18482cf05a213a47c68d4c9ae32d4c10d842722be584c2298e931406032c3bd83d106120b0c409835f073e2e248cd8b8a927f183449f4a6598a223deb588d02918f30447138cca916f05f470b4125824a1bc2386c865118d03e66e78dc71a6e18c407c8dc90c9622f47cf853ba7ae23c207cc64b01f228cc59944b9a89e002a07cc0f91b8d03f606a8ec481f334dc3068bbb187a373c318872501f2367496d80f31f1222dc3f5881f11ee579c72a86510e2a35bc9f495bc81f3183422e8725102a1ef461e821b01f256f431288e71ef235bc67995e7085a0d0c95340f98c1a117439288150f7a1384318821b14ca15fc3288f8111e223cc6b7894f116a220c40f88e70f763e2428e8dd30f0603e407e8eff0a7603443ea84b883ff541c323817d1ae21c340ff810d02120b944f5840101c239e613482548e1b05f4a8386471cf203cc8c08253080207140e5841d0e1a08e41348049025139e673c89a117560f4c5cf4e798d8226845d58b9f17922dfc3af8343088a0394a52946a9ae32f445d98ba707a6108c1a189a11f8603cc4aa895b04a621ec44a8191286a250a2f0c4252d450496323854303fe1784086812513d528ce5198aa48d8310a436045e3840e469a0ffc6270c8e07fc070967882fb191c2f1817d01c2036c510826904a505f632385e302fa23541348a210e1933d637d88c6966f081c18448258862086c1a18824960b3b047e1417d888205f411c4aa58c8e1e64a4d8629238a545c8c18751035d28ce323821f0f9e1e543148449238a5324a8b81af02d64a143a88eb323061a22496c5271675222691a84251601201e59b870115f91fee5528b2c8e5b18c451b470da302103476f967880ab0a3c02a8051132518ae60187fb1ae103c667a822e802f002c00b80f128a50d66166888881e3002c00b80f12a0e4cdc57840f18016005c9c3800b002e4ce4005801701e21ef43e480f3100e044c3968e790e1a13a439790c70c8e10e403b82cd08c60d643258e1f137a0ac400c82b9125a1e6c12c8053083e181c9e5862b0b9615ea403d5e915e2117c4ec870e8e5b179c70f40f18f921ef42318439251a201c394872f239e1c6c7a695e90c66276432a91a911e62cac8dd8ad480ef000c7798406802f005c00580771eea03c200bc0171e3913ee8be8a32830f093c57840179f4a541c00584650872120400580770f7a191c36c8b052c96119421c8017245e3d5476c82cf06060adc15885cb21aa43148108187200d005e323800b08ca095458280770db2592c3de854305b216f47ca80170e6a276486990c3102a13ec8884077801601dc7d38f43001610e403b872d00163e9c71880f1955e03c27d3c0770016507c03b800b0872091c396c7151efa3d8433dc67b0e592c1622c8b048e5b1cb439c407780163e9c00587c91f560fa413e917127da587cae480769f57002c3e48246849f093c5884fa79c623e963de80f09467516c5194b0588ba2c127cad1e92bed3e463c4955c94e726f416682b1053a24b473d8a732aa60ae27c7c7bf1aad3e0e3df8f829f1b150c31286069e5b3cb42db4f898c62511a7c1cc631fce36427bfc7bf17c13dee3df8dee9eef1efc7004f6b8b8a37927b3c5c51c113d9691e8d289ec347843d686252a093d7e1f782be91130a9c444805d083d3cce1548f329ea70b3421c928d100e1cbc15883049e9b0b3414e81a114e6554c9364e79859a10e473c4ef38de63bca444c355055222227a3c6111d893d06209814b24f53cfe33e91be9e57172c7954f338f160f2a796c5490f1d3cae0fc84bb09b53c965a9889b173511d62a484749e474a3c2d94a9384fa2a4a061c1c7018511d63c48368802f10e43238eaf246209540e2801724f611d2790cdbf197a59545f04f1f95462f8273cd1cf1cf20c1278ed539001507660ec8fef1ffe07bc803448b905645dc40f917d11e2))) (q (ReplayFast.packedGroup 6 0x35c45888b078c1a18cc58386549ae335c4299911a9ae31f240054cc79816389c66349898c4a26226adc63119e9351e5e78b7324762e62064d27b019134ae3e18e9294c7111453149a188ba2682501c4531405123e22b848e9a2b18447e44cf58c1a3e7a1fbc3d907ed1ae62938f88871310b435c437b87120dea541c051150529661f68a5898e716fcb4e469b8d3609e23cbc4690f2d24be2bf892e98cb17044c043b588b20ed2283c7c30a0d31262238e76980b005c5a44b8b88ce4aa2525c63d2d2d0c8621283209327109c525495f88a2257a083c5bf020d24f621a966a9263170cb2b437788360dda1dac19b076922de3df9218911f1f147e3447b887e11ea386c0f30055128622392a2839b109c980413d87ae369a022c60f0279002e022800b27d501160058ddf001601148ba8d40808b002c0e68ca88017002c38681cd008a192c13887cf0a4e301430685251c0235144e39585082b1bcc3a042718a4e32ba09ec42906cd0116005852716821c343e1800b0a4e35145c5870d0016149c0e684530a4a22dc20a8045084a340a022c60d0afe32bc5458d03043a4c0478882c51466394c445888f101245dc4a788131afe457476894b91d8e04f43a4819503ce078c07a87230e3e1e1c498889d0faa09c425080d300891056224871501ca38ac49e8993060e0c2420a86b105a202c4795873b1727167c3bb48b788a6183462884272d62340c6578c51260228ac5c98e52839b073445b8b3a936b0afc47bd1e909b922de47b81cd0e1a22dc3e28dee916f23dc0e6870d0c961f3c45b8ddf182657ac2298631178a35046238def0e4a3f0c91793b9136a254a609c429084e312247bc1cd167607349f581cd1bbe23dc3868bc508a6311c3088a2b182635046bb89752c2e33ea609c61118261c946a04c139ed648ba5c8c611084e0d9a0e6cb910016149c38681cd002e2c2c5a1829915f907365c8800b0a4e1c343258c05039a1f3c45b4c058f8a38020e6cb910016149c3868b8918a2149c3238c050b96380472b863312a62234a428f2f0ef636b40e692ce980b18342938e531c02395c9b54b918016149c5a08b8b00161c3447b87c30a4e114c3068b9118a23514b588a2b1a062e4eb0b8d7e9723394c4f888f3103e314493f8df49717002c5c4c527179d2da60aa9650947b10d472688f2941f389c67649e7886255824eec44304ca1eba4c3c5271b9d1c360058dcf01f3149c6e3400b80161f0c69b800b0f8603e22b2c6352bba19440cb88f12d0636b207cc00b01f2127e9f5898f1b9d03e607c8c9e879b1bd437d8a0e819f1afc457821d09c203dc38e88690e8e1e1c24e893128e21bfc44e400b879a1c342b2857f01f239a424f80cf130e114431a865511fa22549b28d411a3218d40058d57146e332a005c6350caa23cc8be800b01ca355cac286f31fa5261e7348c7518f6114c3198655146e23cc47e8c6522fa225400580e52b0a4d943798fd318e5127e5cd8b6908a618cc75b95c10caa23c447988fd22ee45f444a824900ce003a067ce69019e31e431a8451093d033e0678b688acb0f342b288898c1a35022b2c9dd0e1a22242288635079a195447e889526ca34641e68d41130e202444489dd0e1a0f346a284510c6a195447891770492064cae0806711e6232c4578e931d6e1afc10e84e110d21d1c50f8d4d0b8a15924eec3cd173124f600580e51c561c5449e4987879a261c4c5c6110c1a30224c3c57f079a1c344448451019e18d424fc65511e223cc47e9177103e2254124849f1821033e2288635171e262c5a9860d1d261954ae088f111e623f48bb881f112a09248af961325ea04dc033931d0072033c0094889879a03e463c40d19136259c06880cf0dea1bec51e45658c1a03dc38e849d28e2239437980cb2816264c3ac814d0ac9127e213915f03c227d21e6c0f9079a183424f853ba2ea377a24fc60d19510f3629d844f0c6619544788eb70e4a127c42483cd002e222224fc0f9195d127624f849d147925ce71580e5127b3a444c943cd8a66434a0e3c191038e07dc20e83cc918f030c20e4299889e0a62432c631195d209616782d109d11cb66cf949919b51c3669b853b9b8e03e430686330a761952350cbe71caa31f229dc8f122ee327c91d8dce8973116c350435f976a2ef451b8b7a83ff18343058bc082770f5c97a40fd8c1a03f2092c2c5104903e607c84b9187d03e625c80f9024a35046ef8631027614ec32a860f12ea33f209dc631001624f4af595b11bcd049625c80f902760d7c092872d03fe331c6a38633146d07fe30686311f3e23f444a8d57085228dc7978cc108a63a4cb488a0308d207343bd8fd9197d0496306893f10ca049438689e6824b113c0be81ff2a0e0492432c9871a0920066668d2b084a40ca396cb7717221cb45cd470d91e645f4362d49915f90a6619d870105310d7e07c84b90276183400595b102fa541c22981ff06be1b1444988b313cd1b169b28d151e5e346a1afcb9b17262e244008b8a83ff541c0be860d03fe24fc1af86330caa23f444a93651e5e356a1afcd811bee36bc1ec84230b8a59b209dc57f02760d7c6b88ec50c1a18c47cf88f322fa1b1460992d917e91b1630686311f3e23cc8be881f11e222d44a784e11c4e457c93f8ccd13ba053c75b8e932a261b14ac2871d0e8e219467a435f927e) (q (ReplayFast.packedGroup 6 0x4c402380ee827f18cc30684e10a4e33d451b88f111e630046379177129e207c8be9513043610d49cd845f27de4fc4572822d23161d1409f85410586078c3f34495a2c610e4231849519ea3144a538cae892b0b3447888f323764fbc5f8438581e62c3a152c7c9087a3df438a8f75060a1ac41c28b9324bd00ae5d883431749002e1528d410c1a0a94588802b054a3e3c3de800b2a4e125410f8629293638d48f3871108c247142449183252207e43bb874d0c5a2e6463c8d291a32262c6a644959f1e1ef421e8b99182231e424a8ccb1c4e20748bb91612a5234a224ac45f0c662e647ba8d4d0b8a2a2caee8fc5032e34647a58d28854b0a9424a8c7500561ef41528e4111ce002c0fc8c75054a18344f395fe98eb573c1524b0ba5de48f257ece2701aa3d6a579c1912ca12826293965a932f149c7e2498b8b8a3e1a152c98b054a2cea4c5c00b1316549c21e82a500561ef45e28ca9043a265c2928a0919f654a46d3916110561484a0f8d76941300ac3de8d8093cf00ac005952719522f143de89e6932f00ac152800b1316549c6548bc50c661ef45048de50b8a19444cb88f09413549c6548bc513cf3d746bb81f9188e391440e8997a2ee48ec6ef498b854a3dec015482f94121d022b2c2c513ce389a1d7d2ef22c10a9601587bd00160ebcabb83af00561efc3de82a50015148622e95a2854b1484314949b1c6a1c4415291e725fa118424491c52522036c0fc8777151254142cf812123fe2732152c27b15e107e6a4d8711132e015471a870b03f210ec8e29285083a0a9404b82bc8a4318cc700882f1979031e21e87990c8e119411085431eba18948f087af0c0e1c2c27480c5018e4b6c9e643af80561efc3de800b075e14845b9898f179d0ebe005802b0f7a1efc29083af0975148631995272a723abc7008c631a2603cc27085270e4a389c7718520897718cc3de8aad17e232bc29384bb2b8a32cc7e280fd1e8e321463780cb0e2a3f4a25dc43d1eea18947ce8c6e875f117401586330f7e1ef4005821d131e3804628843d0976394c2b285251b02340c713881d22ee45841d745659f8a15947a58d7e897710f47ae8f751afe340c722842d058a1fb41ff8343075f54a46d643158c1e37ba134c611188d00ae0158269167500ae1348d41005609a4579800a805709a46a083af001609a422e8633058a183c18a84650c8e095475784bb1bbe071407985251f861c945108953129e48bc015917d0b7a206cb1f80a50eb204cc12c80e100a615542bd8c42875f002c13483af15fa2e3c69c8d43198a18c43e49527132e3dd463a8c09131634ec2e2899b2caa23cc68f881f1e96391468b4afd801609a41d78af3862a549c6f743af84d235040058269075e119432382551d5e0714510860f097614946ef8fc312a6207c052813301960384071889b180112ee22e88150e4a377a1d7c269062b14ec654426984d2276418a426995e6002c13483150976149c57e86471c0210cc38083af116e1b647294afd8a4e32bc2938e01058a149c21994990e020ebc4a08949116e21244278e5305e6032cb2f4269862a149c134801715f909a61348af3862a2a2e2938d4484d30c5425d82690015282613b807084d3149c70082690cff149c68143af84d2149c67b42698a4e1494306845d04d20394ad89671025e04cc024867f02120eba33fce53025e03cc48e8cae84d31494579867f08ca191c757923104aa04240e28269040e1d7605281328cff149c657852718a2117431985271cae254c41587b70f72351c9f8923d1b5a2a2c3bd86bf0e3e06440f192d31ec635fc3ae8743141219fa579c6330a4e183432988f31cae3142533cb850b8a342218ac4bb062a005c5338b1315e628dc3188b0a98db355ca4c8cca95ef2d34a4c8af6960f2c045a68e7515bd299e18a8b068f4318c48ec8cf48d73219432a465798da32f22e5c8b50d710c5625d800b062a172c299860d0c661954479881f14ce31e423286471d5e042412a8269014a401409980cb01c2013c79281ed20c10c5600585cb0a66183432b85bd08ba23bc40a877b0e361c947298543195e191ca8387a11f2a0c5232bc65711e2253c00585cb0a6618cc22e8fc30f721c6c68d8cc7062a47a405881332be6181439d4cc7998e002a68dc65711e2253c7e185cb2a0e32ba2e5cd1b0c1a18d432a88f122ee172c5cc86351ec9346e31a860d0caa23c4299884921a531b6a4c8c6e94cf299c8f28c7894cf195c47a881918f211943238eaf246209540e281911442299c36c831d083a3b741e891972ce1299e32b88f3182231b4533827f1ee5331e8f28cae997f3bac09947e78cae23cc40f88f1086a4964b298813026e1d0c1b287e6966f0f241e5841306a60d5415182a1166d31b65cd90811a352cde15c8b3694cf195c479881f1c4e3b048408cbe8b970f8c47884610902100c7d74315a1a6445418a90c28b6331b47138bea851b081c5338309060e0b4493d828d03d5146679185b0897735c42938b41001635c429287c91b3e12ec31492fd1c6a388405882bd00e21b3c39f44bb801635c429395270f92149421e8cc70c4a172c8f0870b10a212ec39f871b0a3216dc0c88fb3195d331e005860d1ae2149429387c91b3e18cc729865311e6207c663845d245e36be38d873e86a309941a84d9f8f92360638a87409ae3) (ReplayFast.packedGroup 6 0x1a464f41c7889218a4233821f069a1a8493281c70742099c2a4878906a1071e1a684670e561e2c1998f19078e043c1e881c6832b042c087802c83270a6c93088de82df01bc1ac40cf92825262034c0a9092a002c034816f048218d430686bd019e194c67a86b108a218d421189df1b59033e228863511e223cc47e9177112a48f49b2898b101245dc8ae8193032a18d4228824b247a253c2bf94b915ca18d430680ce93170ab49a98cce8d7b114431a860d1a76194c67a8cf711164d94358cd7f1012394a350c799043e1124233834d083e0b4c93282a9054e099418788a082df002c24a80a900d21a8432587cf0c6a18340b7865319ea195429286bd0d6223ac6748f668d6318d466c82ad0d62231e9dc86f315191af6072883d0de61ac42a38e528d63114431a82ad1ce236446df842313bd05be35084510c6a18342bf88f111e623f48bb894f112a48f48ae8ed1297229145729365032206540c986b11ac205bc067cdad0a4e36d452880cf19cd05be2a3816f053a1072358c8f122ee18d491e88f322fa20f437995851b7d1a862288cf7111625049b2955b11ba17966c8949919ad01a6054849500d109060728c4883d3119c3139177129e4fbc522840505a60a9c12b88c7048101a6005860d0c96117c03487cf03d256f4b2a891d2bb648bcafc80f303221c6c3bd95231b3907a68e280db299218d412b81e911e20cfe67a8dce83d345dc4a7829d148901a622f90e100d223acade922f0e3614cc39f4069861a2c741cc829b067e433442e811f00d20a543638e5c83c3109c0f08d1513ea20740f496888b63207c6508be71f361a82115d3ef080246ea0f0d15f084e34540f789f481833e8c24640a98c96125400580c10b6202a43de88bd1a86078431a87c31b3a2c2caf341e19536312438a8f7d1ef2038c3588625095e262c1568767055e14cc39e40a983c202a43198d7118de389c5f840a983c2030424a80a883c3002c325849500b612540f0860d0c66331447988fd103e22546428f050d4107860058495018216c42f28c4901c6032c38a86350c1a1af41459617095e262c0f0865319ea394a0f0c8f111e645dc9f3881f27e207841158c2e931743ac87184f50a66439235ec00b05b20c3415690cf24c643a22f2c00b0c961f3c02d8b1c8b63030424a800b0c960fc42d887bd117a350c54e88e70c6a262a2d8c00b018212541f883d10c96016c35e80a98c6a16c409f8cf480b702a402d45b19b5a373c6818c5108623c4209fc63511e22fcc8bb8c3d135230ba02dd0e1061a016a060c00b092a03046a185e5027e030c31985b11ae3207c4798cc48b6318342d8834f0a4e3adc6958d478e361deca68413f9a86119c2bf813f08ce0a6caac89bd1f2255ac39481ea9a871f0c64f45e587a215fc2f280c30d7b31bc64f8bf108a6388a2f2c64b08ce1f3c2f2813f827e32f22f2d0e107320c3416c829b067a433442e811f052a1af489640c180161794061849501821ef43e18dcf19e630f473789e78a6610524cbc7bd132e239c4c5c7c319e630f46e7898b1ba5265e3e18c3d1ade265c6e740c18016179424a8d43018618d406088f113ce1d126a1c6350c1a34ec67a8d7f1b9e314422f8a2a8183253c8bb846727de4fc45728a4505aa06443bd8327055209940608267074217b42f583ab0b7614ccaf74d3b91e233de4a7917705362912061c79908ce0b342238c490036038c06e810f005a3c6c06145e5801612542f2864b117a18d414d8d3b19ea33da69dc64b117a4e8447845e58c9622f4aad4495801612542f2942b197a347cae2846323ce1ef45398c6f0fde32ba539c463063a479c21d883d14e61cbc8634d398876597c942841c8bcb1254005942b08c6479c3de860d0bca266468f8f671e41179623191e70f7a0c7421d89991a3e0fa42f2860d1a7233a4b2a8d608bcb179469c8ce9198d34e653991ec9a3f118c8f3843b2cbe4a1420e8d1b853a043c7308d178e660cca674c63514ce28dc2938e52998f10bc45b87011a11262e29380fc892b1254005898b2856318a4c5c0f7092a262c0054bf391e223cc8bb881f247a389c673498ba8561ef4700853328a6344c20a8e6e906b3db493586f30e2e000c7618ee1040e043c41a40f7801612544c580f7126f50ac5f940f78c6a262c24a80f70e8b33d462840f78c6a23c48bb923d185e002c23188f127de253c8bb8a4505aa0b4c20282c30e8a0d741ee82a9054e23c48bb93f1032606544a78ae529723b4431a923d11e622cc306857f18c61f241b08189018600b40178c230d7e117c10e8c5109c203dc4348747180210ac1ff82630fba24da4c5c00b092a262c3198719198a23cc40f8e2718dd331667a8cae98cf39547138c668e3318cc231860d059a1c64479881f1caa32149e98cbd18eb1c549354b698f923d2a4c5c00b092a1d1431a846313ce45dc9f7898b247a10145b48b9399ea36b25b4c60d11e6207c72a8e27199e33a43e483e928a9279e31a881d11e2389c4cdccf51a05262e00587450c6a118c8bb894f27de0d7452282d507ba0aa44c58cf5133633dc6fa87c910a1262e30688f3103e1f9e72a8e2719ad1d1631a8463059a5adc38cccf5133637d47ba8e00891b10d4306848c8b8b065c22b8b68892b1efc005857f0f3e118c24a813f8c6633dc293813f146e1c646004541825e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c319800b001e03f40f088fd112a072c08892db01861844619831517ed030e007863303c223f444a80fd01850c5609e84251405072e007800b0c6607840e58ca883c309a432a41cb91e245dc91e8cf71b4d030e4c580a9988e04f497a405b801602a402d8c4901c60374061812b801e09a407e800f1952377c095849480b702a4292800b00b611ac0889303038a072c47a405babd618cc00780fd00b6194c654812b988e07846e340c388d6044409540a9801603f405480c3153a14cc37840a9abd6002c166863301fa003c18a805b02224cbc96d871b1d6e46a46c9405b91e203f432587cf0016003c02d80a91639071e0078bc481fb003c5e2800b0906003c59d81c701fa002c231800f23ce1ef43e48d1f1bce3dac6548ddf092b117c99f891c838f002c0e38483a5f607a20e3c00b001e120c24a80fd0016003c0e3826908c632a46d384b72caa3d747b544b7988e1bf46bb8da7085a4fda24ac00b001e120c25b8f4b01fa003c24a871d195112de005800f096e4bec59d44b78f921ef407e800b001e1c840e3d5eb08c632a440484b7038e0d6c67d8def086629fc6238da725ae4e6c0cb8941257a259cb1f87830efe1a7437b892a9013311ca538dee8e434fb465487bd0f921c76af586fd096f20748bb894f1da212dca5c40fd81fa002c00784838f7e50ac6f741c7abd61bf207ec1e9001e2f14007800b01fa118c8f3826901fa002c00792fb08c6479c24188090c66195447888f322ee253c40f871d195233ec9f7923d148a0b5461281c725ae368238ec00f001603f423191e70c661954479881f1e961bf66238e551aed120e97d8633062a23c48bb84830c660c54479917d11e2253c8bb846323ce57ac97d88090afe0e6467d8ddf1952087422f93ef1da252e457282c30e421c7428b88691bde1d1c21987a510261bf41318a0a901318cc23182cd28560c5447893ef195107a60078b3a81fb003c59d800b25f6003c5e287c90016003c31980fd062a07a468f8de71ed632a4b2a8da6862b0c5432a41e9a7da003c3e488f11952003c00581e9022903f6007800b0c661f24af5865511e245dc07e8483995248f46d340fd8c661f24af5865511e245dc23180a919524fbc76882d301e6031e299854081533e8c654400f801e031c0548a510f861fea007c00b001e02a4063942b0c8e3a1c3df87f4818f02a406380fd0f862eea07ec0c70152202400540c7815229444bb8a1114a2003c05487bd001611ac3198aaf018e10f4241957715be10f471380fd104237d44378e6f0de65964a9483e90eb236d41c48d869423294400b8b00815329440548ac891eb081c50840a994a227640548a51002e183454686330caa23f444a8b01084a280c467c3d7165120fe212842315e91b6637985031b9d02a652889d9015107de39783a0815302a4007800b151a29440fb88cf0c1a005c2358d9d23521c6c41f41f7802e191c0fb8633146e2d320fbccf30c1a18cc32a88f5103211ac36c831d04aa299c1e8819103ee4e1c54f815919ad2a7e7048cc719a502a60548a51002e002c306942b131502a652880a8951b541c00740c78f921e6432382210c4a031ca5e870b1d65294600786471d0e002a508c0b1025926a647e8895180204ec673498b953e579a36ec207189101a629986dc801f01a40078b729233207c1af400f801e01a400588518f862eec404d42b1efd0d7e5c28e2716c5003e034880910a2003c00b800b1232117c31a860d0caa205438d835f13162e145dd8425152e2afa4c5c467107d0d7e479881f1572389c55a400f802e18342bf891908be18d432a88150e1e0d7c47888f311fa45dc8be889527e2019c0078aca90a32144005880900d22e244c586350c1a19544788cf71776109454b8bb093172e1406182411892032c30686351316149c5ae8dcf09262eaa4c5c65511e62eec40f961316c5214640480690c1a21442938069179d21462bf845f0e1e18d432a88f122ee4fc403388fd112a23cc8be88151776003c5f04809901201a4005942b002e18d45c28919146e2b2a404c00b00d250ac4048b890c6a28dc5f04809970a118c31a82cd14e64fbc4788cf516ba529c5e846bd8e564e8a35cc7c319e502fe3df8d1280d302fc0348977001602fc0348463120a2aba341c71b29d903deb138b34817f01a409f806915e201a407b80bf0d051ac6233926e817f471422480170c523c3405f88f1001645dc31a923d14222ca2341c8f122ee18d491e894f27e23b44a5c8ae5032203cc38d877b11e645f403480170016548c57b4495a856002a0e3c7c9053e214207bc06901ee04fe3198cf5168103de034801711e6207caf88069002e002c07b8d3b027d02a600b8b0680d3071c03480a9092a350c3e1800b0c6a1ef4306864b117a1124a4d870b0d061ab64c386508d0756f41b083598a660d46395873e838f01a405484950f86192c45e87bd29361bcc47988af2d1e373a034c069038e09c2155c2ab0665071e1a881c700d202a400588fd112a18341ac8c6f084a280c1eb8c9286b323cc8be844501ca09041ac41c7838e01a4138c60d04e21ae22a4c467043e111416680e5235e1ab450e82b9055e3ea20e3c35111fa225447a881911e645f403480a90016152434188092b8a071a341c4530d0515263068657088a03941acd1af0de6561465e4351892a) (q (ReplayFast.packedGroup 6 0x23f444a8f0508a648bc38d96810f0a0b9c6b195591c310b9e16c860d0b8627c447e88951e0a23cc8be845311665a043c0877d0c6610a444788b70f461bd437d83cd0fa62174493833d0ec624fc1738c1a879b098413191bd1355046e237864b0f9e29e46c583cd0a4a114c319860d08464ee4706871b110a046a1e6c6330c1a34ac32a8eb70d7e23cc47e917d112a3c1451c8d8d08523cbc3d283cd0f452846473897e866f233419b4a0b95f2389c56b42479e36062a008c011048e2cca49bc77b1715091e008893700162d242e182470c961f2471a89e994d65322362ca0d1651091e0058b490c1a18cc2e1865311e645f44f482470a4e1b143fa49e993d218cc5a68a37160127a600582479692170c30681cb16921834319865311e2253c5068b2915e24fb4319824713d22d0438c8b1093ff232c40f85c30c1a14e40ab8eff2a26275e278855e926f004449b48458ede211249bc93708ca24144eb89d10b8618cc306865311e6149c56d8e570fe9277e184830708260b3c13f81c90791275e4e886330b86183432788f1129e283459489d127da275a0e3c64f11e2253c0e38c1093af170c3198adf1f8a2c7a4e8c00b1691262e6648e27181d24de0058b490c1a072c578492ba932354a47ac1110281231e0a6876f28f5206e3cc91c52a2e0b5c06d81c92d552026129840f02511c86b028d9c8e3b0e04399949a828311a48c082510bd6050238cc60d0daf149c58246898786324c3c290a487bb10ec93a940902223a1cb5585eb02824bf420783dd25e5195e2938785020d17f62938106896f3404a4c8dfc863b28340e38c0683d3149c60541c79f8631420a0c4ff0ada070c20e89070252012411d401180221834005864b038e050431995b30ca623c4479894f22fa07a408896ab1bae283418e91c52a2e036c0e48d9c863b16c43e7872d224e15b42ee41e9801600440e381411bae183418e414188c6479c0f481111d0e5aac2f592fd122e050420e807507bb020468b813083d3118c4828a730c1a18cc0f485c30ca623cc8be860d0396195a0f4c6330de223cc8be8463120a29cc1ee41c78c96002c00881e92b6612dc2d8860d038e2ffc319865311e2253c5068d9d0bfa0b5e8e280db29921124314821f08d213fc20e8257074e0b5c38586888bfb16c43e78533105d16c6a2795b10f9e25fa0e3c6330ca623c44a781c6896f183400581e9063a326c699898f1b990c760e58c9e862b1cfc39d87150f9d07a6008800b03d2549c18a831d0b861834317865311e645f4478894f062a549c506899907e631b218ec6330de223c4479894f22fa27fca4c8d531f8637f218ac465063a55dc0728e3d2b6259c42f592e304aa04241fe86d7009232fa0f4c64b03d2170c18a860d0c66170c32988f322fa23c44a781cb141a324c23089050cad0c56ad889990bba07541e1908483d318cc30683150de223c425b87c903d2438225bc8f322fa0f7670694991a1d0c56319864b2b622a044eb865311e207a66a88849196d0046008800b03d230f418a9527069e12dc2e18c5118021fbc63143158c66183418a8c5d0b86072c3298be311e645f4a4c8936862b118c30682cd062a072c5f8431597da31349f788f119e907a6008800b062a07a430686332b66194c479881f1caa044423582212bce0b348f98d6f051610fc171cee1055d07a618a80112a4e0d3c00581e92d3224bc479881f1c4e0b8c67341e9801607a21a7c1112a723d4c99c4315802218340058633062a56cc32988f3103e395440f864b17fe18346eb892f0396322463e834f08ce0b3423d8c750b610c5618a969911e6207c71388f1129e18340e58a0d0bfa31a4633834d086e0f747a58abb0f9231c22fec43923761c6218ac00b285607a43198315087218cc2fe86f199ea37ea2fec8f111e63e8c8dd8cbc896f317c6268bfd0c6624e20e5c45f2d590046306800b0022072a0e3ca431a650046306800b0022071ca9386332b66194c4788483929e34dc7e18dce838f18340e3863309065a644789177129e494c24aca0d1925120e3258db9196e375c91e965510562a0440f8f5d1529071e30681c72d3223c44799177103e494c72a8c9f16d232120e3c9691bad0046306800b0396002c008860d0c66071c32a88f1129e293c5068d2907e73f0c6d643159b7232dc706923d22ee1232171c60d03d25a64479881f1c4e1f9caf38e631a2507a64e88e0c8023183400580110397304462e845d0b8648bc095c72518a10046319860d038e195409588f307e6117440f917d045a355c69b8e55231605340088d18838f149c6fd8e01147a5a62095c6330caa2054479881f1caa3bec9f68d190e4a35fa07ecc790e4a32ba005c00b038d030e229805b08523e4c1d482e312cd016e445881b26f1002e07e800f27d607a400592fb0186016c007800b0256072c0f08423059a03948d38d7683c333ec21281cb9952369c31a813d88a2277a095c0c3001e002c6548cf711163c1446e8d76818703f40078dc680b7003c59d80fd001e4fac02d40a991e6207c37e405b8016003c07e805b0186149409582210c8e044496d81cb04d21e6431980a90ca616f47b58c471b8e150c312813d08a628ac79b86070bfa35da0e5c6330c961f3c67d8c471b8e37bc218813d08a6231c73840a991fa2254479881f0152579a095c12b0187) (ReplayFast.packedGroup 6 0x54a46dc40bf8f7a192c45e89c90b8602fcabb864b117a11943de94ab0c1a1f4c7c140bf9392170c32588bd017e2ab40cc8337097202fc4e48337155a192c45e87bd0f7e494c6c8882d10f60ed48f384611b7d0cde55687bf24a650b46314239903a208419b8882829f1114072814f04710a1e005801109761f6c38487bd1ef218947be87590e2a526c400862f0c1a30f46e9821b02ae0a1c49894e509da1b34468480180221ef4a9c47db8f7a54e46eb470980221ef43259539117912ee3ed80110f7a3de431287152936002c32595d90bba200425d8d43033242149609241187a26346e944bb80221ef47bc8625001657643de8715293612ec7be87591ef2189438a949b0c1a066422f92532bba20ac418852512b21cf438d81a910123d2c3844809a4a620ac465860d1012315cac08c229013494c415845f0c1a593c4ff8d869003375ca158cb71aa2263c6fd47db8016004455689c90332170c30687630fa7149c7bb476388be57723a7c62f2d411bd61ef92468de30c14a4e87b281a3034428e46818eb2243c281453d869a0f7c79e451b886e54a40ea44b991d6177484293ed03a912de3258a76896b002c6eb44b38a4e12e21e6cbf11caa3212173c2d30d6108e69158e3d047217ac0b58a21101107be1a683df04fa0e349af8e50829f0394222922b0d0208e427f85f102d649ec74b411b81ca0f7c13e91a7287a0b3c1878097054251f200ec6bd2a3a00740e440d1896a12cc29e80d08023046c008860d05ce07bc2e196810f0a053c594860d0b8627c447e88952d021dec5808a3317162c420a7c0110c1a07bc2e189f111fa2254479917d08a648bc38d96810f0a072c173811b029e12dc1e68a332932146c3148d29192611ac0888f152a1a0e9a28dcc9510023c5423581111d0e54342f583a6879b18342e189f111e2234cb40878508a648bc0e5863318d223ac6708539079a330408896ab19be06442708f7124b6146c73244b78236004417381ef029e18342e189f111fa2254479917d2d021dec0e584b714661094a4c8a0307a21bc437a84670d42488a37ac79905ae31e2378cb8b069a31ec9bf86f4896f046c00882e703de053c30685c3039616c4229860d245e1c6c25b8ccb18de1a8418944b78c1a27c42d896810ef623cc8be84b68b6324fc681414f8c1a170c4f888f3103e5a043c2814f0b62389c61745b18c1a26a44f843cd927e337a0a7c60d0b8627c447e889511e6207cb40877b029e28cc7138b8b1821053e0a783cd0c1a170c4f888fd112a114cb40877b06b6300c23c833d10be24a45c58c030c1a170c4f888f322fa5a043be8ccd17ea3d3c3d289ff0df61d8a25bcb8b18d9053e0a783cd888618342e189f111e6207c60089ff22be0f7c4638d08829f114c30685c3245e1c7c4f888fd112a24fc479917d103e23c4b4087850f021df41ad8c0308f20c44601860d1a0a2fe44fb87a50436457c37d8813029e1f6c46241ef85ce004400581ef0c660f3444988b30de10f3668784251402280a0f7c11b0022002c0f784410c1a192c1e6888d112645f445989f11a1e52647068a8103021dbc45043cd83de0d34306864b0b620f346a88d0f084a280c1e88b8b0ef63b1c69589530a4e45f425b8f3d15010f36229860d2d0248bc3bd871b079a35443508467066626ec78c43cd8c1a27c4479917d2d021dec5c5892b199107be1e681ef111622344a7881f1d8e24dc4c541ef8e9e354462e92f503de2e2c1bf877b1da91d3e306968113e21dec479881f1716262a1e6c60d127e0f3444988b313e23174b5896408b6324fc1e6ca331a010b9e08d80110c1a002c17383cd0b62170cb4087850e9e513c594474f8c1a16c42e189f111e65a043c28709ac2e17ce61789ff1b6916c65a4864b2c2e1c545008a810a0e25cc62e43cd85ce046c008800b0b6218340e58799079a513c5318af0879b585c30685c313e223cc40f83cd168a49fc56f43cd8e2a585c30685c32d021dec1e645b19692183432596170e2a2a04b40877b12e60f322a3c799233a11ec2f98708879b09f41ef8fd31d1e2594071924127390b9e08d801100160b9c1e6860d0b8627c447996810f0a114c3198dbf22fa10a47a787a5113e0d9a1e6c2e70b86151c1a68b4d0c1a0f322a3c2e70b8611bc32585b10a8d1bd674181c3144205022a3c60d13e223cc40f8547087e318c213915f045e09f41ef814d0196484a2a3c34d079b27c4479917d08a618cc2148f4f06ce1d641e88e5085cf18cc3068b4905ce0f347068f2f1b710b9e2a386330dea0b9c47986f08deb15246a84547927e37ea1e6c88d112622cc4f88655079a383472b8c5c879b03942a395b685cf45f440f834d087e09f41ef838f071a1d640a68f4f22be317a08dc0110016046c17383cd163e18342e196810f0a072c30689f111fa2254479881f1ac2321437a8cd70fce28cc61188f51a311bd6642846913e223cc40f96810ef611bc32584470e2a16c461184270a0e08bc1e880cb13bd0f366c582e78c1a18cc78288931166108c1ec8cf508a60d9c2e18dfa82370044306800b0236170c4f888fd112a3c14479917d2d021e043be845305ce1d3c4b58429111e22dca4c86f50df61f4c42e833d127e2c6a173c0110c1a002c08d85c313e223f444a8f0511e645f42f280110016046c2e1846f0c9616c430685c313e2))) (q (ReplayFast.packedGroup 6 0x39d44a08b4f22ee253c4008a4505362d5a0c7c2ef031d0d26713881d08a64f4471142ed868651a20c7c62108e6114c9ff853516e62d8c1af881d22ee4fc4768819101e60d440c783d10691063e29a862106a22e940c893ff16e638940c78bb10056069c1768bdb0cc22f520c7c6bd08ce0a6ca7688df0e52104c202818f079d11ce9ff87bd0f8e11cc73a8b6288e7114c5b28b751c4e03547118493103a0f441ae8bb286a3110c3d7876d0ece0abc39f42ef884a4ffc29a862305de2f8422987c1293225044a6889508ee398419083d1055a0d745b94349aa3a0ab2190c4411cfe05ac20e823e85df5754a8187c729361c2c34b86432992575429a835106422a248f789c084df2f7c1378bc517322b041a482ef15710d261a489c515950d2655c833b156e00a456243218c422772137c26f06422ed45be8b8f0f820c8e4ba8bbe864309bc5cc8b8517760bbe3e083b481a708743ed870106760b14214844f105620c4426917d0ffa0c84a1082f11c7e0d2407d80f501a61a943ee883b04f109be5ef826f0d6e2f82137cbdf04de2ed45be8b8f16de0cec0148bbe84df09bc17786210f8e11cc5b98ba517320c8c22191e10de62d8c2688b8488e71f1c31085352baa526c41494c9238a540c38589dd02d6107404c84bf09b109be13782ef977a2e1c5cd8b75067600a45e8426f86b620a45b9853504de2e6422d82ef18822eea177c47316f62d6406a82c50c360bba239cb8516c60d1e16287e684df1f1c1378b9918820c8e5bd8b591c4e20748bb923b176d09be416821d08b611cc4c88b7b16b210ac1628e2715fa2024320881d0fda1bcc37f86f904de0ffc8bb894f10aa1cf41a383451da21c6c07d80f506461eec3f086c70ced11ce22d842308e62464446482d971a2ddc75c8b5290531f1c29a95d51c6a202ea828070901303549638e26900310943e09632829f05f40a743b58c320ed23f3c61b01aa0bbc71247db86760f4c1a1880a8fa73efca424147828e29f22b6c56d2055123e1e9848e8ec7186cb09474f88ce287238bc4470e2e0682384cbdb0dfb24bc5d846cd859a119c72146898eea44ba2b6cab501aa2ae2284cfc3179d036609b80d8892f0f444bd43b58676113cb53426988a65504a5c842914ba11e4415962883c3064412f4115a4222eca054c60f2b090046b0e940503a5001e08a8e41000e0ed40f0801104d2002c6f580a911d635dc76d8da68153001c0f080110151078600383b5022a00440f087bd27d6390447381f91675078600580111bd6170c304864b1c82125c6e385090a7a585c0f0450999523c046bb449788921f244f487ae879b1f240fc43b5822a183c0088dee83df21dc1da411583de001c08a8011079a09a613493ea879b04540f787bd000e004400593eb079a2cea0f7c11500223dea08ac007022a112400884970a121a242e1874f2d0223cc47e877b0f0a232c44a8da70a7a37945c581ef1a8228cc67d42d78f32513c47a82d68a13125c008800b1bd61d3c47e88951e0a35da24bc011001637ac3668dc704d31f249aa4115822a0044005845308de192c3e78deb0b861d3c91788f30e3645f46f795850de61ce20e5c9550fd2468208ac007022a00440058deb0e9e23c44a78dc7141a4fb46d34115801600446f5874f11e2253c5068da70022002c6f581cb19520454054c2571675001e0088269000e11bc00893eb0022311c0058011000e02a46f585c30e9e23cc40f915f029a109c47e8895206649fc28383d10dfa369c4228de48153311c6f58c130e9e23f444a903311e6207c72a927f22fa170c2299681245e1df43c084970a0e0f446f78da701521e8c1a68f8b19f5125e5178d79116e1e8c3728a228153114c319923313e222dc479881f1f95001e00882690152001c00893eb0022549c7bd40a980221a2405484971b8e002c32585c30e11125e0548dc7188e1d3c47988f1129e283421b8def092e369a054c0a90e9d001e34487630f7a18cc0088e7d1ef6311c65487d311ce066410d85c30ada494c415882d1066379440f88cb0fd214e40ab8eff1ee24b5c2f4855f0a12001a3e9c45f2c9e35da3b1c01104d21a2400886cc8e131f2450846cd8e9e23c48bb925319511a2600580111bd517ce0cd91a0817f013cb1e4011817e1f0c008456d83321d8a28dca0f186913b60cd8199191112ee2938828866f066c3c291a084af13fc2b6810905ca27ac12b840301c210740e49464850f2504a3c8946817f0a1c00887bd001602fc19b84bb26aa375c3258a190f324714a8b892f01b636740e496ab05ad12ee0058011050e0cdc30684bb1a8656cc6eb819908be261caee44bb8022002c05f87bd079a2d242e1860d15e2066422f88e92bb90f3671a84490c52192c8f3942f25fa12248e2951708c2489c94880db03aa1e440fc8a890d0e0004aec91ff210a43141e195a4866f0cdc0058011050e02fc31983cd0b86265c008800b2a4e02fa1e6d5271bad0cde0058011050e02fc19b85c30c660f344cb44b9a5de579a1e6c00b00220a1c05f8337001600442e18633017e1ef432583cd1eba3d2c2ee851b07861e4434490a524a61e142f9882a879b170c30683cd0ca2149c628843d0f7a18343f3881d22ee21dc9298c85076a54a464943cd91e223cc8bb881f24a60f3219bcdd7087a1ef46878cb718ba389c40e917722c2) (q (ReplayFast.packedGroup 6 0x1ca42028df91a224ee43de83611b1e31846ff8ded1c1607e470348bb912e227c453c4531a22318465d8ded0c82389c40e8193a2ee253c76893f101e60644a768fd70325227e44b829b00aa54da44bd52d112e37646888d5508a60cec6308e251bd9225e16b88719bb232ec6aa8d1110530cec0148dfe900302bc2ec82168933126411847e78a42254a3ddc0ad23191c7696b8e271bc50b7616e88128de30aa498b439782a60e5a194c41f06520f3a146c21b084a055414642f1858a28cc3ff82f08327119c0c94055889218a4a4f805482cf13fc1a683e102ce0a8c45d436f815e3da2192c2ed064a0dbc4168f7d0eb23de43128dbd239a381a1b7c35b064a54c47738423031e0bb4a2787150f7a1c74630821b06de18946aa8dbd06860b0c4a98fc31bfd0b0e43682c30ff90dbe30d821b06b654c42118d551b7a1f9c7038cbb068637fc27087251f8618f444f89531c1621b4a7e836f04da2592161c2c30de11c763de8ee70846111c38a824318c23d2440080cb11160c2416183a91b790c96176818f105a0c947bc85eb230e32ec7bc862506b635543f3837f103a45dc91d8dfe864b0bb4192818f06b632ec22391870e3a17ac250471d88d2541c0dc83e7118e2cdca829316864b1ef46aa91751bfd0bb6688818f064a1c7417687bb1051216e3c8944d000120a60c788291b79210e39a873307420b549974829908632ea3ddc18f118a389c40e917727e2363c6de8e891c16064405683ed1ed10bb6688835b2a62216c229821b08460bb47508e872d56513431681911b7a0d0c44b887910f61ff44aa82c30f761c6c99742ed9976114c10d842306b6389c712881d104221bc6de834305da0a344098e0b029a1f9c4148e6a90b73184314844908fa47143ec810f1a36398414e838129351c760c783251a221c749d58cbb1c4e20748bb83e72a4120a63ac86252a9d1c766308629089211f48e287d9012a043c15381310e3a0cca192c3251aa90d1e016817913110c96688818f064a0d1c4628dbd1b1e110c4f79389105232eca7e94ff0816260c510484f89c21c9444f484b89c20fa21a3cd1106b60c94227818f0676229c1a346918e4a2a12275c179041d0d1e1a384eb0f7a108c1ad8c612a6236f4314844908fa38d4ac4814d0eb20bcc78b44eb8676108c1ad8c612a6236f465d88850126382a1a3c2c50676108c227821d068e1ef46308dbd238a526c1a180cb0de6212a1a3c21d06b654c46de85e10a422232179c2c5067621c4436884f111a0bcc34885e0864b063c27583471a22086c227833b058a20a465d8d8f064a461ca8387cb10b618b47058dff1e72381a468c109015a178c10643479a22113c19d8346864b32eca8080f3064a37fa463c0ad07ce0fe2275c18f09d6063c462cc612996363a275cc6106b618a4224847d238a2a0c27587d8914f54c47124829905237fa388c7110eed1c368c395010c5a1c32064c0e5144223540db80c8847705c411d48a18ce2083244fc539281e06a2442c45311fd21561a183d32a992116185821490873a844f7438d840e04a204dd38901350a3630d80d52c76208443787ed07a60d0c1b794e71c49059e1f3844704fa0d34728838d0ece059c146465987da196241dd6ab022206c40db82071015029e14d951b23220f9c053482f812a00b2053c10f0216029c01646f1888e1bc204dc2cd013520b6a278c60905350b491d480b815a04a22f1c16702ee00b204dc09b0bc520261f3951c900327d423b844f18ed1f9e6c7815f1c0d098e130826310251f863c28bb08fbb0534a0b46ff885e10d45aa46f9817a04822d5c7010b56526234bc0cb00d118de86d94988b573a544a443e98c6e5362148c291066509be3238e7883f3086ca0185391d79063e5ef818f03f209bc3e6945284df09bc56443038f9a54e2137c3e90872518c3e685352a7254d449d840d16e62f845b18303113620748bb826f17310c0e0658303056e04ca2b2c59117b50fa6a2f8ac883f3063c5ef8ac9178a07e49ff8b7303f215bc1f4881d06bd0fa60fc87cd2812117c3208405127614d42319177049603cc197822b856a04c20fccbc5159209a40fc822b0f9a14d4417422b8d6e1a5c5b68643125e2dc20fcc26908be087449d87cd28920fa40fc85ab0aca1754115456596ca2e9c5cd8b870aca2eca2d5c93b07d21f34a2485350b56175440541f992760fa43e685352126501c07080db105e10ec0fc8e3515121a1c038426987c624ea115c77503122d8c5d28aa320d2057c5ea418f97be063c134822b1775142630f857884572b249ff8b7328c6517c1158be086cb10fc421422b8f82114c166955b16c60d94156897b111608ac446436586ca384c50b4269978a09a45dd44d1886a467a134cac917be063ca2f946308a609a45f0861908521f045cc8b6316e6134406580e30ec638447a489bf104e1bcc1e882ad129a3d6445344d18f82114c1b28ba52a8214221b2cfd306370c6c37983d10b390c6e13e91a71e26391ca1e426988a6517ca31821d17c2186421487c117322d8c4e384bf0f461e9444d837f0de6032c7e98ba504d255041b2888b2972204c8bb831b1da112fe229881d103e21247d6426fa4762f3a0c7cbdf031e09ba239c40505a63c321a8c52f0e810bbe3b38266831f2b245e28bbb170a4ffc177818f17c2186438087c12b0a) (ReplayFast.packedGroup 6 0x32c33746cd86762bfa33dc007159119be5a68b010b562cea23ccb4d08de38a4227847915da301400b862f087e4d8450d804511e60f44337447988f20cec5804479969a11bc714844f085211e4446881f2c962b7c29496128cdf13ec56f46018c963f922f9c785141a236c47645a59412389a22acc0318b248ca223c611203510360db92e686c703bc09442cf8c3a10ac06a82cf293225044a588130fda0d8a1d3c34308aa55fc9b9439b841a05940b88a2686ff116ca2e42f5a9be05d445042d18c3a016c2ce952f2c5d0b3e38080d505ea5262161c0a104122852146c403264509d6201814a84e7447c80581ed20cd09be831905503ce3fba135c08303a504ee05280990059007600e828d04fa04ec16181dd04d61c5450b8fd312ca0b3c071826f10b509aea27839a82770a3409d941f0f9204ea133d2670e2a3df43b3826a82770074146813b24ce09f422382670f5a0c143b382d10e7249b42f942678e2a007209dc40d058607747a2801d051a09f41ad87bd04ce04ec38a9617142e3f4c16880cb074e065c2d28273283a09942f986cf0a661cea139c71503ba0b643cf896304e6423484490770d4a09d441c88750e061b947d9413b84fa111c64e8bef194e324477e813b102e3d244468cb10196207c3b791a706fe104c8ee43a79b363bf41d345f3803a0a3413e95368b4b111c549827320f911b63cc801b233a043c2d2440d851a0b0c0ee801d04ce0e6e38a8a1705a21034b0b87151fa609f41ef80e31d1e3c9c920826505461bd2146c39b28560e6c2368d8f003a0b0c7b786090e2a111c4438d5508ba0a346de83430be511b600e839b088e06b21cdcdd9003a0e6c18682c303ba0b643cf8715048231241be952d01960fc4229846d21d6433c3128f790f7a0cf442f89150cde3d2463045f382aa10b410d955f045a09b440e945906090e6e6ec82671b1e355400e8715088e0e6c3de8f7d1ef23d84312867a8737114c16193651116253c7e18c4f07363772236c1dd031221c482e959518410e6e30d8a2a8587063ca5082c28713025429985d315550b0e00e818f064a0b0a184c30706120a2420682cf0616095412885f5021a178c7a04325815a0fb41cd42c3803a063c1928c4901960df4a98883b071218946ec801d289e564c229801d1ef21ef4a2783a71b1e114c00e8f790f7a1c54211834305860a3444692f4874f30b47a48da487130074192837d2a622a6c1368dd91b1e108c1468e071b7a0d0ca3a437d8036043c36e85a50d990c966ec8d8f064a37b20dec1bd0366081a1b9c6250eca12821a9d42b054b1f2424488ad05490cdea7f938914410bb618585ed0bd60954129840b021a288418f814a851b20b400e4267a89e007600e8d1083e71f247a141af8c720cda00ec1af003a3d74a9387c91e863d2c0c7899519760a346de401d9bb2099c0d78425003a239c1c481dd08a60bb47a28ded1c0e0d4c630871d1c4a055c40e88210676234c40c8d55022211ac1b9930303224da40f985bd011214cc0968ee50e810dce6de944d1c1618e42f9435391ce381c0ee8aa50f22513470585dd252217048a342ed803a099c40d8ded18c2389ca838827035e239c703821b1c1618e429c88d91bfd0b5ea8081b909fe0f84468401d8f7a099c17681dd05ae114c00e8f451bda388c630401d84ce0bb422981dd05ae1ef411081af08861e641a684691d2e0d4c6aa811124ca0b4c6f68c611c460f4400e435388a60cec6f695ab18c10b5e0d782d702fa216a176c7bd04ce063c1768ddd12ea34fc9d58ea110b5099e1338dd8861f14cc09842f9815a0832133c897035e063c1a982671b7a0e9c3de88e706e50a361468c6084cf0d4c0c782f9035e35541be8e350ece526c13386bd0216043c18794c8874f1094383437d884a1ef438342f9843e3d140d784430f320c3423683a71c6a526ca6491c506fa0be21d3c30d1dfa1ef470b888b129e3f0c21286011e2232b21a9c353074e229c6aa43a786a606bc31488291c6a1db43b38d5508ce1a8415783af0666043c1d34829835e0d4c3de8cbb11ba3552014c33b00511a4621582c50d210ebe085950c86a720a465d416986a605a4a3241af835e52841d7489783ba0e22439c0ad2a4921ae26f8e3305810ebe0d781dd1bb20e261768dec862712fca4a41af835e3442146c3af0e3906be14681af031e10f43e495270626225c31287af0eb20e246108c83288235d21c4c18f18c20e24435887322ee1fb48b08e27194d225e1899527031e0dce630871d103a45dc44b43138f92549c8f3862925fa1fe471a8489089605343ac83d11b1e10ac1a1837310d635541628813043a32ea146c3131b7906be6888d8f1bb206bc1898bdf1b7a1134630828d1bd9227e215886d295e1ff244bd161197521c60c494ad20b906be0d78d108c03349cb628daa835f363c18980551e8a0fc40d7860117be225c43887bd1c6a526c3b587650e1653a40f54871885606bc4384897912e1ef471a87591bb232ec7038dbd02b24584a368f16912f10ac438cdd90e0f32ec7888dbc8c030c4c02a8f4507e221c40d7c6290f324714a8b90b1219e216c1748647035e25f4875431392d20c4a1b0c29b022213fcb5588df03860b4c01680a30c0204a2189c3131bb1064e22f81928627227c3838897053654b445d811106261af446f92db0e36)))) (q (q (ReplayFast.packedGroup 6 0xe5c3f48829995224fc65747e98192327a245c43509151efe31a845b008a53c41b380ff084a341222ac45b0c6a316422a94f1067603fc68141cd8c6a194c47e8895146653c407f845b039a2fe23c0c00716e11d6e746915c8cdf183c4f045e5814200b22cdc9531f851576307860b196914766378bf12d6232a227dc00717b5127648e80ff1b9d0f6ea65800a872f004c68c434b8f0a166a109cf3b015e05345798214833f12742ae415382e652d433882f8815311442148635043a183c2df8c73256a0114aed88f111e6069c0cf917d07b63d3c054887d0eb60b7c1a5403f8c22114431a88f111e645dc40f915d0496457cb09815d02a600fa06cc0d5092502de9e083eb02e6084c17c80ad261a0c3a009c6f5016e0fac21b80130c1e032463c863516220ffc06c89e3182213ec47986551516350206cc3ff19960e5c06c43ff8f7a3d0a1cbcccb08661e7c8c985ed0bd635043808f430f7a31b49e08941116e1c542de8e2e84270fac0b9967105f2036c0708ab082ef023c12540b780261e7c0bb80c918f234dc37a80130426332c1cb8d4d016e30440bd8b110852114431a80af1a8228d424683d122ee3b2c2384397816e304421f84510c6a183c349893d12f60f4427d882b11e6092c32a8d450a2252e2109c6f5002602dc06ccc111cea350205bc0b712c2353205bc0b70b7a16fc6a885df162102de21484510c6a087430792b50ca6011447988b3103e45f47a780a90eb2036460880b71f96332a06cc3d11cb20d041ff82df14b2332a05bc43f08a218d4307865317222e7c479408f80ce036411640138dea004c0f98d5680271bd4064801318f2355c04780b70f7a239c3378d50816f35442df8d4d0f964844694408f9a6e1f0c229808f0c6a16f46a6860b1622532c0578c11016e34a41f081c1042605348af881d103e45dc4a788f3049652e46a285110ee102dea658c11084e02bc2998d4d0c16287c2298399152e1dc4081888b016d040e31a9177129e4f9c8ae824b297258bc79b819d0a22147205bd54507a226d2009c0c9002631e46ab80b70f8634da05bc6f51a6e354444484510c6a0874a7895db00ce069c69487cb1a9a57e491785390f02496c05b86e70a2e040a009c0c918f2355c31a857f0dea023c50f8d371a9a114430587c32bf2194ca7895db11e6019c40f94cb18222e448af9613026e4c740ae80b500250336218963b019a08b401c83968a3b00e401f43e9834e429219bc51707d105de69b87c51aad04e64aa87850fd2165a064c139019205dc68c92b31a6d07d621e91b481930cdc06488292a4e1efa064c83902ee0cdc09c85e501923f8c6b28c170c66359c30681f50a4e13847e187250a3a35aa2f2c3371052549c6bf8fc312a645f42f28d7690bf48147e1451d92a6255ca898b050fd614720fad4ff03ea359a41cc337163d20b61f78a2c90530cdc09c8d6e8f7f1efc6c84177866e05da23cc0272a550cde09c847910524acc16b83370f221c840004337866e53f420584011305165e308821b0a7216fc2cb8106905311e409c92b31665165e5258596903316fc62b472d8e5a364a406c785185d1eb62198c008e931e14594471d800e2eea2c0c4e10b0111e609c84788b03544c28ec5810a3911e600391e5177504e623c81391a3107d607989a0819307d471e8a4102ca17bc0644479827235fc49f8d7682ef001c5d24139827211e40bb871d0de905de0be817700151c7616b87159aa219de4978d2882ef0cdc0dd8161014205dc2de8c110cee0832383ce27170119de1e885068647149c327430992ea312a144c62f13d9053e31789f2827311e40a7813882cf001c5b1414f8f86053cb0b944f2bfe1c54221844f0646059c14483090cee311c6178c5718ba195c6284677884e1d22191c007178a24fc5e7431b884a0cec982414f8f86053c16b94cb0c660c6c6238c01185e0cec1628c510e0e149c62e8785020e55cc62b431b8cee5ac44ba8dde829f1f0c3258323000e002c5c28b6317b60cec40d88eb17621e44aec85dd0f0a44fa09cc46f0c9622f409c8479029e1c7417695eb0636314449f8c46863710a421f844f0e920c6c1844749819608bcb17881f07a223cc3a485bd2d290a2621f833729fa038c14489228edb0c74020474981ba038c1858211042a02542f1471d9c0224fc6f7414f827211e438e814f000e2d6c49f8b5c8e3b18cc2138139087e1c740038bcf1f861c944a98b9f27711ce649f8bca8e3b001c5e3893f17a11c1e17694ff01e653ec628413988de192c45e84790e0e04e4176d193296a038406d82ec82731c1c60181390cef340c49f8cfa82c30cdc0bb871c827328cc445894f058a0cec2278975135a1c7c3918c511116253c7638633111a207c0ee821b0c2226ccb098e6d102600e409c87491c024bdca39893d0d3a058440686768e3b0cdc0dd80a1041d1c1e23c870702fa23ac0038703000e379c5198893116625d44f88bc90b7e2f2a383c323000e2d6c5b283b516a10c8e00383230e072df449f8b7e86475ac4191447988f22c4237ac007173119be2df8d4c88f32c7c237864b143211e433d866f002e532cb25844f2c2e192c5a0936f266119be5a089751601111eb25844724661094567447988de38a423c866f0cf652d48c98a4101be17ac185825301e62d044d08b3a8cdf11bc714867b296a) (q (ReplayFast.packedGroup 6 0xd6c06c94b305be012c64f439d85be012c65e42df818631641ad80d9082a318ca598c3d0c6a194c479917d08661e944789177043a114495a94f1008a457416f80f30322204c41c839d185d1056061835b01b21054a598c59086218d432988f3103e45f43d28fcb0c01105662c80c3082a18d4329843111e245dca78915d01e6064454b88391b7d10561ad80d92966376a061c04b01862fc4061804b197a030c02582259cea32a2061c0c318b20d6c06c864b15be318ca5987cf0a6630f421986b11f2610543d240c386b6036406194b31bb637bc06a8349092636fa061cc5906b6036428a82251ba6114402d80c31b6a0f841ae45158c6a122cb5f85bd06b603641f684c981660852236c29b1ce50fa640c8c5c85cf0b9c687439392e231cc5fd42ed844a33ca173c5bf1a1109960258c6e844b0d6ca5980d88297365c305872111f50416afe85bf242236d2078c34d24e6178c045c22505cd017e2e9931f09b1012e1ad80d9009602b41ad80d907da0d6c06c804b1d0e17ac088805f088656a435e846d1086099438591e080bf0d6c06c804b275611aca7e879100025aac0a7811105da0fa4121830d0c961f3c809904b101656a406585252bd61954479881f01e2317402f91891032449a02fc05f1e0e07742de8201099241b488680330b1a022c92d87f10a2a0412025c46b06b603642b2834d03724ebc1f09273253a0aa4a7e91872a0217d408985e3041a052c4d7804b262e0e4a2b2c46b06b60364a7e854781da2d2229eca0b165911b63d787350f650fa6235835b23660362076c92f165103661a580d9000e01dc1f487bd01da099c8d840ed81da3dfa1f4c0d906b60d2c03b864b10fa11b440287cf100a2ffc75f40eda7a6118c21f82cd0f3220d203bc00701b20d6c1a5807701da20142a391b080ef0d6c1a580d90c9603b44028bff00ee4672076c0d9180a001c37e40d981b21ef4003800b01da3dfc3e188e707d22da45dd43e997b6192c2ee95d916e61e440ea87e107d22ec2192c00b0aca2f7206cc00b064a001c2b6964101b22f145f08e7511d62d8a06cc00b0ada5904192800701da0d6c1a58f5d1776036429e8b73178a0d245b140d9800e0c947ae800b177603b447586fd0f0203645e1456d8c660c94003856d1e1e194c479881f11d6001c1d0456d8ada0c9429e86f68adb03b419288eb0ad91596005828917862e0449c8bca81b32d7c5c080d917590c96003835b06960c34076800b2bb215943838bbb0dee07fc2298b73064a1a8491795f9123a3edcaed432580160c9430695f90fc22f6a383c00b2bb20d6c1a5830d01da001c2b286f70f921fe237bc633000e0b8c32988f3103e0e822b2c70716e618cc10e865311e6117c8be922f2bf2576c48e86bf17c22e1421988b70f4639b437b869d0e86227448d87270a2e159492d47078c1e182c5eb46b191ba30ba192c00700160c941ed45df8bbe2f0a2b6c00705c618cc329800711e223cc4a7881f0ada170c3f08ae48b87002c1ed870716bd15b65b78b4f1c4e2d9a25bd2552b310a762e186fc810f025c14e808685c718443068b5a85ab520c47941f7a4024c7a076c35b069603b4003885081db13ec2bf822106b60d2c0fb84b71e1623ac00386fd233a03b408884ff0a660d64825911b23de44342878bce81db03b42b68ac2851711ac11082cd051610fc171936683ef0d6c1a581f7022219ea0fbc35b0696088443e864b27da1e548ce800708d646040fb85eb0f9e110c35882d305aa150456442d58e662a4416a41f788820884235834d24ca1f3c31486a106661cac0fb487d800e1bf427d43a186be2f1216ac7350e660e8416a833485571cac1554871925e30c2424c4310c2208b241cc3df2a390a7e14f82be8cdf3cb42d944fb801613ea2efc5df16bd0d2e05b8397019219bc00388390f7a15fc7bf8f5d2bb22dcc22d8f4b17aa0d2c5d848398cde4fb406480b7000e2dcc9088bb08f8b23c44a784948cdf1c743e18007072e03245b9853ba2ea2f3a069c0d31d110c969088ba8863f069c5d840b7801e0c9421b80c9016e30143e2853b07d620e4337863313921204706840b089632dc62e8abb105623cc124824b0caa194c0c880f30a4a16f410a812f0422025406e831e8f8b07cc27d40b7801e0c94064853b03e62d247a187bd1c1a343c05b89cf18b9177e5c08e7517b914ee00784fa87ff207ca0c82f8801f0c9429d800f07d60e5c06483ff0bbe07cc7a187e90f7a4f0430684b30c6a3144700848d1092433c9f38dac8bbf0e5c064827b07ff003c1ff800f07d610dc3e28af10fd246cc2058cbd0bbe09c23e2c1f3001d14ee005832507fe0e5c29d87c4905f45d46fa47e9a71205cca5a80db01c21074558809504191f160648ca88f7f028441745df91e223cc4a78abb1f862faa24fc5a3042905de3e284270c6a113c519805b111a24f48bb881f02ee4572192c325072e03242ef849f196e1f0c30684b31bf5177e1928dea87b7001c5e14325893e1f0c3f4849f072e002c43e83db0bbe0c9460245df8c1a12cc532444788b618d43298447109223c21edc00b10720f6c30684b3001605cc9c48b410bbe52d42de841d10e21efa43ec87d0fd114668f4851890fb14ec1cb487588b64c02438c095037e0f44106449f8fd20e5c24f83970fd2371c4518dce9073278c60247e98192) (ReplayFast.packedGroup 6 0x2cea05ac35b000a004c22d80a9016e03643b793e90f961bcc05a8961019a034c519833b05e2222c13691771fb63a241e88c2f1c46369a069c35b01b21f2c6ce84b91d1103361ad8005016e036405487cb2422339a05acf5d01530d6c00280c9016e18bc05a80f101522fc42ae857f2bfa194c478894f01b2034c066849481a70d6c00280c915e202a607880b506b6001405b857f0026036409b815d02a602a41f482e70b7e56ec0668a991c1237940698db48153057409b835b000a004c22d80f1016a02dc31780d903ba194caed88f311fa069c8be88950356315c6318c01015230f20d5c0cd0e5a28cc673415d81e20d6c00280b70afe2d1cae5835b000a004c05b81370c5e194c47e8b33112a052e5198b00826f02d41ad8005016e15fc06c83eb029604dc2de83e902e63cea09bc14b06b603640788153000a004c22d80b5016e576c0c881a7026e05cc9e08c2e82970d6c06c80f10296054e7cb8c5882970d6c06c83eb000a004c22d80b515be05cc059805c81e30d6c00280c901e202d406c94cb17e103c605a835b000a004c06c80f12996052c3058ea717f628cc44591772476312a0a5c35b000a02dc2bf80b501b2532c1f480f10026116c317891d0ca603fc47e8895029628cc61a414b86b6001405b857f016a0364a6583e90026116c48e80ff17f1041651987ff063503c61ad8005016a0364a6595ff06b602dc009845b01e211841a6857f07d203641f5862f011f023c32940f18afe0fa4aff95db034e30ba05ac35b000a02dc2bf80c9002602d4afe897111fa22546378a33193e10dc0d6835b000a02dc2bf80c9020a02d605a861106b6001405b862f0afe004c06c81dd08b603c40a581530b7a16fc7048a9902ee56ec1f5821282a7052c1ad80050026116c05a8611016e036448e89712bb603fc47988fd0322207c44a96211466053409b8dce829703c41ad80050026116c3088227016e15fc173891d01fe052c22a8dce8297089c1ad8005016e15fc173839311e6207c009845b0c22576c0c8891d01fe03c405a80d9026e053492c8d0481e30d6c0028013016e15fc078814b0b7e054cadd89011be9054e1ad81f301b1052e1ad80d901e2184400280b712e223cc40f9621029a02d4009845b2bb6064409b88fd112a28cc24e413787d60be2078c35b000a004c3088227016e15fc06c82e703e6073467940b586b600140648af10c22089c1ad8005016e15fc00980b52b96111c59940b586b6001405b80f101b20f841a680b481e30d6c00280b70afe03240788105abfa1f144b840f186b6001400980b70c2215fc325936f08b62474aed80ff034e2c9205ac4610afe192c9b78971011f3ebc478405f800a0324637404b9cea371a002c00506b655cc06c403f88820fb402f806f26c500e647888f3129e45f401c9499191628346524039992a283465c4005800a0d6c06c803f009600e4578405f87da11041a6951b011649cc9bf802c80bb085c10685bd2be900e61ad80d9000a00e401fd4b501c205cc1f680ad042e284c299829f095e017cad440399c8200fc228835b01b200141f6803902e602d4aed81910166083201fd38700722d2431a95bb0ca623c48bb8e892b7623740a540399c820d6c06c83ed007218d407885bd007e2d3459d8a13016628dc02e84af108100fe1ad80d9000a03c42de808f007200fc212804b2a062ca454b80b310821dc2078c35b01b2023c01c803f084a18d43298a97165101761419542807f4e1c5994039807203c401f863500ba194c46e8d1308522a5c67340f1a70e33ca066c3e102a502d60258b4911ba041202ec5bd06b6036400281730cb100fe307860b1a1500e61ad80d929960016025803f18de00fc01c8c0106b603641738635000a509402e8cf319ce03344cd8cfa807300fc0028c010c6a184432988fd112a23cc40f88f122ee0d6c06c9425088600e4679915d22be55140668191029a0f441168ce6807318d4308865311e6207c478917706b60364a1281dd0afe33cca78915d22be584c0668067026e00e405a81ab1022281c3ea40cd884e2a5a01fc03f019a00fc0258ca91c4e18cc6b8405d86b6036422183e10f3203c41c88767069a4d6c9b1927308ce0704799805d1e1103360258bf0807f00fc06684250d62033431a8a970e8a311a066c00506b60364a128c3c807f00fc06688dd1b6903360ae803f04c216f406642618c2218d432988f3103e389c6f2403f82ba0c341ad80d903ba00fc2de80cd04c20d6c06c88730c6a09966d38e27103e23cc5c9426191ba2ca2066c4310c220c34081881d2c4205341ad865901b100fe22884310c2218d410e865329e248bcaed88f111e62a5c033881f1cda033419b803e845b0d34233839127221bc41e2415d800a0d6c06c94250c6a371caf3881f11e60cfa081c6350c222a5c32a8451020609841d440c38c6a3aec329408f88ce11b2002c0c304ca030c60080c31a120d6c06c81dd061a316406182df05da001422886350d26122c047824b11e61954a5c85111a05023e21a881f22fa471c116400588a210d431a821d0ca653c4aed88f3103e45f4736822d045e023c3d187a5007e057405a869d0aa60014b59891309ca138438242df9a26030e02582df17e20b7c0618c5900960e7420a8cb305d623cc432965c85d710c440f917d2c761e94175888e882b))) (q (ReplayFast.packedGroup 6 0x377c11cc7250e1908ce0e6804101720324049814f299247140a680cb1036052c6dc860b0b7e36b436b8da6839b010405c80c9012607346a885bf1a823514116caa71aad073602080b90192024c0a794c9238a0534065881b1aa2182c2df8d411a8a073469442139a5e195c69641f38c163f0c58289530a4e45f47258cfc83d3337c36b8cdc839b149c32788f310da22bc3408f16838f0cec1e9958f0bc228146fe41ab86760576211821282970b1419d842307a60bcc2f08f17111a1d644268fcf281502e674396ab022217ac2fb81b7036210743f1823b005902d60a58b108153001466b4041815201045a240a9808202a405c80b5292a207c4798c73169238c459940b5800a032423581c7035605740dc80b50ef618cc5a48b1b18e6476c2cb41c7800a38c458b415d800a05745a441ab800a2c5a05cc0a90436182c020842703560324a4a815f103a208440f894f10de22344798e9d18e62d240dd863308a63cdc76389f10caa26cc4d683d10ef61afc2de92b70a6e220c373850b164a11a41e48341102602e418887271236247c16588e305b61e1c3a18374835702a40208eb50c1604dc0af8f3707a62ca209bc005163d04ae2298427043623c447988fd129e207c44a8ec7045e4bd49bc839f05b902a609580a90082182c56d8ad715a21c9471883e91dd104ae0548041020f2b3c56d897515a102a60208ea11692182c750804107d203b40548c3d0c163a840a7846b07d2194c0dc853911e2234c4a780b50ef61ed4ada8c510a1a041a05ac3e5243502a6002804115a6108c0dc8ea1029e194c47e88952d02280c3bd83d129ad010605a80c90256184421680a9230e06e4316804107ca04dc2de865307fe23ca020c0a92a0e04ac05a80410356341c6f88d4912ea37420d5c611035608b46e141ab8c2235340dc81c719fe1c940d58ee8838f25d46fa40a98256086c05a80c9008202a471881c71b62341c6f882251a91071e020892f1b6902a610d80c9039a071c69880a91b95071e064817707a6071a0bbc63329fa112c20581bb29fe184479b8b91029a16f4a618177041d0736064821b039a34c46778dd11b2e1a446e541cd843607346d88d070fb635220e6c17b038f338469189751b5105ee50691671d3904ae05a804117f630340958c29125e314c7188309186d04ae02080b5181a54040798c4b1342310a05ac041000a3a8405681112756053c05a8611025604c40948525019619548ec8a54825735746bd8d831ae611643c2852711dd02d6614892f18a50106305823301920104a4a842d2a92207440f894f111a23cc639812b016a38c4a938e0c825731cc064860b02f604ac8c381b90c5a194c0d5c5bd0f7505eea7e844b037653fc23b83d10c6652144f8877b0b7a396c10a817781422882095ce9d1a4a28cc671404184660324305800502ee38c4020812b03e607a2020c14f181e31346228041245a33d20bbc2330c1618cc0bb95012a0e03cc11c85bf18e623f40bd88950356071c51981cd186905de119860b02ee08e4a7f80f31822098c61989a11869098e1198c0118a225d4608426187a630ba11ccc39181e2ff44ba8c4c846704447cc422d843600146b48cef01aa372c11685bd015e08cc69889a10d2203cca808d96846710b4b5593ab0322365c1a18a0d2512254c1e8881f093108b63178527160a193c69888f12756253cb00421387a6221207cc15f0a7216fc10d864f11e223cc441881f119650042af84f11a822c146ef40b5816a18cc10980f9034f5404a8380f31b8a34cc4d08dcc81f3001407c821b045a08cc6768cf1034e330a119ceef280620744a789ad1dea36540928d2e845b37046c98ceb1a5a08963f38fc28427001407c821b1d4237146788dcd01aa500c29384e1103a208c40f8883116223cc47285510c9d03e60648ea11ad502d61098005016a057c29c85bf0c5e086c112822d01f237046768239280508b63278b0511e63704676881f280508966968cc303f234ba109c005016a18bcb5593ab032217cc6c98d9503f2336a05ac62f01924eac6b380b51ab107a631981e883e706e41f285250dda02b4a718233041907a62df82b32a4e318a095c6331c6216fc18e89591166193c0e3952702550736162872513421c3419d8c32838f07a460441ab8b7e071a0d3c491134105ee5fc8bf70dae2fd20bbc00502ee16fc317831d12b2256c45988950c9e05ec5fc852717ed05ee21581a70a4e30d4605817b184d069e2158c09186630940bdc33b07a6250a0bbcc1901923a849d58c1f1836195c60a415d8c5e2c5405a8b1a82a7383472589410273253c526413783721eea095c76d12a645f478140f18b7e574a054c0a90b35034e162833b02561c3205ac139141902a667785211b2d017e0bd880080bb30bc025c1a70be50016054800506b60172002c0b500960d6c00280c900be32f41128bf0816b02a41ad80d912c202a4025835b000a0324009851d1eba327a02fc35b00be012e05a80d32bd6012a069c35b015201764b080d880970d6c002805d016a004c22d821d01b207740698137086603c40258c3c826f376c4808e0081e30cec519866d1116098c0bb8c5081a70d6c002801319f612cc681405d816a0d6c002801308b60364054817b10c60facaf580d3015a0172069c0b501520d6c06c886316022b7c066cb4d1cea) (q (ReplayFast.packedGroup 6 0x34a083cacd08a20014b258107107e2b6c56c8d5b0a4e2a5c40a868315a90b3e0208af085971844069429f8e020a0e4a08213116d09d66358c971c4e207c4798d5b1931094638089a525b1069e1288bf1034e584a138cc7f1ab63202069c65511e623f444a881f2c26457c10d80d284cb06444af42638f42389a128c6110c1a2fa211dc04118dd08e66b28d5b1acd08ce0208c9e845b2074109d177129e019e4dc93f0801b109c30884510c6a52540af881d103e12fc4d99177129e040c479915d04961ee432a8c73067a019c288800d10b907d62138e9d0206222a0e3ca33111645dc91d8c50801b200c407800c834f207c479814f84e232a20a5c14b19de5254668414b9c4e21246e1815f1ac904de318832281ef01045f840a18a363702020c0a101ee01047188b488083010407b80a11692198c09b95eb000a18ac32381bb25a21dec0a587f50ff6114c7638953129e45f43d288070a4e2bec58c8ad904360dac8cc82d08297010407b80a11692198c09b95eb000a18ac32381bb25a21dec2e685430b6612c431994ff01e653f4750844b02961edc4a9895722fa1fac3d288070a461c9428f8b08826f010407b80a11692191c0dd92d10b9a150c2d982210f3218942d3813725b605a403f80c5068d04de32381bb25a208842e685430b6618943cc85a70da21e3c34584e9018a53fa07bc041029e08f42018f85080205d4a6f8863292e028409b81a7038e06440dc80f7165207a61a183d32511071e27e8250834f1764020417984aa0d0c1e996c281ef2cb407b90db1645053e0a780a113b1053e0a780a11601053e317814f0c2202847e88b3a829f028456f412b8c222c6458b80d529ea1d8a069c42b08a61a3c4a88a0281771b4498f40a1808205dc1fd80bb038e034c050812b0192069c6d18ce31856354410d845d045904ae9d58db88143034c0e380bb008205dc1fd812b2a0213fc0dc814f0212114c0b48179005a02841fc820f07a216f4022412b9b46338c73a8c2a81a7071c05d804103d2034c09588c719ce526438080d5128225244a788b107e6140c690412b8082071c4638da681a702ec0f481c700820fec06981f507f630f4095831c83d3071c05d93ab03d2369c67394990e0203544a488b10a0636b20f4d3ab038e01041fd8c2e838f01040bb83fb03d2084c06481c71aa1084e0f480bb008205dc08880ad0252032c6878deb136237ea0f4c0bb0c1e1e7c02083fb0c5e084c0648343085e1164506895312ae45f43f581f304361ff41198c6d293207a468142339a820b1467d422d858a0b3a109c62f0176183c02083fb1d0e044405685f50bd628344a98959103e45f44598213086a462c3ac81290262032c29282310c9e05347d04213941a07d64a9917d03e7311ca4c8c00817701040bb80bb03e6084c0fa822d034f04ac0d3422d9b76549c6cc41f5a75636ec0fa8d98842701041fd817703e629a405d800514de36e4a8084ff0372053c084845302d205e401680a107f2083c1e885bd06cd07ce05d804103e6231c10942258bb2083a109cd9d2a4e36fa0f9c62f0176010406981f3042608942d88cca844b05dcb5888c70e29084e67d8d41058a0cec11d41f3a756099467340d380820fec0f98c011822034c61741f3a75630ba095d50109fe06e41f2810902d217941fc40bb808205dc1fd892f017604ac6eb81f51c1904ae0208177000a362c0958d0e817700140f98c1f18be02eca938c3882ef53fc086810902f205da05dc0bb181d07ce97d8c5c82ef06ec2e688c28257184410d84590c660f4c0bb87db2c5e388c09580cb1a7a195408880ad146107a639286d70a4e07363178580838f31746fd8d0f0436089205dcc5d04361f6c6874093a9323422020c04101262d12020c0930176032402081aa82972d0c58989a11679010602080930d7653fc5a480bb0b7e18cc3058b1116761b5c5a040bb81263a845a480bb0b7e052c5a68b3b154e2d020a5c00515ea2c6c58c87ef164102ee02080931d422d2429c85bf0c66182ca6495172a06052c05d88c91196064410081fd11a623cc2cc864f0962149426b41ab96822c445548b4c817711ac4d7825502ca02ec2fa8274829711aca6486292a2e4714224814d02ca3c342b082d30eb238d4452940a81270104049814f0172052c0d581c71a9a07346f28d091c12217c6fa41cd88ca10ec05d95170f62288420641c7ab76583c6988dc30dae372a0d5c0410172032404981ab038e054c020814b0356071c30580b90192024c0a785bf039a1b5c4168dce839b377c7e1895322fa392c6f741c78172024c6a880b90192071c6a285bf0459071e05c8d408357182c0a580410172024ca649517238a059406d8a2714420c2c97395bb03561c84b2341ab9a66084c68e414b808202e40648093029e071c6a6814b1bce06ac1738cff0dae33e20d5ce03058a0cec0d58df5047236d20a5c041012602e40e38d4d0192053ca6491c5029a032c40d814b05ce33fc38c8cf88297052c6da41c7808202e40648093029e07340e382e703d207cc68141e98082024c0e382e7039a182c0a7881b03d2343c3c28d030bfa33ea0e3c1cd008202e40648093029e001419d82c504661dd413181c71bf61c943868db884c711bc32587cf058a0cec227860b0b7e06ac11d86d71c021d7c36085ab07463fac170423b9b4e) (ReplayFast.packedGroup 6 0x83c3ec84bd09b90176004805518b20fbc050805d08c206b4201808e812318d416a865280bb028431a80ad00120fbc02a8c5900ba02a40488653018623cc0c8881f1cbe0832048c05501420174054842b0c6a316495887a3129622cc32785252b5203cc21592b10f46251c437894122ee08746178091136e115c1a187830efe2c3c40981a3033a0e9416382c914da0dc202ec05d014301540208005190a01045f88cbd196618cc72582b3129614943f6956f29c5023e31a808e81234ac48dc87a280bb001461180b51aed0156a50800880730024048860d00aa00e431a805d297e028470681259c12012c6df40a18fca526202ec00500aa024401c80b5184618d410e860d18c648dc62b8c5d0a72017201cc00900aa02443068041000a0284a5f8039026e32ba078c495196d0176a4c894126ae08e202ac0910012010421e942b0f922414376848908960154a64820b224d0156002805501e202d402e40f197e232cc63c8125192501566428055016b18d430680d52d8d02460488041001232a4a5f8deb1bca012c6d3409180120104002809118b2028431a80b5085602a462386532a9223c44798e0322ee207c8be836b1d121e946da8fcb07ca433a05ac0051aed02a631a8c5918c63824a7b9494814332146598cb717e232f4049c15f01e102460048041000a10f46238d771bca32a46f586ed2b5e369a02ecc5700ba317202acc1d183e012c60a4009801233cc02a800916650156050800500aa0894049405580aa028400480412b76327c04882330c6a376c49c8dce80ab028405482250082002405080a9292e371c6e480548153002400280a90eea027489185d301520024048960f0082015602a865311e645f4a4c8dda8153028411980a101220024b07804100aa194c47988af1196471406594c9029a375c6e985390ac21d6436c940a812b1aa43b940938a6602bc2ec961909be38cc995953c812300246e340558c5e18d464d400980aa0024580405581220024050805519f602a40498225000a1dd46898d090ebe14cc33f9116812718340028cd90c6a025444988b30ca616f404982e6812b02a40028cd91d3a27d46738d0f1a260f4407b8d09015a0bd202ac0a1012200240028055292e53248e287d919f6183404a82330846114431a82e706ce0f44a1f4095801202a2049c0af02ea200410783d104c9024611d800982d200240028b1f0122224c459813e81233a7405a8eb5165100260b48093014200140a880090c6a114404881712932052c51b89410a4a45dc12580f3012a04c20b8c60d084a114431a8171042227d4445889322ee22cc125865501e61494ad44211815a10941e883d3042a36fc2de94f1256a03cc19d88091aad05c60c881c112be0f4c6df40918c6a02446c84095825e02543ec409182960a6451b816502e20e5c29281952b5100260a880a102d2024c2bf804103ba00141388cbd2932252c4a688b3112a356c74e827504221dd40568cab165e423480780910fee002213ac1c1191908460ba85cd0a8608f49878211041e100c06d8095058509c66439499129622cc1384239934e5262069c63301a508cea6491c50fb20254a4b95030ba612f426d41699676024c0508225000a05a432587751aee379474c875f1bdd08960ba85cd1cce4c3c02980db1562230a0b4cb3b02a30284a6491c50fb2525ca8183890125052e22894990296252c2de88b31435024e0498b49059e484459d860d02d22ca475a8b108127010421280a1012605d4a4b930f02a2114411282331bd61c040a585bd116d08cea4b8e0c844b0104050949702ea4c3c0a886332b9e11440ba8225046652640a5894b0b7a16e2119c175261e038411e84050802525c49781691b7e355c095841d032a5352112c175261e24bc6d38671015e08920a5d4990e022504738917707a21d6a049c0a100820014325814b012608cc3e78775226e28fc706423394ea0284a8182330b7a4714a6487d9012a14cc26b807f1f31024e00280410142052c7208239046616fc1098de51c1225040494239800a390402080a102965324a8b8165046616fc0b48d4d032a3e62119d4f101e63e620a5c633084a328cafe865311fa052c44a94c9238a28cc3ec8cb7125e5a045018c9318f21dec1e895a083670a7ca4c416988a2109451993010426222a0a8c0cb197a32a4a4c8701129222c42818cae829723cc8be8cbd29323d3c70a8c7e81ef3b4c63940d388a60d9a050c04101ee05a413a814b0a9e18cc308821b01a603cc0ee800508be3b4472e870f123a20ac8bb88311066207c4788959014208e4a5c96490a1605442f485830e8e219c2be414b81ee05a406980f3000a08cca62814a82d330f407bc0d301e603dc0d981690c6a1144125882b103e0b4c7138b3a85a72c040d9c0f701a605a431a80f308a2092c8bb888b0c2253c42de95c12a8a0f440028525015a21aa0b4c0f7047601040d380d5195104ae0d9816881ef034c07b863501e611441259177111604ac1698bf522ea2fe2169ca33182104ae0798c010c6a1144125883112b245dc4458005084a308c74e8c2f020f52e438d885681a73e6406987fb0c662b5c308865511e6207c29e40d39f322d040208f99020e04ac06942d195de356a095c635025624b41658b008257001457a8b190a4e04aa069c8650c2200145738ae315d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2490880b50c1a001c061870f01e6021a05ac37d1761024e0068009000e14ec0e0401b845a02d2006c009000e2dcc00d8103003600240058007001a05a412b8708803700240a3801b01260024005800702e21c22049c009000e2eec0648009000e024c00d800b01a22e3c5e18b7d14660cec44988b318e62f0412b81cc81a30024003800b01a21ce45ca40d18c1a03240048007173203e431780090caa23f444a81da8193006cad880c88037069c00480cd000e00345d2801b0012001c10181110012001c0618087810e002c003828905962e12043c00b000e2d7c043817b0e3653b45ab401b8012002c003936705121c6c00d814b176a264425a8b59176e2ef42938d5b09c212344799513116a207c8be853f01a1052e0a88007010e3adc0a5852702e62f1a0a5c17317a1021e0a8809b1d6d006e2358111059a0cbc99582210296006c38b808712da0d5c36e4203976a2dec5ac8263176d076e0038a330e0500360048007178a001c5c4800c839b2ed40ae8ba882d3002408186f5001657640038169178a002c00382890dae2f3a064c00901b2001c04980c90016001c32595d90bba1f3c3ba8f1f22b5032600480d90016001c32595d90bba076c1f882ad0f2214cc8a291470fc203220e0c0090de9069e0048147800e2dca081c00928560d3c00583dd000e00240a38bc50012001c0d38b6302062f3a0d3c00717c1051e0038b8480370b3400d8146829f002438e4139821a4b9c03a8130801b0544003800d16c5040e06a825081f3001c00480c28193002c0038bcb0a4e068a061cb891789026e5ad852716b9003600580070dea2f6c005800705122f145e78725160a00347e1409381b203245b5400f8aa22392006c95312ae1fac0e64009801200e4a11800f001a085401c80af0136099407c80c315da024c6bf8d5b1aed03e6007800d0c6a08540048dc71bb6373c2468d5b020623ca061c0c307a636b46d382d11b7d026e01c80a70011003e01c80092846003a049cd6f1ac2109c02a400f807200240068215015e192c2998a9b06fa003c9e182650c22192c18a84df0e3616f4917405f893615da006c0390012508c10a8039001220ec325800d0f9e024c11d823900be254c04d80f0812700e4004883b001a32f464f8453042a09d40a7400d8072002441d800d193d017e1f08f0b08f5003e2998a9b06e60a041578314801b00e400482151076089c62480cb034d0026007800d08b600e40048215015e0a947cc80f322ea0acc700400d80720024b26800f0c6a085430883971a52115c14f400980122bb401c4009801e00241cb91751afd0026161800f22ea373c10a80af001e00e422f80c307a60f4429982c3085a184400481dd0c9621d425f9175001a16f4b09915f1b5a37d4065814d296e11c4ae3831509ba07049a6400f842a184401c8139012601041cb823b22c632bc65483eb001e149c02f95fd1609024e07c8039027202bc29982a51f3204cc07980e301ba09c40498caf134232a2049c0f3015e0854718810d0422080c7008df5012637ea101cfc31342254c6f78ecf1bc903e631980390272593421c80af042a184463c8d451a523504718846504060d0c2938d510902042408680f907a2353414c9288827300e45768039027208ea13ac42d11e63aa447e4139858604e46e78f9901e626846e3413984ea08541618611007220a4299844f015e3e6409981090196038cb09962f061620741e8836f027109d631782c3015e00e429982c70b7a20a47cc813304ea042407183d110890b1e10a80af0c22194c479881f25e22952161c0af042a18446a28d370a6604cc6a080cb0d86356a159c6350c22092c387882b0a4a207c7948132853f14cc0578f99026603cc065824b25de295214cc191042109d629980af042a184409980cb08a658ba138c30b0431099622b84511b3908ee0208c84820700e4166830d042a4fbc7d184012376376c6df8427020508e665e8f9b1909080e21c846509024b9c0db81b104060e3210ac039042a02b407282258a6604ca096caa1025908566238f9901e631444d08c11044a085401c85331f3203cc3259423186a13842938be708be22e438d8314844b08543068f9901e6314439b8bf0842b00e47cc80f3107631444d08c108423176427541ff88ba57b20f8c42914b5076ea27881a835b15fc39041738f8244ea01fc173007d021e08780868347002c1ed419dab6e3d420b8c0b911e905a60ff818e82a3001c171400f8afe003a0a5c22103e104de787818e80130b6400440d986b60d2a066c35b01b102de1ad80b680270d6c009400783ba001a061c427146902a62f58ec880bb1b4457440558f862a5a025c79b03b5010641d80c8807300240258b008013010402580cd00721894004804b00821f24a5e86f3167639bc5a04041801200e4020804b8072176402e80088083218c56f40398072342401c8b01001200e40208055015252fc673804b011e343a054c00519ae344caa48c0080ab010401c8009285633ec66588a31a0501060208c6f007300e45a28009015201540028039163e47240d540a980aa001401c80a9163e392c4a587ed1c7102a65908add15c100e600480390b7a0172050c0ad29c656a424f821680bb02bc2998f9902660fbc057849f1e7500e601c805d011f02bc2e985331f3204cc05e80e11562) (q (ReplayFast.packedGroup 6 0x18cc05b80cd01a20324066c00d001203344b888f1129e1b12066c00d0072005c3c88009001e203400040b78c66003405b80cd01a31844067c65311e6207c7228ac8819b02dc064c00f02cd02de0068039016e114c0078093001a39f4aba922e8187003c56f40c18e2e55641b982ae8173003c61e40b7812650ac5994007800e003c0048c050b85026e0068093235600e2007c007001d02461668467143a0abc03ac2cd08ce28748e082a902de0ae4182400f80ee2b2400780090126003401c8a57043e2bc458f921106ca2ca2007c00f0126003401c8a5700122bc422292111652119c048862700ea04ac06f8ab3054e47b2048c00d168a03dc5a6400f801a002c0488093001e50ac3cc821f001a00e4004809b11e202dcb0b8b1e816f0034639936d167227c4598409b8126253c04d919d163d024603b8090816b50ac0494091816a024456440b5816a002456440b586b62b240068b4518e623c44a784490c52087c049803909421bbc1668a9b2a0a026c140874f03d5026e00686c48013003401c80091809024e006800b1622001c04d8093001a00e421c8009180a1bb407640938126026c0068009167624fc5a04093801a024c0058ac081370034005867a812700340048b32812300340484005801a001457680cc812347e401c4077801a002a007c07715790036007800d12ed003e007942b0121021e4068c5c801f00343258091010e2864003843d001a1ef40078e31090a3fdc5a493f90e920002043c00d16222bc413d8b3a80eb189cacf404180ea074a007cac9001b1ef400793fd001a13ea00dc46527c1003e3e1800d096a192c45e801b1ade532c61e80b70f7a099c35c93eb0c66239c6e98dcf0862183406a822f104622c4413821b001d006e9f5864b117a1ef400d8c3d0082327c04386251ef21ae4af3881d22ee3b440798dcf131e39bc69b86f323c21eac20084050ed61d944b640878082327c319801b187a086c9f5860d001a12d46e99495103a208c40f882722ee22c44798ed101e614cc0578dcf0a4e236432885510259010600d8c3d001a12d49f58dd70376191c0bb8ea11b9e094c6e98d3701e6525439285cb1039006e00684b51bae192c11988bc801f006c00788d8803718442d24013880658d2006c00d002650ac00d4013801a004c152801b800e0102009c007001a1ef4020843d2a52003402095270036004c5d88b732b5a0e82020cf7f00271ef49fe800d801a1f0c3de8c3f01264fac473801b2bfe0d6c317857f2b7630f404d86b904ce01040098dcf010e327a04dd3eb1c4e207c47986ac81271f0c38e8c3f00361ef404986251ef230f435c8533015e17649f580d51c4e208c458809b0c9a1d0428084de8137006c61e8c3f01264fac3de86251ef21ae4713881f11e6184431786ac812730fc3de85330126360435c4093803630f46e993eb0c5e35bc0fc8dce80ab0c2c129402b8cf24c7a00dc7bd0122526c71a86290f32087c2bf864b0036549c4ca891725fa00ac1e6952b028a2a3a015c70b0055006e3e1801b0136024c0038b8d176a2edc3068055108d026e049824301221ef4a4d870b1c6a15fc325802b8c9200aa049c7c30e3a1f0c64f809129920594a8b8a211f3102463de864b117a001c24483ef1efd021e30684ba80ab149c0038bb480371f0c02a87bd29361c2c71a800700361fe42bf864b0c922eec015d497299600aa02ac7bd0ff230fa015c6a90c52087c3bb874d09d2007c01387b080371ef43fc80b9001b1f0c38e400b8126015400680090016001c00d802b172a021c5398324810f2f742ef94a716bd00ae004800d0036002c0038086803700240668007174a00ac004800701260154006801b14e62f145f08b85085e06ca00dc0550056024c006800908c6001c31a801b178a0b349f78be1091a2d8a015c009019a001c5d2809100aa266401540918126003400480cd000e04dc31a8b99178a2f844ce8b630dfe12348bb894f04263b44a5c8ae5116e024407d80f50e461c7c3be86fb02b500ae00480070fc2003422f809301b20874005809b2b622f845cc8b8500562b94217928a81371f843c8864b0eea57642ee812515464562049c0552856024a00dc007178a2d8c5c2801b06bd024e004800d0016001c049809b00aa1f2400680090016001c12181d50fc21e4418f90aa813725a402a4093972a021e0d188a3179501560a78009000e2f14004800700aa04dc04980cd001a002c0438ba1174e48442148b9d013603040678b78810f00240038055026e024c00580b517ba0c9400680090016001c0438b5f0a9220f45d686f303e1021e186800d0c6a0024005800703ea021c24640b5816a024a060c21306ba0f4406940b58846030a04dc009000e015409b8093001a026c2a4883d022a1bcc14195848137024c02a800d242218d40038009016a026c2938bd101822eaa02ac007001201545e240879f462eb202ac093001203340058007010e090402a8ba116f210940614055801a002400580070846030c5e58d5b11e201544a781071759030e0068009000e030c05ad2110c1a117c31a821d0caa23bc478917704264574069859107a2496c1ae84e11755021e049800d001203340058007010e2d545d09211173a02d41a48b78810f003418680090016001c0438b5f03ea2eb405a83491701021e006845f000e) (ReplayFast.packedGroup 6 0x3214a19864527fe35845248d191afe213c6c340678a6a187410d8d8b08a6019c6c385391b1618e46bf84e122ea50a44348d191066254c12594b913ca2914079871b265640f2033c61d0bae187c52485f51afe13444a98066800f114c04d80071a1e300468985350c3a1f040498c6f2a92550468485d70c3e29242fa8d0309a2019e41589e500ce443a049c7c1286619149ff8ce71492033a003c4530172001c65b8c5d1bd6190430d829e800f02e429a80070bae187c52486690bea1ef40498bf10192030a049c63908a6024c30e829f012632bc65484e10192187410d863908461e440788c9312a60f4c1a18785013a207c8be886925121d642c2857922a60534873823081a718742118caf18f23f0c4a9881f22fa462c3ac85790fba538a049c0c901a1001e05c85350eea033431c80070126315c5f88c4718c6314430a85391c96087444040938c72114c049861d053e0112049c0a701a1001e31c842301a603b44db8c5717e2311c6088c630c2a1d7c29c8e4b043a25044a38883119a138c049913d019216f400340ed81da0362022c61d043632cc654815f0a72392c4a0894b11061fb4022940081db187410d863901be32cc6578ca90a72220472540dfaa9220bc6a640d9884632f46ab83131c11034e06980c317e1034e06880cf2a9236d2068ccbd091e36fa05cc5351076191452480391c0638346a887c102a500e629a864514920334a1984230072315c61780b918c503363de80228073086c31c94330bb64a0c30480cd019e34a46d38db51b5a3f0c0af85390072254a067c21b0846114c1e983430f0a0574506949312a625546a687fd10f60eca066c6391bde36fc6ab8e01109e3822064d4e3037a1eea061cc2f04c240da060c2070265026e002801d28c61adca3085d719ae31bc10e8d0919f630043099495103a343c4258d0280eb190474d4073800a1dd4060405d888a005c5a4821f001a17443218205047a29040df809b059a01d403f80731e6216dc2d985ff253e017433740758136003400b8b490c86188c2e88665040a06fca638733055601d419980850cdd026e00b8b49001a111411e86230c86174433287bd0186026c58f40c3a8c60032060c7d1226d017e31e8978809700146de4017802e533c0064017963e005c3de800d0047176c0114017802e4724006801700962ccc0608b2915e21914235817880970034a198af10c760874006801708ce012c5a68623018605d42eb91f929be2c040658b3b1682526430c870109c225044a48883116214dc02f85048187005c006846700962d3431d821d168a22ac29c86151282220c59d84e1168101d610f844522ca037c03a404b8c46087c224949728c61f1c239804b1c6a1c44a4d40c190aa2ca205cc75f0c2a027205bc0051a2102d60028cba802f0034a678017163d027686d87a280ab00146c7401780aa003400b94330ced015605c809d00aa005c05b800d28661f0405a81750d9a030a05cc09d018202da04ec57f002e02dc006943308fe01543cf835b0f2206b405c80b502ea1dd404e8d9719de372c7f486908173005c006847f016e01543118645016a02e43de8eab04024b2412a84011ded02e67258483128102d63118645124a291c23e4055802e02dc006847f286619143cf835b040a47e4520801f036e015403f80b50171030e0ae8db481831e7c3e081aa817315fc3c88775013a06b485491510b12176c8ac40b7802e00343228623169a1124a649463133e3bdc53d4093929e2b943be94b90e461c7c8bb85390c7608740ff8317068a2c3c0d2858b033d005e5788093002e2c443e080b723f22c044808b40816f005c04980b58f821e7c04dc1ab1689024e57880171666218c049843b0f9a3fdc2bf879106b61e7c3ba874901362c3459f94a9164d026e08e875f049e414a049c00b000a15fca5f885a80ef00146aa40458c2a1d7c27884f307ea1e9a01cc6150ebe232c8be96b30ac613bc3d3401796222d340068623002e0d6c10f87c728c6525c8e28e352936032c8c186a90de61ddc3a6862d16762d045a28b010a7253744298af1043a236200bcb332942297c004400f800a381a006c0051695002e0028dd88013001470740079c961d7c1434005800a00340058b1f001a002c007809b002e001c049800d007210e40618009169a46ec4a98a0d001a00e421c86ed1651005e0618007001a2cec05c813e800f02d4006800b001e011400b807708460ab4501888d103e0a740034077801200340bd8b28802f011438e800d0072002400b81ad11f1011603b8045001e026e4e8857f26c101160078009001a00e404980c126d9003e03b800d016e011404d863301a202dc0078633001a0324307865311e6207c003400f816e0114064860f001a18cc32988f1129e003c12d8c2e8193003c631409b801a00e4004809b12e223c44a78a0d0192033459540c9801a002404d897111e2253c50688f301920dac2838d9c81930034004809b12e223c44a78a0d1b7d026e004862f001a003c04d8009001e21c204dc60f0ca623c44a78a0d185d011602280c901350336049800d180a10e44e58970819318440068633019d026e064804581360114006861101262ccc22980cd0a0d02e60068b3308a609d45a64045816e0034319800f012602e42298c632bd60114066d681245e0f446a340b7801a))) (q (ReplayFast.packedGroup 6 0x8ce231945323ce02c429881310266042c18c422f8cfa59fa116c95322fa068ca4c80b6842b10bc0e7c7a50c32068a021c3e3053608549f6846309024ce4983840511be528c08586cb0576010c14781cf261108a6310801c842b0f8c10a4169a93218540b44225a932068a10ac46724ea100c14d83c6842713dc4a286e3034108464678b32840f0f5c1ec817881a3114c22e80d0824b055c0924205803a00320acc4250f823ef423b4073917a01ca053c159014d080e890900d03ce422a100c5ed270107fe346914283f7161c2c490a683f315acb1640578d56015a0f1c26f03c6077c0f6908483c7401c0f18ff281ff116c31f80ff049a1c948e941f594424b220f9c5ef118107c61d594c683c3109c11441db88a61f4a0e6c5430a96062a0d3c6212d09054e30e8a2a825b007400440f7825a069c0a98edb01ed072e74385eb1c7906fe322887e833f055c0c7419d8c72072ca42404788fe011c00640a787aa0d0c3af91c2808f029c232864704aa07149188eaf144210741128049008e59c20a3c19d01f1029e4cc847f018501160a380ff033d00fe08d800d003a029c05b88bd008a02e408d800d003a0f4401f80ad05ea01ce3e780728237046c07c41719f8600c208dc1dd037e0f4400583d900aa003400e8171117a046a0b8c00b07b20154006801d001207740df80b702e202e445e87cf08a6016c4a781cd00ee0cec87041cd971600c43bd968c82e305c405a801d0012002c45e88dd00ee0ed40d14171803a00240058171034601dc45e83b482370074004834d1ca210fc13e811b0eb24d8c70d80b880af015c25741bd837a070423b4005800a52b200ec0050039063e002818e839300143e841c7800a3a8a0e0c0052a6106fe0028f44837b001477e41bb800a3b9a0d9c0050a5506ae0028db6834f00145c141a5800a2e5a0d1c0051bd90686002852c833f0014693417b800a30b20bcc0051abd05ce0028da482df00146cd4169800a378a0b3c00517a505760028db282b700146a54153800a34320a8c00518b5053e0028de8829700146ea4147800a32420a2c005193904fe0028bb8826f001451d412d800a3352095c0051ae9049e0028ba2824b00146c24119800a362208ac0051ad9044e0028bd8820700145d740fb800a2d8207cc00517bd03de0028ce481eb001461d40f1800a3082076c00518a903a60028df281b300146d540d3800a353a068c0051a6902460028bcc80a300146be4031800a37fa012c45f0c8227544a9882b15ca09243bd81e0803f137428984d88007119c0018407059a556402882af143a007c17e87310e5e10e44de80cd06aa1da414d800505760f9c0c783d1057a022421080b1004a19a42de85d515be07ec5a24025917a42f4896902b21c23d5c866401f800a119c0018407059a556402882af143a10e44de80cd06aa1da48d3919105360c1c13f8025003e009c089803107ce0adc0c781850122034c14681d301a21d5c29792bb0ee903463e788bd01a1034e1df878901a64c7c26e4091800a063c33a8091077e1e2498f80d30e82136428987ce81a71ccc29788bd01bd02461aa828d0122074c3ba875681230d5414685450ad2074a018d1912ab2000c02882af08ce0d54012801f004e044c14d8f91253a3ad40e9402580060c1c13f955900a20abc1aa91910536009494e82bf01620242012c00500060c1c13f8467080e0b34aac8051055e287421c89bd019a0d543b48729234e464414d83e7056e063c06c80310e821f3c3cb813301220464146802501a62d22018c30d0e6603a40e4828d0f124c7c815910d219a404c364803081d31ccc2998005031e024492a818501bf41b484881df202503663de8351117902460e491ac80a31c4cab64003a32202f4028821f088a000c0d0809081a72ccc069955b15cd034e7808af081a3404c83681ed224d014602882fb0536464415e80bd024654fa028d191017a5564166846700060c140d08051055e03a4aa9819480071bcc38980030121033e05e80ee819b1e6c3ce81ea8193109c996927e8187001442d40b9800a3182033c6231cfd001e003800a807303cc03a4007800a001c01c8c61000a007445e8045800a00747078e751bd900e6003803918ba01140338e0c808b1f044e74039808a1adc003804501724ffc01c40b9a866049c6c88d610c6e35da022c0670089027607995a880cf176ca304045800e027406180b9084a14d40338cbd195e18e43e080450bae187c52485f51952187406a94990e0213844a4894b11621fb428294150461019e066853500ce03441a48dee80cf114403340c3817203240618cbd19661f04aa440c3819e1f0406140cf81be0362064c53508a6175c30f8a490cd217d43de80c901a632f2064c0670187355c0148e008173086c64281271b22114431d861d00b645dc4a78e9f27e22b94a5c85911afe145c441409d800e2fc46118c630f82030c04e8c1108ce109429a8c51043a18e416c8c4703e61c04270861912823f748bb894f11061c6c57283af0b220e142a0409d8f82071a04dc07f2699024e2ab93b70001019ea7195a9019603cc44d92ef1d3d001e002809b000e1f3c45e805518c2383c6888067197620ec6aa8dff1f86254c8be89e712cd019e22980050c3a382c31c829e800f026c00381271846362c6c8821b0c72187429a8d7700ce) (q (ReplayFast.packedGroup 6 0x91a0fdc401261507c644d80b883d714cc297800c83d30fc40eb41d983b207a42c58595209907a6448903083b3413c82885892069075e3e788bd21dd005e00b8b4882f30bbc0bc41cb80a613620e3c293038e45042ca9146838f16240ff41b7905645dc470888b092d06c616280b681b32d3459d8adf168a52c45804045808a03620d7c7010345056e21a87ac81d3056c7e180e88357132c263938282a315542ad40ff82a203fa0d3c5d103e100de01b81c6832b02c415f40e381c61d720a0d50102810606102960682f7575400e4179834e08120b9c6b7003905be233832881db185430e80ec82bb02e405a86410096171402a415183f6428c2ca91568127024c75840ffa13a45342c5914e810b02144978b48810b188ca038e3d010a1ef411983990f22190402381dd03aa115c0cb821d029a03fc0a8815d1a82332c6a284e102de06046a681af0a720a5a0b7c457032e087468c834313460f5443c889f212905760cb821d2952340ca0f8d7f07aa0e9a0a8c6411aa237ec99e837e81ff08743c28d0f1aa237ec1bf882b0a42507c6c5408587321e4402381dd03aa065c3e6823321561e146a880ff1bf501be3c887492069016603784c3098e099c3598059010a130c36a91ef018b19ac035406fa78601bc02c8e370986131c0a8815d0ace03140b783fc818b05742b3815100de016471b84c30d6605cc196832b064e0dec14781791c6e02140168195018a00340a7860682f3050c17b873a82e71b54042806f00b238dc0a8815d0ace47bc2b984c3098a1acc26391e908ea07ac0b78121075a006c9418647051e547c18a416f817a0314303814f026600320aec2b1098e13140944151898a0ac426385710251053e36a80850c8647ba09fc5a303b104de59983d9163d04ae4e687148253085c0ec818e824f083c06b4119a30613a40628128822b08a4310800c821f055422b81970c825942057c535015e3e642ed86e9021e044c26f95df0e75044e9a684dc82231d245a44103a69a1cea07bcb4d0f822cca07ad395049103c61088ac8818f031c088830e818f03c402192fb02220d3c02396ab015a3b3406340f1a5f64ffc08880f12a02030a078c0f105164bec08896ab06c23b349c5822106c211ac08896ab25f603c48c085eb1cfe103c18740f186c203d4b55819125f64ffc12480f1024e04fc08181130f8207a207ad2fb2d564ffc08880ad036206dc121800681e34ffc12492fb01e24e5407a40f1a7fe007445e93ff049207742358111230218b4b55819125f603c408893ff25f607740e580f7040e0924229846b230218b4b558191022a05e40b981ab18ca52640ae8941129e1ee438d8f15066a075c2029284822b04540a7811929320d0c4a0894f10ee1ee41d8871b0521045676d8637025503c60788115024e04fc08181e90225045630e80f508a628ac09b816702f103d608a816f029503c607880f502f607a40a8422181620d8a0e8c50f221106d6aa887548117022cabd419387be2612092c45326ca222c4a783d90c823c04572812512bd059e1eb87c108a610a40a988170b3a264c0ed8253277104960c8877b04be2d2207dc6410325035e0f1818e800b001407d812702be059a002c005024a03c2066c08104ca0ad406681b501ae04cc09880bd13fa00b206bc265019a0eec1e880d70de6074400694c70cd218843de83ef04f5074606681d104c9035e066826501ae07461b6800c81af099406682b5077602041e8800d298e190c52482010cd2188428c87bd05620fbc1f6873b0e364f9406b8e7b0c56074206bc405084210041e880d7066a0fbc1f6871b04ce531c33486210f7a07465a08a2504dd035e8ff86cf0e75033615a82650776020413891ff0562137426f85ad0b52088420b87990be2102430180cd0d5612a425686af083608dc70f91fb03a20e54b0e92031c76035c57f8b0315ea1d7c7564237856a137c1388221019a12b413283bb010247fc70f82b509be09c411080cd095a1aac20485f1077602048fd81d1004e3a02110c23704ca0ad426e85ad04fe15641dd808104ea074401392c30442137c13891ff02664aec098921501de0cac193837704720fc213fc2370cd21f3413882b504ca09d41dd808103a2495411b84df25860ac495d962d0cd21ef48fd91fd23fe0f441f883952bae1004210833516822ccc38d8a2484eb09941dd8237010209c48ff82750de64ffc99d83d100d619a431087bd0f9a09ee5948b3315be2d3422c859c84eb0eec11b808104e247fcb5793e50e7505662298158846f0eec15a84dd046e088611092c31c6d08de0068265056a13742d68271077602048ff82751d0e47f40e8813302624f941958327083e08dc56391830e7509d615a813304ca0ad426e85ad04e20eec04091ff13fa3a1c1dd808123fa074401380ef059a04c49f2832b083e0c0439d4271856a4f3c132426f96462cc459a8ad714a62c5a133c1310019099699582b509b9037606e800c84c701dc8ba803084c31c9401840dd88720fbc93a91b708ca02b47af8533026604c406e8e2c84b738c406142538e861b943c18a2284a3186c46581570b8214e44eb8868849f1f1c752424d8ba2083a125c64112bd0926102800884871074094424188264e7a0b7cedb02dd08ee7e1807684731f34119c23308c6121c20280b10a62407c09881f709b1) (ReplayFast.packedGroup 6 0x1405a804b000e1ef41248055001a02e408793fd01f100360058009000e1ef49fe8009000e002c3de800d0492068c30c8055085e012c00d81eb01f21d0437980390262025c69c80a7001d00e600693e5016200c626082bc8037002c3de81eb0e7d002e00280b50012001c124801b001602e401c80dd009600c48ba807708c610d49cd80b71282089201cc00502ba03e2005c01b0012001c124800d03d600e40058055042a25048be9177129e00fc7688a45257e03cc11540398de600340f5873b1fbe579200dc009000e092400681eb003600e405c88eb0186010c07280b7035e10cc003804502d21e92022d17d270e00fa021c00d000a245cb38812f026617b42f5816b01e64c6c72e877b015213342dd4039801200e4124403f90563b4401f916101f100fe00280448073001c02f821f0345006e0048007086e092400681eb07d6030c8d987e9081602e455d882b013a3b42005c009001a023c061400980124fb40048461001a010c03b800b0f7a01548f3958b0172092407c89f9103a00c48bb800500b9002e0028009016a003402182628013002c00280b508de081445e8007001200fc13140098c8211bc1248429040a22f43e7845303d611dc9dc888d0e3645f439e86f3039d001e07a801b001a07ac00580070012027403a4009801200340f58249001610a40038005105645dc40f888b29c6032c0de80c302de07c2004c01b001a07ac124800b0852001c00480ad08ee222c0989177007100b647b82bc8037001405a4009800a0142003c205117a001407c800b016a002408b804a800b001c8f28005040a046c07181d6800b006c002800d02ee030a00dc02d0b7a001c00282490142030c05c84350ba6011c8b7801b07a206440079369031d011e0068249014202e421a80c7040a034445e811b0122002a016c047028a00340f58073000a030c75781090272006c0e2802d007604ec099825902a2003a023c14501da01cc003846529561ef402380b904921d647b1819f001d051600681eb00e6001400380c31d5e042409c801b038a00b401d846529561ef402380b90492031c0c1857b0eb2462c4a0894f047600c2076c007000a00340b080c280e701cc071c3d1000e060405080b9040a22f400680c701a207ac12487410de6167400540a1800e0014006817d018501ce003916f001a07ac10280a103ad00ee05180ec800f00340028249000e011c05c861d086a086c0f580c700ee096c061804b00363abc0e28a2101c6063c02a81b12ac5001e0028205001a070400380b900e60fec0f4400780160814002800d018e06ec113800701f2092421a81c100ee22f40a9847722ce00ea003c00d040a001c0bb80728283189c0fd88df150e11f2096c5d30991036600687cd025a036449d83eb03d619a42e885d7041604443c887d70eea41d458f815f168903660968435031e050400687cd1676186c1138af11652119418194ab0a522c7c0aa80d904624fec40e81ef1691050600687cd03d6190459489fb22c22d14418866112b22d246d781a8825b09a400640ed80a604ca069c187208d017e0189175294e01da02ed23b0169014622f8453028900ee7e18050803b533c02e4005801a541c01d801d117a001412b8223023602e4063805f00ee002c213826102fd017e05c814b01a600c4213805e80770f8c063807708d246dc24487bd025a08b40b84005828200ec07682290f3e541c0024141845203b49f695070f3e22f43e7814712fd00ee234800d028213fc08481b9064222a40e1803a8373011ca8380ed04521e7c3ba88bd0f9e07240a385dd22b503b623481b929fa08340768017015a0f9c1cd420d85ae0032076c0b904521e7c11983e5091207243de918b12961fb4006822901da02e40dc80ad041a053434b92e88467001c0064229801a05cc004422385ae001a0d2c5c10c2e055c29c86390436117c929964f24ae59f4415877d103e232c77f855f04a21a8c01e84a50fbe1d82074c5db031d024623b888b129e03a440b80911f86069210fce75016d0286050811a800b07242ee81470009072e04d94eb263d05be1e887e90235050e7728132827b072c09940af8c46104420484cf08f90216b5a955103a501c629a80af0c4601c46eb87cd120610ec2438cb708c202146dc40999936065c6cc407181321ef40388535015e188c71e8d0f1c1a04f45148933043a37ac0658e610b56354209ec0710c4638f409e409980e202bc0ee86231c7a02644758a79027b343c70681591bd5026604c8071015e188c71e813d1a1e380c6fd8e0d2d8200a43e08d8b11ba354209ec53512de32da04cc53512de32dc31185350cce18b403880af1c7a383468784330f8204f46dc407188de02bc0ee86231c7a1f1ca648e351c4201c44b1816480e353243e38e35238a036c0bd95030a6a545c22481730f32087c11180990276139c10e868702861cfc98b816f00e1088e09881758e7e026c26c416581620b02057cbdb0a6a02bc0b286e901b61f643df813100fe176c26e40af815e0fec0ba8f98815f02b449280db0a6a188c09890390bb63f04057812082eb14d42eb94df02ea08f47e08123017a1004202812103ee5862110c5110a1a40ea10ec62306410846a4783ed2902178a103cecd271603ba09fc123027d00163ba8005031241ca0a4c223029107fe1668467233a)))) (q (q (ReplayFast.packedGroup 6 0x36b206ac0c91b9e00940f584652a4e046c0ae94ab1c0202446fa8ddf1a0652c46bf40c9801e2f3c01281eb08a603d47008b4102e632bc0648df502a2239c0bd8dfb1afe3144b27861b1bbd032607a8e01168205cc657800d1a06114c0078bcf01ce314493f881d22ee45846d680fb1a8a0cec06480d51bbd039e0b98caf022a003c5e7802503d638d4a648ddf0eb2060c0a686132cfa37ea064c0f51c022d040b98caf08a611bc0078bcf004a032493f81a503c20f44073881d1bf635fc8bb817905464fc43c5947681eb2d04214800f179e1f0401281eb020e31440aa8caf1e2236b407a812d21c2340c6fa833b07ee04ac6a241078f8211bc0078bcf004a07ac5a08107025a37d2012cb41001e2f3c03a8dcf08a61ef403c8e01023231440a98d7f03d6041c6fa814b1a0604bc65781b7004904be04880b9014e064c097414b8f7a01e4700811918a239d46ef412f9bf624bc6d64025922200946fd41079b9e114c0a98d7f085249dc40b881d103e039c4a7888d03264ccc681833b1a8a031c0838cae82331ef403c8e01001e2f3c03a8dcf085204646578f111b5a2d0407a8d031bbe52640ac83b512820f441ae8d44825723746bf411983d61ef403c8e0100ea373c5a080f50146031c6818ddf019616ac6a240f99bc2314c7248e0481a707ac09640b3816204a2029c053015b0284aef409b81de58c490f405380a604c405e807b0b4606fc07781f92839007e0f5813303d6007c0ee92c1010609ac0df802704fa03ba047c3df057d020604b81ad1dae19e41428e85057a0f7c04081d5018e47fa011d5df09b1005e0c7800f802e003c0118b48802f008c00b40598076137a011c169011e02b40f5812b1f32003c069821109be026c39d95df0062053c0b74017801e005c56f8023037603dc31c80f9166610d404781eb0166137c069800f00b20f441f3811103b503e65a6802380f2008a069c1eb011e02cc26e40578fae034a026c45f0fae2d344c98ade801f07ac04780d1001e02cc79a84de801f07ac068808f016604bc0d1800f01f23cfc26f804d095d003e0f5808f034e0344059812f037a50e403983ed02ee02d42d984bd03461dec08c85f10f7a05c402b81a9001e08d40139551026203cc090830d0336052c88b419b9cba323a0a5d00f225e437401b90fb2786070c85c400f82661f5c59d800f222e13e4813412f816607ac068808f019a073426f40e38f221b2c3c687530789028e099812f01c6045c05181090802052a0bcc179038105b60288075030502660cd809913b605b440b859d1c09066e0cd84ed03322f942298817196503ae3a580eb01c5035e23480d704a9036656f80d9169907a603b805e835b02c40b2402b83d604c40c480f5051e00ac00f4165811e07ac0998131017a075c26287410e7601d40f481652a6e59bc1f882a1065a06b40904035806a1b4c41b966483d307ac00f41d783d6025c39d8049809213620cfc19f2a6d039e0738dce82db2d7c0b68c2a839f109c4af41c983d601d403941c3806a128a0d6c077057a0b0437091fe82db066c0cb8bec825b028403940d788d2070c339401b901a06b42ce801a81571d2c0b680aa813b230c06b4059857e0164160405781a2072402b809d09be08240fe812c839302cc04e820f042e03340e480d1039b4f0c15e41c9813a137a0e3c307038b4074580412b82d202f409840af866602d40954005815e00120e0d1e3000901c60388004837f087400241bd849a0012074c0e9000906ae0d580048377297c00241b9a69600120a7c14f000906c611c8004824b049400241af8a1200120d4c36d0009069e12780048347069c002419f8a2600120c1d48d000906064e1800482ff1564002417d83ea0012062c0c5000905de100800482e307cc002416f90fe00120b5c1bf000905a6374800480cf019c0024025804a0012011c0230009007e00f800482c709a4002416182c600120afc35100090576181800482ab25bc002406b80d600120a8c6610009052e2678004828f171c0024145a80e001209cd6670009046e48180048233531c0024117a02a0012087c935000903e6a19800481eb517c00240eda5920012072c93b0009038e492800481bb4cec00240d1a5760012061c66b000902e69418004816f1de400240b58c860012054c65b0009029e2e4800481431754002409d8ba2001204bc5cf0009024630f8004811f176c00240798f8e001203bc645000901d63e6800480e719a4002405f8cce001202ec65f0009015632e800480a3188c002404b8dd60462024c4cd008f026c0984045a63e4cac199403f9c9e2264b32401da13e42840d9903480371e146df400f8fae1a22005c00528be0074007800b07e2006c15f4039a8ce001200dc0050036003c005945f003a13542f385cf013e17541f882bb050200fc01c957b247d00e6002800d0eea003ca2f801d007e062c3c8854d055d006e002803909aa517c2228623047e4e9c1998043001e002c00e80451cf60adc00d4045800a0e043978668808701e49a6401b855a006a01cc005001e00e4a2f801d0c46190c01f8049039a16cc265806a807f0014222946680730014a2f801d088a135431196a9242d006e5a481d50f22071a007c003001b518c002400b8ade0012004d32b09b1001e3e0842904950016004800b0f7a001ca0f80090016) (q (ReplayFast.packedGroup 6 0x2240998131017a007c01a84dd09be01fcaef8031875a00c201ac009005e07ac0448133026202f400f8005012e02b4a0984d9024247c401a8467079e104c0fb403583d602240988005026602f400f80ad2826048404b84d923e2000407480a1001203cc379800f057a00c415f817503620bfc0df83d10f7a01e43908087013203d407d80d2801307ac0448133003e00d404b80ad001100d60f5813309ba137c4fe932b0d560312017c1eb011204cc09880bd003e001400782190046025c0ea829b0112007c015c1eb0266008c0568097026202f400282190b460124002800f03aa119c96083312382101401c809a804707ac099802301a23b92011c1eb02ee01cc0988133017a001410c807b0b46003c26f81d52bbe119c09481af019a1ea408991c101cd007e0f5801f016204c4099802f200e008c0308063210a43142d180cd0251008e017801f004602c4803911f006a42d4017801f03d600ac0589007223e00dc87a803b0d6603140f5813109ba01fc081402f8162007c0f584dd005e02c400b803d03ce00ac844803720fe007c0f181eb026604c405e800500fe0484843830d0d2a00fc995931f20f21ad496f85a0807f013c00781eb016a03440bf80ef03124f0c8b6403d83d602c40998017003e00bc0f1804f026202f4002800f1fe606347ff803d00fe048401f80b501a205fc0778189070645b201fc07f03d6040a01ec0b1003e00ca017c0b1003e00f40178032807b02c400f81eb09bd00be05881eb002e007c02580cd026604c42d18273005e07b47fd800f000a04ac00086c7004602f410c830d20121a5436d8909121a047c4308295067a0e6417481d51ff203449e1402f83d602c40988133017a001410c801f019a01ec2d1802b004605c40078e8b1fde416401b806320be00d401d90570d6603140ea802f09ba1064aab83df051d00ae0f580b1026604c400f910f200a005c0f381ed2106168c83040238162007c86a81eb026204cc7fe801701ca07b42d1905a803f014c0118059003e402426984cd21ee441427a869f034222fc8ef84a5007a408c09190410a1e0092011c1eb00561334802401f80b21a540f5805301d2001405881310266075c011803f098a007c9f290031fe63fd47fd92a500ca242202cc1eb00a6444c805912909a6133487c9107042606cc81281232085014e04481eb026204cc05e8005004603f40cf81d6807f07ac0988133017a001401180fd011e06b2011c1eb0e75006eaf18fb8803309b408240058162006c0f581330392006c09c8019001e001404b805d091254e41f18206803707ac00c801b00ba02c4099813102d6057c01180b1012e07ac26281748037003c002816b03d6014c00d80b1006604cc04e8793031202fc01f947c8037006c029c1eb01ae029402c401b80ee00642f68005018e006c28c803f0329012e0f58131027e04ca01fc00f03d60fc405880691dda04c44fe80ce803700140b5800f27164904059800f1d9a4e2c0f583f1019a02c40348eed01dd00660f580b9009606b401f81eb0172012c0d686f3001e00140b5818902321ef4035818f018e009c00c80d700ea01e477783f1055a014c38984af0f220004871905d21ca021c00d815701f1014e00280ef00d1012e02580530032009c00281eb016204cc077806b02d601c4aef810109b24caca9b407180ee106c1c591a48097014c00c8027000a07ac058813301de012c4128a1680a707ac01f80b900a603b40be80c9014a075a029c1eb00d6003c029938b24122884098405383d600fc05c80d7014a00ec0eb403f807e07ac0978109021a04ec060403f83d60464035807904ee04bc084931f144204ec09e400580ee07ac02880dd0146036c07080b1000a04c40868a2106421d4402581ac806707ac26e402fa582074c0618148805700ac05881eb200900ae00781eb011200cc0508133005613640568080805700ac017403383d6022426e402f83d6420a00fc0a12bbe059404b81eb003e014a015c1eb0056005c0f290e4805702240f5803f005e216401984dd0112025c050800f03d641841c1802a807f005c0f581e7221e02240f5803f02650196926811f0d92235a01fc1df025a07ac83080cb0142025c032808d0fe6482c8ef800f03d6013c0a681ad0312062c37995df0c0a01c409a8ef121e642cc2c9858f0d4e00fc12e84a70c261f5427193a4829b07ac1ad8387070642cc34d82790d4a45520a5c0ad09b90516995814f0b6904be0f595e4825b07ac880412b8b5e4b8208dc5a723e1022e027808b03fe3be208cc1eb03d1041e041929a81fb0cb471640d3843607ac0078b73196e18e406987bd025a0094659927f0a72209c46c8ca881a732dc31c8453001e2dcc07e8cbd00f2003463780d3190a05e465483592d6231e2069c079001e2dcc1ec881701a503f622989d3264e059c6428c93032631bc02d894f0f72521449b80fc81a7034c65940fb93ea114412240d780ee035a07ac15b1806376a073c1cb09b9039683d81e721a903560c381d8819307ac01d8a2080e301c45a44025804a07ac0078bcf0192373c06a8c51028a05b40aa8489087601cc243814d1bf632bc1e885bd0896569a06ac02503d604b407280d51be903960648dcf086a10c470083531a0503560648dcf01ca0f4401281eb00e616f406a8caf001e2f3c9b4819707c6) (ReplayFast.packedGroup 5 0x3872005c003001607ac008801d0e5e00940f580b5004600ac0a780af07be005200ec00501ee07ac03980e90006002c008873f003a443488d912d0366412a00ec0b5029e13349a68419057a037c1c18a888023001403b85eb24aa565c48395df2835002e001800b0bd602d403b92c1124207541ef92970e96004200ac0050eea01dc02b400b83d600140058003016a2d2403b85f5002a0f7c0af80a90e76007420288df0b3e4cd4146814501a9007600280b500ee17ec2fc85eb08fa045c544808b0206009a00ac0050016063c05a8b4900ee0fc403384410706045c1e18015000a02d43c88b4902be02a408180ff0222007200ac005013e501473d802d01521d02005c005000601dc2f5811d24aa565c483927d017a4a4c03e80eb001611141c18e7a8007001405a8b490bd6005405082b503d6027c15b802102061cec001802f015623ac1f88033258a0712019c005016a01dc0a080278b3e4cd406a4003800a07ac00a80210e8201e405080b5013e040c39d82b70bea2d2401380930f224d0c99a83df035e167c0da80030389009e00280b500ee02140e34021800a005401281eb014202d403b85f5004212dc27381b9098e01cc39780228043001400a809f004a07ac05082b5016a2d2403b807300f21cbc010809300461e441dc917b0239008605a85eb0bea131c0d591ef0aea1a141c38094802b02840f58005002a009c05a807709ba137c0a784ab0952049c000857300660a34010811d00fe4c7c4ae82e506f100860028001016a2d2403b8021030e40fc2c5902e8067001405a81108043053c2fa833906d20aba00ac027016a17ec2fc85f70bd617d43c8822f077a0ee41db81eb09ba046c36880bb0042005498b818f035e0f7c0c285f900661da47ea4033804a080c0198511205e40fc0f38fec8067443c84181e7200900c603b8186804f02840028077016a4b040c883d10c5a17ac01887bd00aa1374041826b2536009c0758b3315be073c5784031806a00c40194035816a01dc2f585f50aee041c26d4031898601ca008c005016a01dc008402f800a02d403b85eb2582139c020802701d500ae199932b004740f411081d12089007e0028b3315be3ed45a2400995e20016002800901624022002c01f000a02c40f5813302961362002c035000a07ac0218046800b00d49958005003e07ac199807f021600ac26284c7005e008c018402b806a4cac00283330176000402286b50012007c0588ffb20021a6436f8909023e00ac0368ff2800b02c400f81eb026204cc002807f0296504a002c00503d604c437c8132806b007c0f5809701a202c4017c1eb02850026004802f03d6))) (q (ReplayFast.packedGroup 4 0x5e00280150006058ca8380f7169200340f580dd030216f400b8b4513022c7a00ac00103d602da008c0050c3a28ac58f83df03262e2c9118b0112162c42006c00500062d32005c001000a07ac005807500be014400180d8801700141cc8547000a2ccc001844d001e2b241cc80f103d6002c56f805102c1002e00280d1168a2ccc07b8816800700040f5811500f2017a000c005016a2d240008163000a02d43a488f88003003c0028ac9000a003400d800108be000c05a8b4900ee0664488883112b2002c0ea879101e21d2484d400d800a00c400280250002006c22f8003016a2d24768883112b2063c0cc8b330022002c5889175005203dc0068b008023001405a807703aa01ba005c62d29da3f5c0084001800a01dc08e8015065a000c0058000802b001400a8003016a01dc25b83cb0003001405a81110002005600280b500061e4403b84b7023a00742338241002a0cc200ec005016a1e4403b829b023900560028077023a02d43c88467065a038a008c0050536119c05a807729ae0f1c25b83c08017001405a807729da298425b82408007001400885bd0016000c1e880b51692005400dc00500ee2bc200ac0051592066400f4011800a01dc00583d1016a2d240f580730f7a01e40c78b3300362bc2005c0050006002c03c929108f2) (q (ReplayFast.packedGroup 3 0x3dc2148001002a00240038137168a2b7c46e8a71097e2c42003c0050c8210a44fa81db000e0134446877b03220f7c1a6801315762b7a000c001000a00440078163002a00340f58091028e029c02f8b490f7a005c564800508a62b7c578815312222c7c8bb819300b62c0200bc00516650056002816316660004002800f001a00440f5805100be1ef42148ac915e200545a2861507ee2c7c1ef88dd08820d345888117138e032c7f087591ca20e3c00c8b00802b00144758125163d0046002816316660004002800302c6541c07b8469021e03cc12a81911692003400a8017000a114c0078ac9168a2b7c0ce877b0021) (ReplayFast.packedGroup 0 0x500162ca40028163166600140078ac9000a000c00681630022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39673 : (runProg 6 (evenMask 217) (s39673,get4 s39673 0) p39673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u120 (R u100 (R u84 Z2673 84) 100) 120)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R (R Z6783 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z595,Z4343,Z595,Z595⟩,⟨(R u93 Z1484 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3591,(R (R Z7298 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z922 84),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5239 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6156,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3767,(R (R Z7453 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1141,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1141,Z1141⟩,⟨Z1947,(R Z5482 u103 103),Z1947,Z1947⟩,⟨Z2754,(R (R Z6336 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z504,(R (R (R Z4040 u8 8) u60 60) u124 124),Z504,Z504⟩,⟨Z1346,Z4960,Z1346,Z1346⟩,⟨Z2191,(R Z5630 u103 103),Z2191,Z2191⟩,⟨(R u63 Z3016 63),Z6528,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,(R (R Z6939 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5122,Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z5982 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z178,Z3642,Z7375,Z178⟩,⟨(R u84 Z970 84),Z4667,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1731,Z5266,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R (R Z7470 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1169,(R Z4836 u8 8),Z1169,Z1169⟩,⟨Z2001,(R Z5524 u103 103),Z2001,Z2001⟩,⟨(R u63 Z2804 63),Z6384,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z528,(R (R Z4111 u60 60) u124 124),Z528,Z528⟩,⟨Z1368,Z4985,Z1368,Z1368⟩,⟨Z2223,(R Z5673 u102 102),Z2223,Z2223⟩,⟨(R Z3180 u61 61),Z6564,(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R (R (R Z7076 u16 16) u80 80) u116 116),(R u1 Z44 1)⟩,⟨Z722,(R (R Z4459 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1532 93),(R (R Z5157 u102 102) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6056 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R (R Z7412 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R Z4740 u8 8),(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨(R Z1817 u103 103),Z5419,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6260,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7698,(R u65 Z434 65)⟩,⟨Z1254,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1254,Z1254⟩,⟨Z2107,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2107,Z2107⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6430,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z548,Z4196,Z548,Z548⟩,⟨Z1400,(R Z5022 u102 102),Z1400,Z1400⟩,⟨Z2246,(R (R Z5717 u102 102) u103 103),Z2246,Z2246⟩,⟨(R u63 Z3268 63),Z6618,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,(R (R Z7194 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2482,Z6106,Z2482,Z2482⟩⟩,⟨⟨Z284,Z3729,(R (R (R Z7433 u16 16) u80 80) u88 88),Z284⟩,⟨Z1101,(R Z4766 u8 8),Z1101,Z1101⟩,⟨(R u45 Z1873 45),Z5447,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R Z6306 u16 16) u80 80),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z483,(R Z3980 u8 8),Z483,Z483⟩,⟨Z1311,Z4916,Z1311,Z1311⟩,⟨Z2159,(R (R Z5595 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2968 u60 60),(R Z6476 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z568,Z4315,Z568,Z568⟩,⟨Z1442,(R (R Z5054 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R Z5796 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,Z6690,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R (R Z6787 u16 16) u80 80) u116 116),(R u1 Z9 1)⟩,⟨Z605,(R (R Z4358 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1488 93),(R Z5106 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R (R Z5850 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨Z141,Z3613,(R (R Z7302 u16 16) u80 80),Z141⟩,⟨Z926,(R Z4622 u103 103),Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z5247,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6170,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3793,(R (R Z7457 u16 16) u80 80),Z328⟩,⟨(R Z1145 u88 88),(R (R Z4817 u8 8) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1978,(R (R Z5491 u60 60) u124 124),Z1978,Z1978⟩,⟨(R Z2760 u56 56),(R (R Z6346 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z508,Z4062,Z508,Z508⟩,⟨Z1350,Z4966,Z1350,Z1350⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨Z3041,Z6537,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z6944 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4422,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),Z5131,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6010,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3649,Z7395,(R u100 Z182 100)⟩,⟨Z980,(R (R Z4698 u60 60) u124 124),Z980,Z980⟩,⟨(R u100 Z1752 100),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3843,(R (R (R Z7474 u16 16) u80 80) u116 116),(R (R Z400 u80 80) u88 88)⟩,⟨Z1187,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R Z5529 u60 60) u124 124),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2817 120),(R Z6402 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z535,Z4136,Z535,Z535⟩,⟨Z1376,(R Z4993 u102 102),Z1376,Z1376⟩,⟨Z2230,(R Z5680 u103 103),Z2230,Z2230⟩,⟨Z3195,(R Z6578 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R (R Z7080 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4483 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5163 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6068,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z244,Z3707,(R (R Z7420 u16 16) u80 80),Z244⟩,⟨(R u29 Z1051 29),(R (R (R Z4748 u8 8) u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1849 100),Z5425,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2591 49),(R Z6270 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,Z7734,(R u65 Z447 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z5566,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2908 49),Z6438,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z555,(R Z4219 u102 102),Z555,Z555⟩,⟨Z1409,(R Z5029 u103 103),Z1409,Z1409⟩,⟨Z2269,(R Z5723 u102 102),Z2269,Z2269⟩,⟨(R u120 Z3305 120),Z6638,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,(R (R Z7199 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2486 u80 80),Z6114,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z295 u102 102),Z3738,(R (R (R Z7438 u16 16) u80 80) u116 116),(R Z295 u102 102)⟩,⟨Z1108,(R Z4773 u8 8),Z1108,Z1108⟩,⟨(R (R Z1920 u102 102) u103 103),Z5452,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,(R Z3994 u8 8),Z489,Z489⟩,⟨Z1322,Z4923,Z1322,Z1322⟩,⟨Z2174,Z5601,Z2174,Z2174⟩,⟨Z2982,(R Z6486 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z575,Z4323,Z575,Z575⟩,⟨(R u84 Z1450 84),(R Z5064 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5802 u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3333,Z6701,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R (R Z6791 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z614 u80 80),Z4378,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5886,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3617,(R (R Z7306 u16 16) u80 80),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z936,(R Z4643 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6184,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z3800,(R (R (R Z7462 u16 16) u80 80) u116 116),Z334⟩,⟨Z1152,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1152,Z1152⟩,⟨Z1987,(R (R Z5500 u60 60) u124 124),Z1987,Z1987⟩,⟨(R u120 Z2771 120),(R Z6356 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,⟨Z1356,(R Z4971 u103 103),Z1356,Z1356⟩,⟨Z2205,(R (R Z5650 u60 60) u124 124),Z2205,Z2205⟩,⟨(R (R Z3048 u124 124) u127 127),Z6544,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z7059,(R u1 Z36 1)⟩,⟨Z696,(R Z4434 u102 102),Z696,Z696⟩,⟨(R u29 Z1508 29),Z5136,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6030,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3675,(R (R Z7400 u16 16) u80 80),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1017 84),(R (R Z4722 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,Z5293,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3852,(R (R Z7481 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R Z4852 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u100 Z2074 100),Z5535,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u120 Z2869 120),Z6414,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z539,(R Z4154 u102 102),Z539,Z539⟩,⟨Z1381,(R (R Z4999 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2236,Z5687,Z2236,Z2236⟩,⟨Z3208,Z6588,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z7156,(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R (R Z4501 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6082,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z3715,(R (R (R Z7424 u16 16) u80 80) u88 88),Z265⟩,⟨(R u93 Z1077 93),(R Z4754 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1857 100),Z5432,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2615 113),Z6282,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,Z3881,Z7794,Z465⟩,⟨(R u93 Z1287 93),Z4906,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,(R (R Z5574 u60 60) u124 124),Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R Z6454 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4235,Z559,Z559⟩,⟨Z1413,(R Z5034 u103 103),Z1413,Z1413⟩,⟨Z2275,Z5732,Z2275,Z2275⟩,⟨Z3317,(R Z6660 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,Z7258,(R u1 Z104 1)⟩,⟨Z901,(R (R Z4592 u102 102) u103 103),Z901,Z901⟩,⟨Z1624,Z5220,Z1624,Z1624⟩,⟨(R u49 Z2493 49),Z6130,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3758,(R (R Z7444 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1117,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1117,Z1117⟩,⟨Z1931,Z5458,Z1931,Z1931⟩,⟨Z2731,(R (R Z6317 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z496,(R Z4008 u8 8),Z496,Z496⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨Z2180,Z5606,Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z6498,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z585,(R Z4334 u102 102),Z585,Z585⟩,⟨(R Z1462 u124 124),(R (R Z5070 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2316 109),(R Z5817 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z6757,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R Z6863 u116 116),(R u65 Z21 65)⟩,⟨Z618,(R Z4392 u103 103),Z618,Z618⟩,⟨(R u93 Z1496 93),(R Z5118 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3633,Z7346,(R u100 Z174 100)⟩,⟨(R Z960 u20 20),(R (R Z4661 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3816,(R (R Z7466 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1160,(R (R Z4829 u8 8) u102 102),Z1160,Z1160⟩,⟨Z1995,(R (R Z5518 u60 60) u124 124),Z1995,Z1995⟩,⟨(R Z2785 u102 102),Z6368,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z519,(R Z4091 u103 103),Z519,Z519⟩,⟨Z1360,(R (R Z4976 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2211,Z5657,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6556,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4445,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6046,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R (R Z7408 u16 16) u80 80),(R u1 Z213 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4736 u8 8),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1789 u36 36),Z5301,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2577 49),Z6252,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3857,Z7497,(R u1 Z414 1)⟩,⟨Z1200,(R (R Z4869 u8 8) u102 102),Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R Z5551 u102 102) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6422,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z544,(R (R Z4178 u60 60) u124 124),Z544,Z544⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨Z2240,(R (R Z5695 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u63 (R Z3235 u61 61) 63),Z6596,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R (R Z7189 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z776,(R Z4518 u102 102),Z776,Z776⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5176,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2461 u16 16),Z6090,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z270 u8 8),Z3721,(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z270 u8 8)⟩,⟨Z1095,(R (R Z4759 u8 8) u102 102),Z1095,Z1095⟩,⟨(R (R u100 Z1867 100) u116 116),Z5441,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z6298 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z475,Z3885,Z7830,Z475⟩,⟨Z1304,Z4910,Z1304,Z1304⟩,⟨Z2152,Z5587,Z2152,Z2152⟩,⟨Z2946,(R Z6466 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z563,Z4246,Z563,Z563⟩,⟨Z1425,Z5042,Z1425,Z1425⟩,⟨(R u100 Z2283 100),(R (R Z5744 u60 60) u124 124),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3321,(R Z6668 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R (R Z7294 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z907 u20 20),(R Z4602 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1630 u16 16),(R (R Z5232 u60 60) u124 124),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z316,Z3762,(R (R Z7448 u16 16) u80 80),Z316⟩,⟨Z1131,(R Z4802 u8 8),Z1131,Z1131⟩,⟨Z1940,(R Z5474 u102 102),Z1940,Z1940⟩,⟨Z2744,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2744,Z2744⟩⟩,⟨⟨Z500,(R Z4023 u8 8),Z500,Z500⟩,⟨Z1336,Z4953,Z1336,Z1336⟩,⟨Z2185,(R Z5623 u102 102),Z2185,Z2185⟩,⟨(R Z2998 u124 124),(R Z6512 u116 116),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z589,(R Z4338 u103 103),Z589,Z589⟩,⟨(R u29 Z1474 29),(R Z5094 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z5823 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z6779 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z6784 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z599,Z4350,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3594,(R (R Z7299 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u84 Z923 84),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1654 u88 88),Z5242,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3771,(R (R Z7454 u16 16) u80 80),(R Z323 u8 8)⟩,⟨(R Z1142 u88 88),(R Z4811 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1948,Z1948⟩,⟨(R Z2756 u56 56),(R (R Z6341 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z505,(R Z4042 u8 8),Z505,Z505⟩,⟨Z1347,Z4961,Z1347,Z1347⟩,⟨Z2192,Z5632,Z2192,Z2192⟩,⟨(R u63 Z3017 63),Z6533,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3455,(R (R (R Z6940 u16 16) u80 80) u116 116),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4411 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5986,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3644,(R Z7377 u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z971 84),(R (R Z4682 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1733 u36 36),(R Z5278 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),Z6206,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3825,(R (R Z7471 u16 16) u80 80),Z380⟩,⟨Z1170,(R Z4838 u8 8),Z1170,Z1170⟩,⟨Z2002,Z5525,Z2002,Z2002⟩,⟨(R u63 Z2805 63),Z6386,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,⟨Z1369,Z4986,Z1369,Z1369⟩,⟨Z2224,(R Z5674 u102 102),Z2224,Z2224⟩,⟨(R Z3181 u61 61),Z6570,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R (R Z7077 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z724,Z4462,Z724,Z724⟩,⟨(R u93 Z1533 93),(R Z5158 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R Z7415 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1042,(R (R Z4742 u8 8) u102 102),Z1042,Z1042⟩,⟨(R u100 Z1845 100),Z5420,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2588 49),Z6262,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7703,(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R Z5557 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4203,Z550,Z550⟩,⟨Z1406,(R Z5023 u102 102),Z1406,Z1406⟩,⟨Z2249,(R Z5718 u102 102),Z2249,Z2249⟩,⟨(R u63 Z3274 63),Z6622,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R (R Z7195 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4535,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),Z6108,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3733,(R (R Z7434 u16 16) u80 80),Z285⟩,⟨Z1105,(R Z4769 u8 8),Z1105,Z1105⟩,⟨(R u45 Z1880 45),Z5448,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R Z6308 u16 16) u80 80),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z484,(R Z3990 u8 8),Z484,Z484⟩,⟨Z1315,(R (R Z4918 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2161,Z5596,Z2161,Z2161⟩,⟨(R Z2970 u60 60),(R Z6478 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z569,Z4316,Z569,Z569⟩,⟨(R u84 Z1444 84),Z5058,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2301 45),(R Z5797 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,Z6692,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R (R Z6788 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z607,(R (R Z4359 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1489 93),(R Z5107 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3614,(R (R Z7303 u16 16) u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z927,(R (R (R Z4637 u60 60) u103 103) u124 124),Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5249 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z329,Z3794,(R (R Z7459 u16 16) u80 80),Z329⟩,⟨(R Z1147 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1980,Z5492,Z1980,Z1980⟩,⟨(R u120 Z2762 120),(R (R Z6348 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,⟨Z1353,Z4967,Z1353,Z1353⟩,⟨Z2199,(R (R Z5640 u60 60) u124 124),Z2199,Z2199⟩,⟨Z3045,Z6538,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R (R Z6945 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z4426,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),Z5132,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u102 102),Z6014,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3651,Z7397,(R u100 (R u84 Z183 84) 100)⟩,⟨Z981,(R (R Z4699 u60 60) u124 124),Z981,Z981⟩,⟨(R u100 Z1753 100),(R Z5285 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3847,(R (R (R Z7477 u16 16) u80 80) u116 116),(R Z401 u80 80)⟩,⟨Z1191,(R Z4847 u8 8),Z1191,Z1191⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),Z5530,(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2820 120),(R Z6404 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z536,Z4137,Z536,Z536⟩,⟨Z1377,(R Z4994 u103 103),Z1377,Z1377⟩,⟨Z2232,(R Z5682 u103 103),Z2232,Z2232⟩,⟨Z3205,(R Z6580 u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R (R Z7081 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4486,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R Z5165 u103 103),Z1553,Z1553⟩,⟨Z2435,Z6070,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3708,(R (R Z7421 u16 16) u80 80),Z247⟩,⟨Z1065,(R Z4749 u8 8),Z1065,Z1065⟩,⟨(R u100 Z1851 100),(R (R Z5428 u60 60) u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2612 113),Z6276,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,Z3878,(R Z7748 u116 116),Z455⟩,⟨Z1278,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5567,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,(R Z4223 u103 103),Z556,Z556⟩,⟨Z1410,(R Z5030 u103 103),Z1410,Z1410⟩,⟨(R u100 Z2270 100),(R Z5725 u103 103),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3306,Z6648,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R (R Z7200 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4546,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5211,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2487 u80 80),Z6118,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z296 u102 102),Z3739,(R (R Z7439 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1111,(R (R Z4775 u8 8) u102 102),Z1111,Z1111⟩,⟨Z1925,(R Z5455 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2713 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,(R Z3997 u8 8),Z491,Z491⟩,⟨Z1323,Z4924,Z1323,Z1323⟩,⟨Z2176,Z5602,Z2176,Z2176⟩,⟨Z2989,(R Z6488 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z579,Z4326,Z579,Z579⟩,⟨Z1451,(R Z5065 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z6705,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R (R Z6792 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z615,(R Z4386 u102 102),Z615,Z615⟩,⟨(R u93 Z1493 93),Z5113,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z5942,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3618,Z7323,(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R Z957 u20 20),Z4651,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6188 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z340,Z3810,(R (R Z7463 u16 16) u80 80),Z340⟩,⟨Z1154,(R Z4824 u8 8),Z1154,Z1154⟩,⟨Z1989,(R (R Z5506 u60 60) u124 124),Z1989,Z1989⟩,⟨(R u120 Z2773 120),Z6358,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,⟨Z1357,Z4972,Z1357,Z1357⟩,⟨Z2207,(R Z5654 u102 102),Z2207,Z2207⟩,⟨(R Z3049 u124 124),(R Z6546 u116 116),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7061,(R u1 Z37 1)⟩,⟨Z714,(R Z4435 u102 102),Z714,Z714⟩,⟨(R u29 Z1509 29),(R Z5139 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6034,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3677,(R (R Z7403 u16 16) u80 80),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1018 84),(R (R Z4723 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1782,(R (R Z5295 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6238,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3854,(R (R Z7484 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R (R (R Z4856 u8 8) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5536,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u120 Z2874 120),Z6416,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨Z1382,Z5000,Z1382,Z1382⟩,⟨Z2237,Z5688,Z2237,Z2237⟩,⟨Z3209,Z6590,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,Z7170,(R u65 Z68 65)⟩,⟨(R Z772 u80 80),(R (R Z4502 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5172,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2458 u16 16),Z6084,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z266,Z3716,(R (R (R Z7426 u16 16) u80 80) u88 88),Z266⟩,⟨(R u93 Z1082 93),(R Z4755 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1859 100),Z5436,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,Z3882,Z7801,Z466⟩,⟨(R u93 Z1292 93),Z4907,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,Z5575,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z6458 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,(R (R Z4241 u60 60) u124 124),Z560,Z560⟩,⟨Z1414,Z5037,Z1414,Z1414⟩,⟨(R u100 Z2277 100),(R (R Z5735 u60 60) u124 124),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3318,(R Z6662 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,Z7275,(R u65 Z115 65)⟩,⟨(R Z904 u20 20),(R Z4594 u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1627 u16 16),Z5222,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),Z6132,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,Z3759,(R (R Z7445 u16 16) u80 80),Z300⟩,⟨Z1119,(R Z4799 u8 8),Z1119,Z1119⟩,⟨Z1934,(R (R Z5461 u60 60) u124 124),Z1934,Z1934⟩,⟨Z2734,(R (R Z6318 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z497,(R (R Z4014 u8 8) u102 102),Z497,Z497⟩,⟨Z1330,(R (R Z4934 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2182,(R Z5618 u102 102),Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z6502,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4335 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),Z5071,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z5818 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R (R Z6764 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z6902 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5119 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3635,Z7351,(R u84 Z175 84)⟩,⟨(R u84 Z967 84),(R (R Z4662 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6198,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3820,(R (R Z7467 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1164,(R (R Z4830 u8 8) u103 103),Z1164,Z1164⟩,⟨Z1996,Z5519,Z1996,Z1996⟩,⟨Z2787,Z6374,Z2787,Z2787⟩⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,⟨Z1362,Z4977,Z1362,Z1362⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6558,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R (R Z7073 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4449,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5143,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6048,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3688,(R (R Z7409 u16 16) u80 80),Z218⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R Z4737 u8 8),(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨(R u100 Z1799 100),(R (R Z5304 u60 60) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2578 49),Z6254,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7500,(R u1 Z415 1)⟩,⟨Z1203,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z1203,Z1203⟩,⟨(R u45 Z2090 45),(R Z5552 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6424,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z545,(R (R Z4179 u60 60) u124 124),Z545,Z545⟩,⟨Z1394,(R (R Z5009 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2241,Z5696,Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6606 u116 116),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3543,(R (R (R Z7190 u16 16) u80 80) u88 88),Z87⟩,⟨Z830,(R Z4519 u102 102),Z830,Z830⟩,⟨(R u29 Z1567 29),Z5178,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,Z6092,Z2467,Z2467⟩⟩,⟨⟨Z275,Z3722,(R (R (R Z7430 u16 16) u80 80) u88 88),Z275⟩,⟨Z1096,(R (R Z4760 u8 8) u103 103),Z1096,Z1096⟩,⟨(R (R u100 Z1868 100) u116 116),Z5443,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6300 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z476,Z3886,Z7831,Z476⟩,⟨Z1307,(R Z4912 u102 102),Z1307,Z1307⟩,⟨Z2156,(R Z5590 u103 103),Z2156,Z2156⟩,⟨Z2952,(R (R Z6470 u88 88) u116 116),Z2952,Z2952⟩⟩,⟨⟨Z564,Z4247,Z564,Z564⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5044 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u100 Z2286 100),(R (R Z5750 u60 60) u124 124),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3323,Z6674,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z908,(R Z4603 u102 102),Z908,Z908⟩,⟨(R Z1631 u16 16),Z5233,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2507 113),Z6142,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z317,Z3763,(R (R Z7450 u16 16) u80 80),Z317⟩,⟨Z1138,(R (R Z4804 u8 8) u102 102),Z1138,Z1138⟩,⟨Z1943,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1943,Z1943⟩,⟨Z2751,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2751,Z2751⟩⟩,⟨⟨Z501,(R Z4030 u8 8),Z501,Z501⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨Z2186,(R Z5625 u103 103),Z2186,Z2186⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R Z4339 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1475 29),Z5095,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R (R Z6780 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R (R Z6785 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z600,Z4351,Z600,Z600⟩,⟨(R u93 Z1486 93),Z5102,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5841,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3595,(R (R Z7300 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z924 84),(R Z4614 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1655 u80 80),(R (R Z5244 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6162,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3773,(R (R (R Z7455 u16 16) u80 80) u116 116),(R Z324 u8 8)⟩,⟨(R Z1143 u88 88),(R Z4814 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R Z5486 u103 103),Z1949,Z1949⟩,⟨(R Z2757 u56 56),(R (R Z6344 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z506,(R Z4043 u8 8),Z506,Z506⟩,⟨Z1348,(R (R Z4963 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2193,Z5633,Z2193,Z2193⟩,⟨(R u63 Z3018 63),Z6534,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,(R (R Z6941 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4415,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5129 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z5990,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3645,Z7381,(R u100 Z180 100)⟩,⟨(R u84 Z972 84),(R (R Z4683 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1735 u36 36),(R Z5279 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2531 49),Z6208,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z383,Z3830,(R (R Z7472 u16 16) u80 80),Z383⟩,⟨Z1172,(R (R Z4841 u8 8) u103 103),Z1172,Z1172⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨(R u63 Z2807 63),Z6390,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,⟨Z1370,(R (R Z4988 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2225,(R Z5675 u102 102),Z2225,Z2225⟩,⟨(R Z3182 u61 61),Z6574,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨Z61,Z3505,(R (R Z7078 u16 16) u80 80),Z61⟩,⟨(R Z745 u16 16),Z4470,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5159 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6062,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R (R Z7416 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R (R Z4743 u8 8) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1846 100),(R Z5422 u102 102),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),Z6264,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7705,(R u65 Z441 65)⟩,⟨(R u29 Z1260 29),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),Z6434,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z551,Z4211,Z551,Z551⟩,⟨Z1407,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1407,Z1407⟩,⟨Z2255,(R Z5719 u102 102),Z2255,Z2255⟩,⟨Z3280,Z6624,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4541 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5208,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2484 u80 80),(R (R Z6109 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z287,Z3735,(R (R Z7436 u16 16) u80 80),Z287⟩,⟨Z1106,(R Z4770 u8 8),Z1106,Z1106⟩,⟨(R u45 Z1885 45),Z5449,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2682 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z486,(R Z3991 u8 8),Z486,Z486⟩,⟨Z1317,Z4919,Z1317,Z1317⟩,⟨Z2162,(R Z5599 u102 102),Z2162,Z2162⟩,⟨Z2978,(R Z6482 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z573,Z4318,Z573,Z573⟩,⟨Z1445,Z5061,Z1445,Z1445⟩,⟨(R u45 Z2302 45),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,Z6694,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R Z6789 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),(R (R Z4360 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5108,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3615,(R (R Z7304 u16 16) u80 80),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z928,(R (R (R Z4638 u60 60) u103 103) u124 124),Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6178,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z3795,(R (R Z7460 u16 16) u80 80),Z331⟩,⟨Z1148,(R Z4819 u8 8),Z1148,Z1148⟩,⟨Z1983,Z5494,Z1983,Z1983⟩,⟨(R u120 Z2764 120),Z6350,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,⟨Z1354,Z4968,Z1354,Z1354⟩,⟨Z2203,Z5641,Z2203,Z2203⟩,⟨(R (R Z3046 u124 124) u127 127),Z6541,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R (R Z7038 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z694 u16 16),Z4427,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5133,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6018,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z184 84),Z3671,(R (R Z7398 u16 16) u80 80),(R u84 Z184 84)⟩,⟨Z982,Z4702,Z982,Z982⟩,⟨(R u100 Z1754 100),(R Z5287 u103 103),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2555 113),Z6224,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3848,(R (R (R Z7478 u16 16) u80 80) u116 116),(R Z402 u88 88)⟩,⟨Z1193,(R (R Z4850 u8 8) u102 102),Z1193,Z1193⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z5533 u102 102),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6410,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z537,Z4138,Z537,Z537⟩,⟨Z1378,Z4996,Z1378,Z1378⟩,⟨Z2233,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2233,Z2233⟩,⟨Z3206,Z6582,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7138,(R u65 Z65 65)⟩,⟨Z750,Z4487,Z750,Z750⟩,⟨(R u29 Z1554 29),(R Z5166 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2452,Z6074,Z2452,Z2452⟩⟩,⟨⟨Z255,Z3710,(R (R Z7422 u16 16) u80 80),Z255⟩,⟨(R u93 Z1070 93),(R Z4751 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1853 100),Z5429,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2613 113),Z6278,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3879,(R Z7776 u116 116),Z459⟩,⟨(R u93 Z1281 93),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6442,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4226,Z557,Z557⟩,⟨Z1411,(R Z5031 u103 103),Z1411,Z1411⟩,⟨Z2272,(R Z5726 u103 103),Z2272,Z2272⟩,⟨(R u120 Z3310 120),(R Z6654 u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R (R Z7201 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z883,Z4547,Z883,Z883⟩,⟨(R Z1604 u127 127),(R Z5214 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2490 49),Z6120,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3741,(R (R Z7442 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1114,(R (R Z4776 u8 8) u103 103),Z1114,Z1114⟩,⟨Z1928,(R Z5456 u103 103),Z1928,Z1928⟩,⟨(R u113 Z2714 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z492,(R Z3999 u8 8),Z492,Z492⟩,⟨Z1327,Z4925,Z1327,Z1327⟩,⟨Z2177,Z5603,Z2177,Z2177⟩,⟨Z2990,Z6494,Z2990,Z2990⟩⟩,⟨⟨Z580,Z4327,Z580,Z580⟩,⟨(R u84 Z1453 84),Z5067,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2314 109),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R (R Z6733 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,Z6809,(R u65 Z19 65)⟩,⟨(R Z616 u80 80),(R Z4387 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z5115,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z5954,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z172,Z3619,(R Z7341 u88 88),Z172⟩,⟨(R Z958 u20 20),Z4654,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6190,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3811,(R (R Z7464 u16 16) u80 80),Z343⟩,⟨Z1155,(R Z4826 u8 8),Z1155,Z1155⟩,⟨Z1990,Z5509,Z1990,Z1990⟩,⟨(R u120 Z2775 120),Z6362,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z517,(R Z4086 u102 102),Z517,Z517⟩,⟨Z1358,Z4973,Z1358,Z1358⟩,⟨Z2209,(R Z5655 u103 103),Z2209,Z2209⟩,⟨(R (R Z3050 u124 124) u127 127),Z6550,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7066,(R u1 Z38 1)⟩,⟨Z715,Z4442,Z715,Z715⟩,⟨(R u29 Z1510 29),(R Z5140 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6038,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R (R Z7404 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u84 Z1023 84),(R Z4733 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1783,Z5296,Z1783,Z1783⟩,⟨Z2575,Z6242,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3855,(R (R Z7486 u16 16) u80 80),Z406⟩,⟨(R Z1198 u88 88),(R Z4857 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2076 120),Z5537,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2880 120),Z6418,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z542,Z4170,Z542,Z542⟩,⟨Z1383,(R Z5003 u102 102),Z1383,Z1383⟩,⟨Z2238,(R (R Z5690 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u63 (R Z3232 u61 61) 63),Z6592,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R (R Z7173 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),(R (R Z4503 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z5173,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2459 u16 16),Z6086,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z267,Z3718,(R (R (R Z7427 u16 16) u80 80) u88 88),Z267⟩,⟨(R u93 Z1083 93),(R Z4756 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1862 100),Z5438,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2617 113),Z6288,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3883,(R Z7805 u116 116),Z471⟩,⟨(R u93 Z1293 93),Z4908,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R (R Z5578 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z6462 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z561,(R (R Z4242 u60 60) u124 124),Z561,Z561⟩,⟨Z1416,(R (R Z5039 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u100 Z2279 100),Z5738,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,(R Z6664 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,Z7290,(R u65 Z116 65)⟩,⟨(R Z905 u20 20),(R Z4595 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1628,(R Z5226 u102 102),Z1628,Z1628⟩,⟨(R u49 Z2502 49),Z6134,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z314,Z3760,(R (R Z7446 u16 16) u80 80),Z314⟩,⟨Z1120,(R Z4800 u8 8),Z1120,Z1120⟩,⟨Z1936,Z5462,Z1936,Z1936⟩,⟨Z2742,(R (R Z6321 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z498,(R (R Z4015 u8 8) u102 102),Z498,Z498⟩,⟨Z1332,Z4935,Z1332,Z1332⟩,⟨Z2183,(R Z5620 u102 102),Z2183,Z2183⟩,⟨(R Z2995 u124 124),Z6504,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4336 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1471 29),Z5088,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z6766,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z6932 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5120,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z5974,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3639,(R Z7364 u116 116),(R u100 Z176 100)⟩,⟨(R u84 Z968 84),(R (R Z4663 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1729,Z5263,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3821,(R (R (R Z7468 u16 16) u80 80) u116 116),(R Z350 u103 103)⟩,⟨Z1165,(R Z4831 u8 8),Z1165,Z1165⟩,⟨Z1998,Z5521,Z1998,Z1998⟩,⟨(R u63 Z2801 63),(R Z6378 u116 116),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z524,(R (R Z4109 u60 60) u124 124),Z524,Z524⟩,⟨Z1363,Z4979,Z1363,Z1363⟩,⟨Z2219,(R (R Z5660 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6560,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R (R Z7074 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z720 u80 80),Z4451,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6050,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R (R Z7410 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R Z4738 u8 8),(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨(R u100 Z1800 100),(R (R Z5310 u60 60) u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R Z7664 u88 88),(R u1 Z420 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4874 u8 8) u102 102),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2095 45),(R Z5553 u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6426 u116 116),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z546,Z4194,Z546,Z546⟩,⟨Z1395,Z5010,Z1395,Z1395⟩,⟨Z2242,(R (R Z5699 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3264,Z6612,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R (R Z7191 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4527,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5180 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2469,Z6094,Z2469,Z2469⟩⟩,⟨⟨Z276,Z3724,(R (R (R Z7431 u16 16) u80 80) u88 88),Z276⟩,⟨Z1098,(R Z4761 u8 8),Z1098,Z1098⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5445 u102 102),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z477,(R (R Z3963 u60 60) u124 124),Z477,Z477⟩,⟨Z1309,(R Z4913 u103 103),Z1309,Z1309⟩,⟨Z2157,Z5591,Z2157,Z2157⟩,⟨Z2964,(R (R Z6472 u88 88) u116 116),Z2964,Z2964⟩⟩,⟨⟨Z565,Z4313,Z565,Z565⟩,⟨Z1440,Z5045,Z1440,Z1440⟩,⟨(R Z2291 u124 124),(R (R Z5791 u102 102) u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,Z6676,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R (R Z7296 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z920 84),(R Z4604 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1632 u16 16),Z5236,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6146 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z319,Z3764,(R (R Z7451 u16 16) u80 80),Z319⟩,⟨Z1139,(R (R Z4805 u8 8) u103 103),Z1139,Z1139⟩,⟨Z1945,(R Z5479 u102 102),Z1945,Z1945⟩,⟨Z2752,(R (R Z6330 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z502,(R (R (R Z4038 u8 8) u60 60) u124 124),Z502,Z502⟩,⟨Z1343,(R Z4957 u102 102),Z1343,Z1343⟩,⟨Z2188,(R Z5627 u103 103),Z2188,Z2188⟩,⟨(R u63 Z3011 63),Z6520,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z593,(R Z4340 u103 103),Z593,Z593⟩,⟨(R u29 Z1477 29),Z5096,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z5826 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3366,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,(R (R Z6786 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z601,(R (R Z4357 u60 60) u124 124),Z601,Z601⟩,⟨(R u93 Z1487 93),Z5103,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z139,Z3596,(R (R (R Z7301 u16 16) u80 80) u116 116),Z139⟩,⟨(R u84 Z925 84),(R Z4615 u102 102),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5245,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6164,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3774,(R (R Z7456 u16 16) u80 80),(R Z325 u8 8)⟩,⟨(R Z1144 u88 88),(R Z4815 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,Z5488,Z1950,Z1950⟩,⟨(R Z2758 u56 56),(R (R Z6345 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,⟨Z1349,Z4964,Z1349,Z1349⟩,⟨Z2197,(R (R Z5635 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z3023 u60 60),Z6536,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R (R Z6943 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z671,Z4416,Z671,Z671⟩,⟨(R u29 Z1503 29),(R Z5130 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z5994,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3647,(R Z7386 u116 116),(R u84 Z181 84)⟩,⟨Z979,Z4687,Z979,Z979⟩,⟨(R Z1736 u36 36),(R Z5280 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2532 49),(R Z6210 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3842,(R (R Z7473 u16 16) u80 80),Z386⟩,⟨Z1186,(R Z4842 u8 8),Z1186,Z1186⟩,⟨Z2032,Z5527,Z2032,Z2032⟩,⟨(R Z2810 u56 56),Z6394,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,⟨Z1374,Z4989,Z1374,Z1374⟩,⟨Z2229,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2229,Z2229⟩,⟨(R Z3183 u61 61),Z6576,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R Z7079 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),(R Z4479 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),Z6066,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R (R Z7419 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u29 Z1050 29),(R Z4744 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u100 Z1848 100),(R Z5423 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2590 49),Z6268,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,Z7716,(R u65 Z446 65)⟩,⟨(R u29 Z1261 29),(R Z4887 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),(R Z5564 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),Z6436,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z554,(R Z4218 u102 102),Z554,Z554⟩,⟨Z1408,(R Z5027 u102 102),Z1408,Z1408⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R (R Z5722 u60 60) u102 102) u124 124),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u120 Z3304 120),(R Z6632 u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3559,(R (R Z7197 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5209,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),(R (R Z6110 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z290,Z3737,(R (R Z7437 u16 16) u80 80),Z290⟩,⟨Z1107,(R Z4771 u8 8),Z1107,Z1107⟩,⟨(R u45 Z1886 45),(R (R Z5451 u60 60) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2693 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z488,(R Z3992 u8 8),Z488,Z488⟩,⟨Z1321,Z4922,Z1321,Z1321⟩,⟨Z2171,(R Z5600 u103 103),Z2171,Z2171⟩,⟨Z2979,(R Z6484 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z574,Z4319,Z574,Z574⟩,⟨(R u84 Z1447 84),Z5062,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2306 45),(R Z5800 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3332,Z6696,Z3332,Z3332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R (R Z6790 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z613 u80 80),Z4362,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z5109,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3616,(R (R Z7305 u16 16) u80 80),(R (R Z165 u20 20) u36 36)⟩,⟨Z934,(R (R (R Z4639 u60 60) u103 103) u124 124),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5252,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6182,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z3799,(R (R Z7461 u16 16) u80 80),Z332⟩,⟨Z1149,(R Z4820 u8 8),Z1149,Z1149⟩,⟨Z1984,(R (R Z5496 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2769,(R Z6354 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z511,Z4074,Z511,Z511⟩,⟨Z1355,(R Z4970 u102 102),Z1355,Z1355⟩,⟨Z2204,(R (R Z5644 u60 60) u124 124),Z2204,Z2204⟩,⟨(R (R Z3047 u124 124) u127 127),Z6542,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R (R Z7053 u16 16) u80 80),Z35⟩,⟨(R Z695 u16 16),(R Z4433 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6022,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3672,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u100 Z185 100)⟩,⟨Z988,Z4703,Z988,Z988⟩,⟨(R Z1763 u102 102),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),Z6228,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3850,(R (R Z7480 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1195 u88 88),(R (R Z4851 u8 8) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5534 u103 103),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u120 Z2868 120),Z6412,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨Z2235,(R Z5685 u103 103),Z2235,Z2235⟩,⟨Z3207,Z6586,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7143,(R u65 Z66 65)⟩,⟨Z767,Z4495,Z767,Z767⟩,⟨(R u29 Z1555 29),(R Z5167 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2456,(R Z6078 u116 116),Z2456,Z2456⟩⟩,⟨⟨Z256,Z3712,(R (R (R Z7423 u16 16) u80 80) u88 88),Z256⟩,⟨(R u93 Z1076 93),(R Z4753 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1855 100),Z5431,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2614 113),Z6280,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,Z3880,(R Z7785 u116 116),Z460⟩,⟨(R u93 Z1286 93),Z4904,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5572,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4227,Z558,Z558⟩,⟨Z1412,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1412,Z1412⟩,⟨(R u100 Z2273 100),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6658 u116 116),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7250,(R u1 Z103 1)⟩,⟨Z900,(R (R Z4591 u102 102) u103 103),Z900,Z900⟩,⟨Z1606,(R (R Z5219 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2491 49),(R Z6122 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R (R Z7443 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1116,(R Z4777 u8 8),Z1116,Z1116⟩,⟨Z1930,Z5457,Z1930,Z1930⟩,⟨(R u113 Z2719 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,(R Z4007 u8 8),Z495,Z495⟩,⟨Z1328,(R Z4928 u102 102),Z1328,Z1328⟩,⟨Z2178,(R (R Z5605 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2991,Z6496,Z2991,Z2991⟩⟩,⟨⟨Z581,Z4328,Z581,Z581⟩,⟨(R u84 Z1456 84),Z5068,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,(R (R Z6749 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R Z6850 u116 116),(R u65 Z20 65)⟩,⟨(R Z617 u80 80),(R Z4388 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),Z5116,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3620,Z7344,(R u84 Z173 84)⟩,⟨(R Z959 u20 20),Z4655,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z347,Z3813,(R (R Z7465 u16 16) u80 80),Z347⟩,⟨Z1158,(R Z4827 u8 8),Z1158,Z1158⟩,⟨Z1993,(R Z5512 u102 102),Z1993,Z1993⟩,⟨Z2778,Z6366,Z2778,Z2778⟩⟩,⟨⟨Z518,(R Z4087 u102 102),Z518,Z518⟩,⟨Z1359,Z4974,Z1359,Z1359⟩,⟨Z2210,Z5656,Z2210,Z2210⟩,⟨(R Z3051 u127 127),Z6554,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R (R Z7069 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z717,Z4443,Z717,Z717⟩,⟨(R u93 Z1527 93),Z5141,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R (R Z7406 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u84 Z1029 84),(R Z4734 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1788 u36 36),(R (R Z5300 u60 60) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2576 49),(R Z6246 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R (R Z7487 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z4868 u8 8) u102 102) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R (R Z5539 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6420,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z543,(R (R Z4177 u60 60) u124 124),Z543,Z543⟩,⟨Z1390,(R Z5004 u103 103),Z1390,Z1390⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨(R u63 (R Z3234 u61 61) 63),Z6594,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R (R Z7188 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),Z4507,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2460 u16 16),Z6088,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z268 u8 8),Z3719,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R Z268 u8 8)⟩,⟨Z1091,(R Z4757 u8 8),Z1091,Z1091⟩,⟨(R u100 Z1866 100),(R (R Z5440 u60 60) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2626 u116 116),(R (R Z6294 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z472,Z3884,(R Z7821 u116 116),Z472⟩,⟨(R u93 Z1299 93),Z4909,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5584 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2942,(R Z6464 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z562,(R (R Z4243 u60 60) u124 124),Z562,Z562⟩,⟨Z1419,Z5040,Z1419,Z1419⟩,⟨Z2281,(R (R Z5740 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3320,(R Z6666 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R (R Z7293 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z906 u20 20),(R Z4599 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1629 u16 16),Z5230,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z315,Z3761,(R (R (R Z7447 u16 16) u80 80) u116 116),Z315⟩,⟨Z1128,(R Z4801 u8 8),Z1128,Z1128⟩,⟨Z1937,(R (R Z5473 u102 102) u103 103),Z1937,Z1937⟩,⟨Z2743,(R (R Z6322 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z499,(R (R Z4016 u8 8) u102 102),Z499,Z499⟩,⟨Z1335,Z4952,Z1335,Z1335⟩,⟨Z2184,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2184,Z2184⟩,⟨(R Z2996 u124 124),Z6508,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4337 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5093 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5821 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,Z6770,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4409 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5121,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3641,Z7368,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z969 84),Z4666,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1730,(R (R Z5265 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3822,(R (R Z7469 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1167,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1167,Z1167⟩,⟨Z1999,(R Z5523 u102 102),Z1999,Z1999⟩,⟨(R u63 Z2802 63),Z6382,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z525,(R (R Z4110 u60 60) u124 124),Z525,Z525⟩,⟨Z1364,(R Z4983 u103 103),Z1364,Z1364⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨Z3158,Z6562,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R (R Z7075 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z721 u80 80),(R (R Z4458 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z5146,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R Z6054 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z226 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R Z4739 u8 8),(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨(R u100 Z1801 100),Z5418,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2586 49),Z6258,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R Z7671 u88 88),(R u1 Z421 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4876 u8 8) u103 103),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z2096 45),(R Z5554 u102 102),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z6428 u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z547,Z4195,Z547,Z547⟩,⟨Z1396,(R (R Z5021 u102 102) u103 103),Z1396,Z1396⟩,⟨Z2243,(R (R Z5705 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u63 Z3267 63),Z6614,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R (R Z7192 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5181,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2473,Z6096,Z2473,Z2473⟩⟩,⟨⟨Z281,Z3725,(R (R (R Z7432 u16 16) u80 80) u88 88),Z281⟩,⟨Z1099,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1099,Z1099⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5446 u103 103),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z478,(R Z3976 u8 8),Z478,Z478⟩,⟨Z1310,Z4915,Z1310,Z1310⟩,⟨Z2158,Z5593,Z2158,Z2158⟩,⟨Z2965,(R Z6474 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z567,Z4314,Z567,Z567⟩,⟨(R u84 Z1441 84),(R (R Z5048 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,Z6680,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R (R Z7297 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z921 84),(R (R (R Z4609 u60 60) u102 102) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1639,(R Z5238 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3765,(R (R Z7452 u16 16) u80 80),Z320⟩,⟨Z1140,(R Z4806 u8 8),Z1140,Z1140⟩,⟨Z1946,(R Z5481 u103 103),Z1946,Z1946⟩,⟨Z2753,(R (R Z6334 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z503,(R (R (R Z4039 u8 8) u60 60) u124 124),Z503,Z503⟩,⟨Z1345,(R Z4958 u103 103),Z1345,Z1345⟩,⟨Z2189,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨(R u63 Z3012 63),Z6524,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨(R (R u29 Z1483 29) u61 61),Z5097,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R (R Z6782 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39673 ok39673)
