import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 1098969578946330662) (lf 57349)) (node (lf 10551960982613777399830) (lf 105564055797824) (lf 8560181070686570725444) (lf 10551960982613777399830)) (node (lf 95509714830349899516968988) (lf 810733699665920028) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852597349) (lf 7822284278442500816950) (lf 7852597349) (lf 7852597349))) (node (node (lf 11208417415) (lf 3195235) (lf 7969624018563054534664) (lf 11208417415)) (node (lf 31338833174537) (lf 1143997876691730448) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 7084360459103108497438) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788191944845590604) (lf 14228095060) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 783713206178758790) (lf 107215269134352) (lf 140746884644876) (lf 783713206178758790)) (node (lf 131403384971431) (lf 12885426192) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 954855485617012776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975162455) (lf 1062934733606715404) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782161559) (lf 810740302842593320) (lf 140749837434936) (lf 118209782161559)) (node (lf 135802102669479) (lf 810731500911099928) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 139649520484396) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 1130531059885998102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1153059505665212472) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 13087244360) (lf 9445840985396633059444) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 85770229055516) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 139650191573046) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 3342701) (lf 118756383326216) (lf 92919001325701)) (node (lf 101716168335497) (lf 86866250678288) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601103884) (lf 86869740683294) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1958119) (lf 1130481580922486792) (lf 1958119) (lf 1958119))) (node (node (lf 29139004497941) (lf 774702703288090648) (lf 8560036925811680657422) (lf 29139004497941)) (node (lf 4362412049) (lf 8322285584) (lf 4362412049) (lf 4362412049)) (node (lf 122610110881991) (lf 11275305000) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056315) (lf 747682759824424974) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 878300894926897196) (lf 135254426697816) (lf 31337759301641)) (node (lf 35737953542185) (lf 954846689523990552) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 864786790799114286) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 16845930564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 1044943975603830854) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 116556554731587) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 139648446742556) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 117660629778496) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3252619) (lf 9445480638052814864392) (lf 1155085)) (node (lf 11745468587) (lf 810742494416699408) (lf 11745468587) (lf 11745468587)) (node (lf 102158438002440724053245970) (lf 6420241649148895789096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248919785) (lf 1130522262853320712) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516071190661) (lf 878296495806578716) (lf 107762206408726) (lf 99516071190661)) (node (lf 31339638579221) (lf 7084261376612771282968) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 810742499248603180) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975227999) (lf 1153059502846640142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119309428007063) (lf 95668450951214) (lf 6789149506826970382372) (lf 119309428007063)) (node (lf 864792845495992472) (lf 6346391615862070296604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695256) (lf 954858786836348974) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3391773) (lf 17181139072) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 1062977065811017832) (lf 2617319431)) (node (lf 100617059360903) (lf 1597564) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 774706002426953758) (lf 1630279) (lf 1630279)) (node (lf 1621353596925313064) (lf 139646433460296) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 94568470126724) (lf 3408255) (lf 9003056017858387312648) (lf 94568470126724)) (node (lf 846771849111306380) (lf 95663954444304) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 95668786282536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 64329148440629) (lf 10403020812) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47830836387863) (lf 107212853706780) (lf 101166210285606) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 774702703892070424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564376728) (lf 94564443029548) (lf 14564376728) (lf 14564376728)) (node (lf 70926889394241) (lf 1130531059751780372) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1302683) (lf 12080021539) (lf 8560262118987189125158) (lf 1302683)) (node (lf 2056371) (lf 6715389547731715719196) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 105565196386356) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 1130537657895387172) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 882806692436803640) (lf 286739)) (node (lf 122056462254222) (lf 12885450816) (lf 9445705851019532632132) (lf 122056462254222)) (node (lf 12685058221) (lf 9371756723147742019612) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 9371810780636921724982) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133315338247) (lf 3342691) (lf 81372987424776) (lf 40133315338247)) (node (lf 2751766537) (lf 819740897712504848) (lf 2751766537) (lf 2751766537)) (node (lf 7181279307) (lf 810734802667208734) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 1144031961552781398) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 286736) (lf 90169483231246) (lf 1140957193)) (node (lf 130853629149326) (lf 6443040784) (lf 130853629149326) (lf 130853629149326)) (node (lf 65426915254355) (lf 92367298822184) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310421719) (lf 1098963530625744908) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532423) (lf 107213658783784) (lf 134153572876356) (lf 118208171532423)) (node (lf 135801968320663) (lf 9371756720948718764056) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 810743595539005486) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 1098963531296833558) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1130522266879852612) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 6443073603) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705601592) (lf 85770229088284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 105559559307328) (lf 7449944167) (lf 7449944167))) (node (node (lf 756688309476966532) (lf 3285391) (lf 140746616209416) (lf 756688309476966532)) (node (lf 128105521160357) (lf 86869740339216) (lf 128105521160357) (lf 128105521160357)) (node (lf 1827015) (lf 1144001175227039774) (lf 1827015) (lf 1827015)) (node (lf 1958063) (lf 10402988040) (lf 1958063) (lf 1958063))) (node (node (lf 46732801187861) (lf 864774695835664408) (lf 82473304375316) (lf 46732801187861)) (node (lf 1466419) (lf 6198808653873847435288) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 7084333445201925619756) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 1130511268139532302) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 94568939356204) (lf 134155988795496) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 83571205832728) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338135) (lf 864786792409727022) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 14496235547) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1071965573368102982) (lf 11074084997)) (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 6715371534432717832222) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 12885917760) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3449251) (lf 7305793433487435923464) (lf 42333143965709)) (node (lf 15772016811) (lf 94563100622864) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 774711499716657192) (lf 16309215443) (lf 16309215443)) (node (lf 140753462198504) (lf 1130533257969762312) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 117108525670533) (lf 810733699330375708) (lf 134150485868566) (lf 117108525670533)) (node (lf 64325255864341) (lf 711652312329994264) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 7822239236948668891180) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138711704186097745982) (lf 16845537300) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119309428007049) (lf 95662612439086) (lf 9445480653445977653284) (lf 119309428007049)) (node (lf 516157) (lf 711654507863588892) (lf 516157) (lf 516157)) (node (lf 1585337444088922200) (lf 963865986091106350) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3522845) (lf 828752501791981604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 1130537662458789992) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 17047249022) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 774706005648179230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 1144030862041055308) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 107212584452112) (lf 7969660049559096819724) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 98962489376784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 98967321215016) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798452) (lf 747682759690207244) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371463) (lf 864777994370547742) (lf 130853024677926) (lf 47830836371463)) (node (lf 1499191) (lf 774702707113295896) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 11543347244) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 1107970730417373204) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 878307492667850806) (lf 9076897053841562697766) (lf 10478164980977407000588)) (node (lf 1126003272882405530) (lf 94568469331996) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1876131) (lf 12080185396) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 1130504672680280102) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1130522266074546232) (lf 1138821)) (node (lf 352291) (lf 107215269625920) (lf 9445705852119044259910) (lf 352291)) (node (lf 4362592311) (lf 819740902410338332) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 100063880249398) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926082057) (lf 3260777) (lf 82472499068936) (lf 40134926082057)) (node (lf 57727112224777) (lf 85770228695056) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 100066161770526) (lf 1663115) (lf 1663115)) (node (lf 69826438291503) (lf 1015904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 8322048016) (lf 108861181181966) (lf 10134659219)) (node (lf 4362461229) (lf 8322121744) (lf 4362461229) (lf 4362461229)) (node (lf 65426781003799) (lf 11274911784) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 1153006726154289164) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551489900690) (lf 92367298560035) (lf 127556637229126) (lf 7896026205551489900690)) (node (lf 1107986675685179542) (lf 819738701508034584) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321749) (lf 7084369475098456277038) (lf 6510321749) (lf 6510321749)) (node (lf 3490059) (lf 11007123492) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1130533261996294212) (lf 1409359877)) (node (lf 99517145063557) (lf 8322121795) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441906360) (lf 9371900838335818137628) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 954868679756578880) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 3178869) (lf 8560027915313891016712) (lf 1006739467)) (node (lf 1044936279962468516) (lf 819747494782369808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1958031) (lf 117658348077086) (lf 1958031) (lf 1958031)) (node (lf 16040911023) (lf 747682759421771784) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 107212585041944) (lf 118757188632596) (lf 99516071190675)) (node (lf 12282405043) (lf 702645109585575960) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 783720899605282860) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 1130522263255973902) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573028832560988180) (lf 11544059948) (lf 135255768875116) (lf 10330573028832560988180)) (node (lf 106115288719529) (lf 954846692208443416) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 95662612480046) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 16846225512) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 1130538759688732742) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 10939760736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 756691605259616286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 8322121800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 7969885227341442498568) (lf 80999653353768227677749252)) (node (lf 7315234859) (lf 94566321848336) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 94569274638376) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130537656016338952) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822122132367603810436) (lf 954870333855924252) (lf 91270471270436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 7822176175558769311768) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 819749698503360556) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153061709118619886) (lf 828747553519894548) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 7969822186296669536392) (lf 13087653934) (lf 8560262117887677497380) (lf 7969822186296669536392)) (node (lf 1007679) (lf 9371657643955939688476) (lf 1007679) (lf 1007679)) (node (lf 876647) (lf 11677958190) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 1130512369127571492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 1130534364192292972) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 774702701744422928) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 7084333437505344225310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 786508) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 94568939094032) (lf 107761535320076) (lf 9961448974183116652550)) (node (lf 3154468879) (lf 864791188308672528) (lf 3154468879) (lf 3154468879)) (node (lf 134704738771141) (lf 100066832859176) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 882790748511567884) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87421443301523) (lf 107212987695134) (lf 107764488110136) (lf 87421443301523)) (node (lf 65424633258007) (lf 783709903146827800) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 9371900847131911159852) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 1130494776001740822) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 107214598307894) (lf 8707836081472738623544) (lf 846763051944411276)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 98964368621620) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 1130512369261789222) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1071957876786708536) (lf 1138823)) (node (lf 1400995) (lf 117660831105096) (lf 9445804941206451241048) (lf 1400995)) (node (lf 4228309039) (lf 864776898684125212) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 9371909859828724056118) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 91268592222216) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 783713199668314128) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052438445024641036) (lf 105563719991326) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1648386740300070958) (lf 137999849668635) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7748434236364146507923) (lf 711652308504789016) (lf 130851414065166) (lf 7748434236364146507923)) (node (lf 4362461201) (lf 116556554731536) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151126) (lf 9371909852132142661672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050111280234678) (lf 10403037198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1253401) (lf 783720897659125804) (lf 127557845188696) (lf 1253401)) (node (lf 31339772813337) (lf 7896071238244798824472) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 819750796135940142) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 12349300792) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 1107993270875504708) (lf 2483134469)) (node (lf 125906229502117) (lf 14227767331) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9371909845535072895004) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 105561438388288) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3309941) (lf 7305658325498614562824) (lf 9597722763)) (node (lf 1044936279962452104) (lf 92365419511824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071978770662473870) (lf 1144001175227203614) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958125) (lf 882790748243132424) (lf 1958125) (lf 1958125))) (node (node (lf 117110136283283) (lf 107212585271320) (lf 135249863294996) (lf 117110136283283)) (node (lf 16308953267) (lf 9371648634557661675544) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 810742496027377708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672121417788) (lf 1071941932995690510) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 94566322036780) (lf 140753461313646) (lf 101715094462613)) (node (lf 106115288703129) (lf 1143997876692320280) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 11677564974) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 16846274670) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 1130533263338471512) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 139646433230915) (lf 127005338443943) (lf 127005338443943)) (node (lf 116561454579844) (lf 6641602572536254922782) (lf 116561454579844) (lf 116561454579844)) (node (lf 1621353597059760168) (lf 14362001480) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 774704907278172292) (lf 3506557) (lf 8707836055084459556872) (lf 774704907278172292)) (node (lf 59926403915789) (lf 95662343831568) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610133) (lf 783718698971414568) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 698136016963354636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309060) (lf 10940022812) (lf 129753378816036) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 756688308603781144) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376788) (lf 105564659515436) (lf 14564376788) (lf 14564376788)) (node (lf 2105473) (lf 1130512368053829652) (lf 2105473) (lf 2105473))) (node (node (lf 253979) (lf 98961147199523) (lf 9076897052742051069988) (lf 253979)) (node (lf 1548443) (lf 92369446043676) (lf 1548443) (lf 1548443)) (node (lf 942187) (lf 9371765743541136310324) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 1062939682415673380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1153059509289091182) (lf 13355786375)) (node (lf 57727112241189) (lf 83567984181264) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 783713203023888414) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478797) (lf 17046683724) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911367) (lf 100059182293008) (lf 129751768203276) (lf 96217938911367)) (node (lf 7449468943) (lf 1144014369366392848) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 864783493874843688) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 972862741059141644) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615985504407) (lf 107212987924510) (lf 129754720993336) (lf 100615985504407)) (node (lf 101717107957927) (lf 783709906368053272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 9371909854331165917228) (lf 1810587) (lf 1810587)) (node (lf 3391749) (lf 891797948437413910) (lf 3391749) (lf 3391749))) (node (node (lf 8117414155484147122316) (lf 107215269199936) (lf 9445804923614265196600) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 783712103512260636) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 12080382004) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 1062940781927301158) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 1130537658029604902) (lf 286725)) (node (lf 10551960982613777399822) (lf 105559559266368) (lf 9445624786226239815748) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 810733701276532764) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 864791190456238134) (lf 7047258181) (lf 7047258181))) (node (node (lf 13355901063) (lf 3228003) (lf 78074452492296) (lf 13355901063)) (node (lf 57728185999399) (lf 711654505045000208) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 810734799177547806) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590572) (lf 139652204838996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 116553870237712) (lf 9002749775282748817420) (lf 9346855575561)) (node (lf 131403384938639) (lf 105561438289936) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 963862685005971496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 1130533258238197772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 107213658587176) (lf 108864805060676) (lf 100615985488019)) (node (lf 135802102669463) (lf 810731502253277208) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1144008871808827436) (lf 1728715) (lf 1728715)) (node (lf 3358983) (lf 1130533258909286422) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1335435) (lf 3522881) (lf 891820488761327684) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 139651063988296) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 1144000075715379228) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 1144014369366966326) (lf 15369543845) (lf 15369543845))) (node (node (lf 756688309476966532) (lf 3162479) (lf 127552476479496) (lf 756688309476966532)) (node (lf 128105521160359) (lf 86866519113744) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663175) (lf 954849988058906654) (lf 1663175) (lf 1663175)) (node (lf 16040911023) (lf 698139315229851656) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 810731500307120152) (lf 7969822180245194080270) (lf 46731190542357)) (node (lf 1369129474180087848) (lf 1015824) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 122610110881943) (lf 139649252048936) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 1130494775464869902) (lf 1024123) (lf 1024123))) (node (node (lf 48929945346057) (lf 864785690951942188) (lf 140751984918616) (lf 48929945346057)) (node (lf 35737953542169) (lf 10201137176) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 864786791067549742) (lf 14832803997) (lf 14832803997)) (node (lf 3358995) (lf 13288128539) (lf 3358995) (lf 3358995)))) (node (node (node (lf 78582687194285503361908741) (lf 3244363) (lf 1130531063107223622) (lf 78582687194285503361908741)) (node (lf 8412526037914533249156) (lf 116561319788628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1144000075715805212) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9371909865326282195008) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3277175) (lf 7969822176946659196936) (lf 15944059559947)) (node (lf 11611234443) (lf 819749693805658128) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 6641602578033813061672) (lf 14430150867) (lf 14430150867)) (node (lf 1941737) (lf 1044920334828765192) (lf 1941737) (lf 1941737))) (node (node (lf 117108257235077) (lf 783715955829489692) (lf 108861718052886) (lf 117108257235077)) (node (lf 64325255864371) (lf 711652309108768792) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603593) (lf 9371756731943835041836) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975227967) (lf 698140415546802196) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101715094446217) (lf 107214061240366) (lf 7969741127546529169444) (lf 101715094446217)) (node (lf 833265998702641304) (lf 6641539521041959993372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457348696) (lf 9371900848231422787630) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 17181925504) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 1130533264412213352) (lf 4764803079)) (node (lf 127005875364007) (lf 17046683683) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883271) (lf 7895981169550786134046) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257833) (lf 116554675683404) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3441023) (lf 9445777875628221857800) (lf 1171471)) (node (lf 1062952877763674276) (lf 11677319184) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 783718702461075496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300533) (lf 16845471756) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447000599) (lf 1144021518205829148) (lf 107763280150566) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 7895981166252251250712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564360344) (lf 11543314476) (lf 14564360344) (lf 14564360344)) (node (lf 17249067201) (lf 1130533258775068692) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 12080930868) (lf 9445705834526858215462) (lf 1269907)) (node (lf 1400987) (lf 7084324429206577840156) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 864790092823658548) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 1107975678689460260) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 1130511270958104632) (lf 548883)) (node (lf 999886538786652302) (lf 13087801408) (lf 9445831951809099235396) (lf 999886538786652302)) (node (lf 12685058205) (lf 7084369465202851627036) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 12214403126) (lf 7315693605) (lf 7315693605))) (node (node (lf 22541666230281) (lf 3178857) (lf 6051198663690790535176) (lf 22541666230281)) (node (lf 7046766629) (lf 864776894657298448) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 9371756724247253647390) (lf 5167996939) (lf 5167996939)) (node (lf 130307833233580) (lf 14362312790) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1224988445433233416) (lf 1335312) (lf 91268994875406) (lf 1224988445433233416)) (node (lf 130853629116558) (lf 589840) (lf 130853629116558) (lf 130853629116558)) (node (lf 65426915254343) (lf 1144006672785145896) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421687) (lf 1130537656284774412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782210711) (lf 11274616867) (lf 135253084520516) (lf 118209782210711)) (node (lf 828762948696850582) (lf 7084369463003828371480) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1663131) (lf 810743596881182766) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1130537656955863062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044942876092203076) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 13087014988) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 954848889352650780) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 12885491776) (lf 7986815079) (lf 7986815079))) (node (node (lf 92369178402950) (lf 3309935) (lf 6125057697579801018376) (lf 92369178402950)) (node (lf 128104447385737) (lf 1144001175226662928) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958087) (lf 116558836432926) (lf 1958087) (lf 1958087)) (node (lf 16040943791) (lf 16845438984) (lf 16040943791) (lf 16040943791))) (node (node (lf 83417800140907063963435012) (lf 83567984533528) (lf 90169885884436) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 6420169582758764707864) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 783720897994670124) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 891797947900542990) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846101) (lf 107213927055404) (lf 135255500439656) (lf 48932092846101)) (node (lf 106115288719541) (lf 1143997876692156440) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 105564793733166) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 14496784472) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 1130534361642156102) (lf 13221568645)) (node (lf 56628003266567) (lf 1335392) (lf 56628003266567) (lf 56628003266567)) (node (lf 55530505150469) (lf 7084306415907579953182) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577781959) (lf 139650862661696) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 3187075) (lf 7969876220142187741192) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 963864884028997648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 774711499985092648) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1071941932593037320) (lf 1990771) (lf 1990771))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 135249997512726) (lf 117110136348821)) (node (lf 64324987297813) (lf 9371657641756916432920) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 7896026213243641315372) (lf 48934106505241) (lf 48934106505241)) (node (lf 115457101795695841518534718) (lf 738675560972320788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 828746454143238280) (lf 107214061273134) (lf 7969822192339821985828) (lf 828746454143238280)) (node (lf 499739) (lf 7822131141761518780444) (lf 499739) (lf 499739)) (node (lf 1585337444088905816) (lf 11677728814) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3359007) (lf 882795697320525860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 1130538761970434152) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 139651063988348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 9371720695450234617886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 117654187327564) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603750411) (lf 107212852920336) (lf 90169349013516) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 12080021520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510599237829) (lf 7084369471799921393704) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724904574675183108148) (lf 1130494775330652172) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447049751) (lf 107212987531294) (lf 134151559610406) (lf 47832447049751)) (node (lf 31339772698647) (lf 9371720692151699734552) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1144008871808434220) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 10066550806) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606868) (lf 107214598111286) (lf 7969876246530466807864) (lf 10478164998020038606868)) (node (lf 1548349) (lf 774704906136551452) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 98964368588852) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 882796796832153638) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1044936279022436408) (lf 1204357)) (node (lf 417827) (lf 1144019866924638272) (lf 9076897071433748742214) (lf 417827)) (node (lf 4362592303) (lf 864776895194464284) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 963870382258569270) (lf 16443580645) (lf 16443580645))) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 6124994647185017716744) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 1144000075715018768) (lf 3825541129) (lf 3825541129)) (node (lf 42336231399437) (lf 819742001921966110) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740300103782) (lf 17046683744) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 12013707411) (lf 13087244304) (lf 118756785979406) (lf 12013707411)) (node (lf 3154485265) (lf 139646433067024) (lf 3154485265) (lf 3154485265)) (node (lf 65426780905495) (lf 963862685677174824) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 698139315632504846) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026202252887867526) (lf 1144006672784883747) (lf 134153707094086) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 100065759117336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 819750794525327406) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 16845668388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 1071964473856475204) (lf 2483101701)) (node (lf 125906229469349) (lf 13087244364) (lf 125906229469349) (lf 125906229469349)) (node (lf 17181450428) (lf 963856088607408156) (lf 17181450428) (lf 17181450428)) (node (lf 7449927751) (lf 963875879145537600) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 3195253) (lf 9002749773083725561864) (lf 2885787659)) (node (lf 1044928033423917192) (lf 92363808899088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13624729743) (lf 963857189998084126) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 1130494775062216712) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 10200834072) (lf 127553281785876) (lf 117108257235091)) (node (lf 12148170899) (lf 702645111196188696) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 95669054717996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 1044920335231418382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573028832560988168) (lf 11543273516) (lf 140753327095916) (lf 10330573028832560988168)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523603999) (lf 11677532206) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 15838961772) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 1153059506604736582) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 8322285635) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 92369580261406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 139646433067080) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 8560181037701221892104) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 1144008871808172048) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158341) (lf 774711503206318120) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1107970729612066824) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 89620667432988) (lf 101166076067876) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 7895963151853741735960) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 9371765739143089799212) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061709118619870) (lf 882790749048438804) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 972878684850667656) (lf 107214061666350) (lf 8707836070477622345764) (lf 972878684850667656)) (node (lf 94905178124558540946620442) (lf 6346436651858344083484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 139649654702126) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 972867689868099620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 1130537662727225452) (lf 9597689991)) (node (lf 2751782949) (lf 810731499300257808) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964805) (lf 783713201681711134) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 8322285644) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 107213926793232) (lf 108861046964236) (lf 96217938911371)) (node (lf 7449468971) (lf 100062001020944) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 9371765736944066543656) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615604) (lf 1130511268005314572) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615582834835) (lf 10603749406) (lf 108863999754296) (lf 100615582834835)) (node (lf 65424633159703) (lf 7822203197156533583896) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 963864884700430380) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 1130504671606538262) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 12214362166) (lf 8781623057767711047736) (lf 990878240020267148)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 954862083492184116) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 1130522264866586662) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1130534360702631992) (lf 1204359)) (node (lf 1466531) (lf 1335368) (lf 9445831962804215513176) (lf 1466531)) (node (lf 4228309023) (lf 9371810766343270563868) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 12214599734) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 101164197019656) (lf 79791760605869320014209030)) (node (lf 101716168335525) (lf 810734797835190288) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124496039062568972) (lf 864777998195752990) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503584176538450182190) (lf 698134917183275016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 756694357796782104) (lf 134149948997646) (lf 1220629)) (node (lf 4362444841) (lf 1144030862041055248) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748167) (lf 11275075624) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 16845488142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13745439023113) (lf 878297596391964716) (lf 129756868477016) (lf 13745439023113)) (node (lf 35737953558569) (lf 105563317338136) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 100067235512366) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 16845832248) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1130538759554515012) (lf 4630618117)) (node (lf 125906229436549) (lf 14228414548) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 10469769244) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1144019866924712000) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3162487) (lf 7969741112153366380552) (lf 13624254603)) (node (lf 1400875) (lf 11274616848) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 10604216350) (lf 1728595) (lf 1728595)) (node (lf 17248936169) (lf 1130511267736879112) (lf 17248936169) (lf 17248936169))) (node (node (lf 86321931657349) (lf 711654507528044572) (lf 140747421515796) (lf 86321931657349)) (node (lf 16308920467) (lf 6346391613663047041048) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 7822230229749414133804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 1130534357884059662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280507029) (lf 107213927448620) (lf 135256305746036) (lf 119307280507029)) (node (lf 101716973658265) (lf 10201563160) (lf 101716973658265) (lf 101716973658265)) (node (lf 2089183) (lf 95665833738286) (lf 2089183) (lf 2089183)) (node (lf 3490073) (lf 16846323828) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3490133) (lf 1130534362850115672) (lf 1105927)) (node (lf 100616656707719) (lf 139651063988320) (lf 100616656707719) (lf 100616656707719)) (node (lf 125357547602052) (lf 6715389548831227346974) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282128667113555558440) (lf 786504) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 85771370446980) (lf 3539325) (lf 8781623031379431981064) (lf 85771370446980)) (node (lf 90673421238057828838834188) (lf 95662612267024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327672045637) (lf 783718699239850024) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 698139315498287116) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 10469531676) (lf 134151425392676) (lf 1237015)) (node (lf 134702322458773) (lf 6420241640352802766872) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374647448) (lf 864785694777147436) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841377) (lf 972862741596012564) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 221203) (lf 98961147322420) (lf 7969822193439333613606) (lf 221203)) (node (lf 2056381) (lf 9371702679952213475356) (lf 2056381) (lf 2056381)) (node (lf 876611) (lf 864790089333997620) (lf 876611) (lf 876611)) (node (lf 3227941) (lf 1130533259848810532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 1130538762775740532) (lf 10134610055)) (node (lf 3825541159) (lf 954846689523597328) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964745) (lf 95668115193886) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478765) (lf 139646433460300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671480967) (lf 100060054863888) (lf 130851279847436) (lf 10671480967)) (node (lf 61026049810447) (lf 105557948629008) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 105564391079976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705476960436) (lf 1130522263121756172) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118208171548823) (lf 1144021518340046878) (lf 130854232637496) (lf 118208171548823)) (node (lf 101717107957911) (lf 9371729699350954491928) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 11543511084) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 1130512368188047382) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 105558217064483) (lf 9445831945212029468728) (lf 1302559)) (node (lf 4094009373) (lf 95667980976156) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 12080611380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 1130533259983028262) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 1130538757541249062) (lf 90119)) (node (lf 87421510402190) (lf 107215269396544) (lf 8560262135479863541828) (lf 87421510402190)) (node (lf 12953559213) (lf 98966515908636) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 105565330604086) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 3260771) (lf 6124958618387998687240) (lf 13356032135)) (node (lf 57727112241161) (lf 774704900767711248) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 810734799445983262) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429720636300764741676) (lf 1144030862041382996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140973581) (lf 6442999824) (lf 9445561705045130936332) (lf 1140973581)) (node (lf 96218677297294) (lf 1144019866924613648) (lf 96218677297294) (lf 96218677297294)) (node (lf 9003002018649834291348) (lf 92365419773992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798732086116386390070) (lf 1071941932861472780) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532435) (lf 92365419511843) (lf 118760409858116) (lf 118208171532435)) (node (lf 135801968418983) (lf 98966247473176) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 6715425586424339398702) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 1071941933532561430) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1130512371275055172) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 116553870311491) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 85768350040092) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 105558217130048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83572078723204) (lf 3211631) (lf 134149546344456) (lf 83572078723204)) (node (lf 128104447402121) (lf 954849988058529808) (lf 128104447402121) (lf 128104447402121)) (node (lf 1958091) (lf 10603823134) (lf 1958091) (lf 1958091)) (node (lf 2089199) (lf 1130484879457419272) (lf 2089199) (lf 2089199))) (node (node (lf 46732801155093) (lf 819738698689306648) (lf 9445561706144642564110) (lf 46732801155093)) (node (lf 1369119578441187344) (lf 17046683664) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 135804250415303) (lf 6641611587432091074604) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 1130504671069667342) (lf 1040507) (lf 1040507))) (node (node (lf 48932092846103) (lf 878307491996762156) (lf 129757942218856) (lf 48932092846103)) (node (lf 31339638497305) (lf 954846689524023320) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832795804) (lf 7822284274044454305838) (lf 14832795804) (lf 14832795804)) (node (lf 3391763) (lf 13288824902) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 1062958374113345606) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 117660831187030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 6346436652957855711262) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 12885688384) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3309943) (lf 8560117987306438590472) (lf 42333143932939)) (node (lf 15772000427) (lf 864785690750451728) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 6715389554328785485864) (lf 16309199059) (lf 16309199059)) (node (lf 2105581) (lf 1130531058946473992) (lf 2105581) (lf 2105581))) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 118757322850326) (lf 117110136316053)) (node (lf 31339638464533) (lf 711652310450946072) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 7084369473998944649260) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457138711704186634747998) (lf 1130485979774369812) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119307280490633) (lf 95662612267043) (lf 8560036937906308562980) (lf 119307280490633)) (node (lf 864792845495894168) (lf 6715326497336932417564) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12987084341976450695256) (lf 963865984212058158) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3473693) (lf 747687708499165220) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 1071984265065775208) (lf 1543626759)) (node (lf 127005338427527) (lf 17046986878) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 774706003769131038) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241449) (lf 14227767372) (lf 15638241449) (lf 15638241449))) (node (node (lf 17043571204107) (lf 3506559) (lf 78074720927756) (lf 17043571204107)) (node (lf 1062944631225090188) (lf 95665833492496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771155) (lf 9371729708147047514152) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 738675560435449868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 878296495940796446) (lf 118758396592166) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 774702705234247704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 94566322077740) (lf 778333) (lf 778333)) (node (lf 17249059008) (lf 1071941933398343700) (lf 17249059008) (lf 17249059008))) (node (node (lf 1269899) (lf 12080144436) (lf 9003056034351061729318) (lf 1269899)) (node (lf 2056363) (lf 774704902915325980) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 9371810779537410097204) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 1130538757407031332) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 891813891691561016) (lf 77978150488493595035746308)) (node (lf 303139) (lf 105561438289955) (lf 8560262136579375169606) (lf 303139)) (node (lf 12684992669) (lf 819740900531290140) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 100062001201206) (lf 7852564549) (lf 7852564549))) (node (node (lf 40133852274697) (lf 3211625) (lf 6124985639985762959368) (lf 40133852274697)) (node (lf 31338833158153) (lf 85766739034128) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328511995280900106) (lf 819741998432305182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 139652339056726) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 548880) (lf 101164599672846) (lf 1543675923)) (node (lf 1071952929991475342) (lf 116553870311440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 963862685006004264) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323415) (lf 1107970729880502284) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6715326495144419672198) (lf 11275624488) (lf 140750642741316) (lf 6715326495144419672198)) (node (lf 1107986675685277862) (lf 819738700165857304) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956932425629850) (lf 98967723868206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 1130538756467507222) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1130531062973005892) (lf 1089541)) (node (lf 95119098552453) (lf 622659) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953551032) (lf 116558702215196) (lf 12953551032) (lf 12953551032)) (node (lf 7047274567) (lf 105561438355520) (lf 7047274567) (lf 7047274567))) (node (node (lf 92369178402948) (lf 3342703) (lf 6789140484234552836104) (lf 92369178402948)) (node (lf 128105521160329) (lf 774711497837576208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630351) (lf 9371900839435329765406) (lf 1630351) (lf 1630351)) (node (lf 17114718439) (lf 738675560167014408) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 954846689523949592) (lf 101165002326036) (lf 83418980840614172431630340)) (node (lf 7717969971) (lf 6641530511643681980440) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 783720898263105580) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 1130512367651176462) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846089) (lf 94564442988588) (lf 140753058660456) (lf 48932092846089)) (node (lf 101717107974313) (lf 954846690329395224) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 864786794288775214) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 16846094424) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1130537660177088582) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 786499) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904130) (lf 756691603649003550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 1144019866925105216) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 3219847) (lf 8560172030501967134728) (lf 42333143932933)) (node (lf 1417261) (lf 94564442800144) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 7895981175048344272936) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 1130534357481406472) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 107212853280796) (lf 140747555733526) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 6420223625954293252120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 819749696624312364) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358953199) (lf 747682760227078164) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972861642219094152) (lf 954858784151683107) (lf 8560118002699601379364) (lf 972861642219094152)) (node (lf 1007677) (lf 86871887822876) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 95665833902126) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1130511269615927332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 1153059508886437992) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 702645106632753168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 6641611579735509680158) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 14362001484) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603750407) (lf 107213658325008) (lf 91268860657676) (lf 25840603750407)) (node (lf 1433647) (lf 98964368424976) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 819747495990444072) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706483601589) (lf 828747552983023628) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84022336846697872777953286) (lf 954849988058832926) (lf 135251071254566) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 6641611576436974796824) (lf 65424767508519) (lf 65424767508519)) (node (lf 679963) (lf 116559775957036) (lf 679963) (lf 679963)) (node (lf 3219847) (lf 16845553686) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606860) (lf 954863182198366262) (lf 9445615772429915291704) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 9371720694350722990108) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1144013269854912564) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1130511269750145062) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1130531062167699512) (lf 1335429)) (node (lf 1351843) (lf 1144021520621748288) (lf 8781713147352444665944) (lf 1351843)) (node (lf 4362592287) (lf 864776896805077020) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 117659958689846) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 7305586267904576503816) (lf 79791760533807327459983364)) (node (lf 7046897705) (lf 756691601501437968) (lf 7046897705) (lf 7046897705)) (node (lf 59928551710733) (lf 864777994974527518) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648378493627318318) (lf 17046683772) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013723795) (lf 139646432993296) (lf 127552879132686) (lf 12013723795)) (node (lf 4362461225) (lf 116554675683344) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151174) (lf 117659019165736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280365782) (lf 698140415144149006) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7896026205551489900678) (lf 783720896249823267) (lf 135253218738246) (lf 7896026205551489900678)) (node (lf 1515577) (lf 819738703387082776) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 7822239238048180518958) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 11141341222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 1130534361507938372) (lf 4630585349)) (node (lf 125905424130181) (lf 139646433067075) (lf 125905424130181) (lf 125905424130181)) (node (lf 17181450424) (lf 117658213859356) (lf 17181450424) (lf 17181450424)) (node (lf 7449927719) (lf 105559559340096) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3228021) (lf 9445471630853560107016) (lf 5033287691)) (node (lf 8560118005452542083208) (lf 92364077334544) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14966907023) (lf 9371909846634584522782) (lf 14966907023) (lf 14966907023)) (node (lf 16040960233) (lf 828747552714588168) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516339626131) (lf 10201096216) (lf 129752305074196) (lf 99516339626131)) (node (lf 16308936883) (lf 85772107743256) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 783720901484331052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 1130531059349127182) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330573028832560971784) (lf 13087637548) (lf 134156391448686) (lf 10330573028832560971784)) (node (lf 101717107875993) (lf 9371909843336049639448) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827031) (lf 1144009971320029230) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 16846258284) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 1044953871208480856) (lf 13221666949)) (node (lf 100617059377319) (lf 13087244384) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377182341) (lf 9371702681051725103134) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 14227767368) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293049483) (lf 3441021) (lf 9445624753240890982408) (lf 95118293049483)) (node (lf 7315234853) (lf 819750793317302288) (lf 7315234853) (lf 7315234853)) (node (lf 64327403610181) (lf 6715398561528040243240) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1130538755527983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 107212853477404) (lf 118758262374436) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 756688306724732952) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 864785691555921964) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153061709118554334) (lf 1130511268542185492) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 972878684850651272) (lf 1144009973803499566) (lf 8781623046772594769956) (lf 972878684850651272)) (node (lf 1548467) (lf 756690504137375772) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1144009971320455214) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 1130522264732368932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 1130537662861443182) (lf 10134560903)) (node (lf 31338833174565) (lf 819738698689216528) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 7822203200455068467230) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 139646433230924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 95668450738192) (lf 118756651761676) (lf 10671480971)) (node (lf 3154436111) (lf 12214255632) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 864783492264230952) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416484532) (lf 891797947766325260) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118207768879251) (lf 13087522846) (lf 118759604551736) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 7895990173451506008088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 117659287601196) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 882790749182656534) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 13087719478) (lf 9002983986652628320312) (lf 990895282651873428)) (node (lf 4094074925) (lf 7822203199355556839452) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 963869282746941492) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 1044926383417786406) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1130537659237564472) (lf 1335431)) (node (lf 1351717) (lf 589891) (lf 9445831971600308535400) (lf 1351717)) (node (lf 8523341879) (lf 954848888547246108) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1144014369366736950) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 107761266884616) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 819741997224149008) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601153036) (lf 9371810767442782191646) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958123) (lf 1130480481410842632) (lf 1958123) (lf 1958123))) (node (node (lf 15944596496403) (lf 878294296514854936) (lf 135249460641806) (lf 15944596496403)) (node (lf 3020234769) (lf 14362001424) (lf 3020234769) (lf 3020234769)) (node (lf 135804250415315) (lf 92367299018792) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050110474928310) (lf 738675560569667598) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 31337759301653) (lf 810742501865848876) (lf 130856380121176) (lf 31337759301653)) (node (lf 35737953558553) (lf 864774699660869656) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369933) (lf 819750798014988334) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 13153894427) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1153059506470518852) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 14227767363) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1144000075715575836) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 116561118134336) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3211639) (lf 8560036922513145774088) (lf 11476787339)) (node (lf 3154485291) (lf 92367298560016) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 139648580960286) (lf 5839167571) (lf 5839167571)) (node (lf 1958121) (lf 891797947497889800) (lf 1958121) (lf 1958121))) (node (node (lf 99516339658901) (lf 756694358065217564) (lf 9002983966861419020308) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 6420178589958019465240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 7896017206044386557996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 1130537656418992142) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 864786796906020910) (lf 140753863966836) (lf 101715094462601)) (node (lf 106115288604825) (lf 139648178307096) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826975) (lf 1144009971320061998) (lf 1826975) (lf 1826975)) (node (lf 3522841) (lf 16510050422) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1130537661385048152) (lf 1006706695)) (node (lf 127005875314855) (lf 1335420) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 7084324430306089467934) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 1015880) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 94567463469188) (lf 3359103) (lf 9002983960264349253640) (lf 94567463469188)) (node (lf 95119232770189) (lf 954858784151683088) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 7895990182247599030312) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 1130484879725854732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 30238247673875) (lf 13087506460) (lf 135250937036836) (lf 30238247673875)) (node (lf 6936804533563976614036) (lf 6641602569237720039448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374647448) (lf 9371810775139363586092) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841345) (lf 1130522263658627092) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 221195) (lf 98962489499700) (lf 8560118003799113007142) (lf 221195)) (node (lf 1466539) (lf 6420241642551826022428) (lf 1466539) (lf 1466539)) (node (lf 942147) (lf 864790089602433076) (lf 942147) (lf 942147)) (node (lf 3260709) (lf 1071946881670430756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1153059509825962102) (lf 11208351879)) (node (lf 2751782921) (lf 10200743952) (lf 2751782921) (lf 2751782921)) (node (lf 57729259986953) (lf 783713204902936606) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429645) (lf 117661971955796) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222791) (lf 105564055535632) (lf 134149814779916) (lf 11745222791)) (node (lf 61026049777679) (lf 105558217064464) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117540287063797563540) (lf 864783495753891880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1044920335097200652) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 774711505823563816) (lf 134152767569976) (lf 100615582834823)) (node (lf 135802102669491) (lf 7084360455804573614104) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1144008871808598060) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 1130522263792844822) (lf 3449251) (lf 3449251))) (node (node (lf 10551816850382935736334) (lf 105558217089088) (lf 9445840952411284226104) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 783712105391308828) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 139650057355316) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 1071947981182058534) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 1153059504457252902) (lf 548871)) (node (lf 122056462254230) (lf 12886237248) (lf 8781623064364780814404) (lf 122056462254230)) (node (lf 12953559197) (lf 810733703155580956) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 864791192335286326) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122313) (lf 3309923) (lf 8559928836122088685576) (lf 1122313)) (node (lf 3825541157) (lf 783712100156669968) (lf 3825541157) (lf 3825541157)) (node (lf 12101460469257547055112) (lf 98966650126366) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 14362083414) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973577) (lf 13087014928) (lf 81373390077966) (lf 1140973577)) (node (lf 130853629149350) (lf 116553870278672) (lf 130853629149350) (lf 130853629149350)) (node (lf 1761367) (lf 11274879016) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1130534357749841932) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615985488007) (lf 92369916264488) (lf 127556503011396) (lf 100615985488007)) (node (lf 135801968418967) (lf 810731504132325400) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 7084360467899201519662) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 1130534358420930582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3178821) (lf 972885282054144068) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 10939531340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8657575993) (lf 10469605404) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 954868679756546112) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 3244399) (lf 135249057988616) (lf 92368171745412)) (node (lf 101716168319113) (lf 10603446288) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663119) (lf 86869740716062) (lf 1663119) (lf 1663119)) (node (lf 17114718383) (lf 1130485978969063432) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 819738699561877528) (lf 9445705821332718682126) (lf 29139004465157)) (node (lf 1369129474180055056) (lf 139646433460240) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 119311441649815) (lf 6715398563727063498796) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007723) (lf 882790748645785614) (lf 1007723) (lf 1007723))) (node (node (lf 31337759285257) (lf 94563100622883) (lf 130857453863016) (lf 31337759285257)) (node (lf 35737953443865) (lf 10201169944) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 7896071250339426730030) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 16845946950) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 1130533262130511942) (lf 10000343173)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 6420223629252828135454) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1144019866924875840) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3342711) (lf 9445561702846107680776) (lf 24740957921293)) (node (lf 11745452171) (lf 94562832187408) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 7084324435803647606824) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 1062934733338279944) (lf 2105577) (lf 2105577))) (node (node (lf 99516339626117) (lf 810733698323603484) (lf 127553416003606) (lf 99516339626117)) (node (lf 64325255864357) (lf 86871619387416) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 819749695013699628) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138711704186634616894) (lf 9932333076) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007061) (lf 95668450983982) (lf 9002758795676143108132) (lf 119309428007061)) (node (lf 864792845361676440) (lf 7084261378811794538524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585337444088922204) (lf 117659421818926) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490077) (lf 1130494776941264932) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 1130534363923857512) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 17046683715) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 94568603549726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542568) (lf 116556554731596) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 17043571204103) (lf 83567380201488) (lf 81373255860236) (lf 17043571204103)) (node (lf 1062952877763674252) (lf 1144009971319816208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530389) (lf 810740296735686696) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936101522781798484) (lf 1130493675819008012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 47830836371475) (lf 810734798842003486) (lf 127554489745446) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 94568200896536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 963864884029259820) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 1130537656821645332) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 13087703092) (lf 9445777892120896274470) (lf 1286173)) (node (lf 2056347) (lf 7895981168451274506268) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 954862082686779444) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 1153011674963247140) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1130512370469748792) (lf 1106053)) (node (lf 319523) (lf 105561438314560) (lf 8707836089169320017990) (lf 319523)) (node (lf 864795044384964764) (lf 100066027552796) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852564517) (lf 12214435894) (lf 7852564517) (lf 7852564517))) (node (node (lf 40134926016521) (lf 3228009) (lf 6789068426640514777096) (lf 40134926016521)) (node (lf 57728185999397) (lf 10469212176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925323) (lf 819742000042917918) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 1144031961553010774) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 82814444134824463330082835) (lf 1597456) (lf 107761669537806) (lf 82814444134824463330082835)) (node (lf 3154485289) (lf 622608) (lf 3154485289) (lf 3154485289)) (node (lf 65426915254295) (lf 92365419806760) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 1130538755796418572) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7895918115861830975622) (lf 13087604776) (lf 118760544075846) (lf 7895918115861830975622)) (node (lf 1107986675685277846) (lf 7896026202248525037592) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 810743598760230958) (lf 1810525) (lf 1810525)) (node (lf 3358987) (lf 1153059503383511062) (lf 3358987) (lf 3358987)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1062957274601717828) (lf 872488965)) (node (lf 125905692598437) (lf 1597516) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 954848891231698972) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 1144019866924679232) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3482023) (lf 7969732104954111623176) (lf 1138699)) (node (lf 828755251310133384) (lf 783718697226534928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1826959) (lf 963857188119035934) (lf 1826959) (lf 1826959)) (node (lf 140203773452463) (lf 1130493675550572552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657363) (lf 89620398997528) (lf 107762072190996) (lf 86321931657363)) (node (lf 92487031301390908245950482) (lf 7084252369413516525592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 7822203208151649861676) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889558125) (lf 972862741193359374) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428896601853558792) (lf 11543085091) (lf 134156257230956) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 116558433779736) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604055) (lf 9371810776238875213870) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 15570526312) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1107994370387132486) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 1597536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 7895963155152276619294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 622664) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3375485) (lf 9445615746041636225032) (lf 42334217805837)) (node (lf 3020251173) (lf 11543085072) (lf 3020251173) (lf 3020251173)) (node (lf 8929188018558074372242) (lf 774711501327269928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1098963530357309448) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 85767007526940) (lf 7305658333195195957270) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 756688305114120216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 100067101294636) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106334) (lf 1130494775867523092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667668) (lf 11678277678) (lf 9445561718239270469668) (lf 972878684850667668)) (node (lf 516123) (lf 711654511353249820) (lf 516123) (lf 516123)) (node (lf 827459) (lf 1144009971320225838) (lf 827459) (lf 827459)) (node (lf 3440927) (lf 891802896575283236) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1071986464089030764) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 711652306021711888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 6715398556030482104350) (lf 14430036103) (lf 14430036103)) (node (lf 109412288176133265261412394) (lf 117656066375756) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81604190059559036492267526) (lf 94560953065488) (lf 101164465455116) (lf 81604190059559036492267526)) (node (lf 3154468903) (lf 1144013269854748688) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 819747497601056808) (lf 121510599237781) (lf 121510599237781)) (node (lf 134705544077493) (lf 1130504670935449612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84023517546404981246148614) (lf 86867861594142) (lf 140748629475366) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7084333434206809341976) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 954857687324721196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260675) (lf 738675561106538518) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 100066497658934) (lf 9445624779629170049080) (lf 121506572181645)) (node (lf 4362575917) (lf 6641611578635998052380) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 12080218164) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 891803996086911014) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1130533261190987832) (lf 1597573)) (node (lf 1368227) (lf 116553870278723) (lf 9445795934007196483672) (lf 1368227)) (node (lf 8523358271) (lf 105563585773596) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 963870384137617462) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605864921497911300) (lf 3506539) (lf 90169080578056) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 774706000279355408) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 864777996316704798) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740300103726) (lf 137997836312584) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 14161207443) (lf 878287699444989976) (lf 129751902421006) (lf 14161207443)) (node (lf 3154452497) (lf 14227767312) (lf 3154452497) (lf 3154452497)) (node (lf 103366625961301253300994070) (lf 963862687556223016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144050111280365750) (lf 1130485979371716622) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 140750776959046) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 864774696439644184) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 7896026214343152943150) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 16845684774) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1130537660042870852) (lf 1409392645)) (node (lf 99517413499013) (lf 116554675683395) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 963856090486456348) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 12885524544) (lf 7986798663) (lf 7986798663))) (node (node (lf 80396297311661228071944203) (lf 3277173) (lf 6789149491433807593480) (lf 80396297311661228071944203)) (node (lf 1044936279962468488) (lf 963862685005709328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040648847) (lf 10603986974) (lf 16040648847) (lf 16040648847)) (node (lf 17248936173) (lf 1130504670667014152) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108525670547) (lf 13087473688) (lf 134150351650836) (lf 117108525670547)) (node (lf 12282388627) (lf 702645113075236888) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 6715425585324827770924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 1062934733740933134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 94566321848355) (lf 135255903092846) (lf 84122774184073)) (node (lf 106115288703145) (lf 10201333784) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587351) (lf 954858784151928878) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 15973179502) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 1130531064315183192) (lf 13221798021)) (node (lf 96218610196615) (lf 139648916504672) (lf 96218610196615) (lf 96218610196615)) (node (lf 125358554259650) (lf 6420241643651337650206) (lf 125358554259650) (lf 125358554259650)) (node (lf 1621353597059760200) (lf 1144030862041055304) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049477) (lf 3473789) (lf 8560262102494514708488) (lf 95118293049477)) (node (lf 7315234829) (lf 864786790262095888) (lf 7315234829) (lf 7315234829)) (node (lf 48933972254741) (lf 7084333443002902364200) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 1153059502443986952) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957683957892) (lf 10469269532) (lf 127554355527716) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 92369177608216) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 864785692898099244) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148555360443678942) (lf 891797948303196180) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 237595) (lf 864790088998453300) (lf 9003056033251550101540) (lf 237595)) (node (lf 1548459) (lf 756690505747988508) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 100067638165556) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 1044925283906158628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1130538762373087342) (lf 11208302727)) (node (lf 22542605918217) (lf 864774695634010128) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 7895990176750040891422) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1015884) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 98960543219728) (lf 127552744914956) (lf 11745222795)) (node (lf 7449468967) (lf 100063880069136) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 864783492532666408) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 1130512367516958732) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301511) (lf 86869740642334) (lf 127555697705016) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 95667712540696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 963864886579478572) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1130511268676403222) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 105557948653632) (lf 9445777902016500924472) (lf 990895282651873420)) (node (lf 4094074909) (lf 7895990175650529263644) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 117659824472116) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 1130531060959739942) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1130538758749208632) (lf 1597575)) (node (lf 55528894275589) (lf 1597512) (lf 9076897093423981297774) (lf 55528894275589)) (node (lf 4228243487) (lf 10469572636) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 12214829110) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325703) (lf 3309933) (lf 108860778528776) (lf 92919001325703)) (node (lf 128104447402149) (lf 864777994168942608) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939107644646129676) (lf 10603790366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 698136016694919176) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 774708756306296856) (lf 140747018862606) (lf 29139004465171)) (node (lf 4362444817) (lf 786448) (lf 4362444817) (lf 4362444817)) (node (lf 119311441748119) (lf 1144006672785342504) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 1130493675953225742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48929945346069) (lf 810742495423397932) (lf 134154915053656) (lf 48929945346069)) (node (lf 31339772715033) (lf 9371810764144247308312) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241755165) (lf 9371765740242601426990) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 13154607172) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1130522267014070342) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 14228676692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 10469998620) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 954868682440998976) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3228023) (lf 9002758780282980319240) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 783720896249823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718232147) (lf 1144001175227432990) (lf 7718232147) (lf 7718232147)) (node (lf 2105583) (lf 1130512367248523272) (lf 2105583) (lf 2105583))) (node (node (lf 117108525703317) (lf 774708756574732316) (lf 101165136543766) (lf 117108525703317)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 98967589650476) (lf 1777753) (lf 1777753)) (node (lf 70927023792239) (lf 1130538755930636302) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119307280507017) (lf 878307492130979886) (lf 140753998184566) (lf 119307280507017)) (node (lf 864792845495992488) (lf 1143997876692549656) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587295) (lf 116559910174766) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 16846340214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1130538760896692312) (lf 1543577607)) (node (lf 127004935774343) (lf 1015875) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276495052932) (lf 774706002158518302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059530792) (lf 17046683720) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 94568470126730) (lf 3383707) (lf 9445705818034183798792) (lf 94568470126730)) (node (lf 130303739076749) (lf 963865983540641808) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 783718700582027304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 698140415009931276) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650343447) (lf 85770229014556) (lf 140748495257636) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 7084324427007554584600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 94563100852268) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023611969) (lf 1044920335634071572) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1286299) (lf 107214464090164) (lf 9445561719338782097446) (lf 1286299)) (node (lf 1466523) (lf 6641602571436743295004) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 864790090944610356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1130534359360454692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 76974940848136) (lf 13355835527)) (node (lf 7046766631) (lf 83571205406736) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745221) (lf 9371729702649489375262) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 14227865684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 105557613084688) (lf 135249326424076) (lf 11745353871)) (node (lf 96218744414351) (lf 105559559241744) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 9371810772940340330536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 1130531059214909452) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118207768879239) (lf 878296496611885096) (lf 135252279214136) (lf 118207768879239)) (node (lf 101717107859607) (lf 810731500642664472) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 11543740460) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 1044920335768289302) (lf 3514795) (lf 3514795))) (node (node (lf 10551960965571011592206) (lf 954868679756505152) (lf 7969885260326791331908) (lf 10551960965571011592206)) (node (lf 8389107741) (lf 9371729701549977747484) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 864791189114060854) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 1130534359494672422) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p37456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ea9c6c5572717130c29b53898d9e187c2fd538789ae1142986c61f09e24c32923c43f248d4e161b987e8912b206c44a8658a70718dc2898468a7034d7c031889301321e2e437878aa6ff06fc03a80a8a6fb192c03c8470a6f701149a353798c26199a97dc20d25f54dde37883350de91fa610787e8a6eb064c00980a4a6e71f9c3cec8c10f394dc6009800f03191fa6317806b04a51ebe0b787e911521eba1b3c2ad01550d8e1b383d506c54dbe0ec87250b56108c3a3923704014a4e0429292a6db05ec2dc8536a6d704fc2d184fea6d316ec352874ea6cf0fcc1f683ef1a8106560ca912d035245d20cac1a7035a44c20c8c195003606429b2c3a126c14d8e9b1936522ae0a348bb536585220a648a95363a146426c1479096a6c32e141d38de0a25344a48989175033a4512894d361225a069489453618356067c89f46fb8222053a37ac6fb0bca1bd23f9c8af0fe54d7e316865ca6bb188c12244e989d216329adc6cf0de54d6607a802a86fb0df41f453578222063a9aac81b11294d4e317806f0cba4d463b4888a844b083401c82d904494d3e0888154a69b052c1b0534b817204029a4c5b50b194d1e05c80dc8e3b1ca43b247198e3217b438e411783c2045c2c65341826e4d029a2c21704df193413748e386ee238c404c8c910114d0e322874d0e2d117e21f861f08be168c27c9224a683168c912533f85c60bac16180daa67b1c5c38a83890a694cee1c1853483ef077c0fb53398172036a99bc1e503be036a262c4c50db122ce46688b2a66b0864161802aa627018c9895333a4660ef40a7533186da094a3b4c7691066119a997c01d0bf54cb631d84678872119a995c43900de11a245bc8a9116d4ca619883e8a64f0f641f182e0a64b085c32485faa647094c990d2430f094c7e150864900ee09aa98ec0970fb31f6498dc8cd0f0d4c6644787f991821fe298bc65b04a24c56921888a8feb232c3fa53138872119c04b883311961e12988c2c106094c3e26f88d510b3232442c530d887e4c2e025845c91a317ec39586d30b191dee468877b10e61712984c3f10851113e21b844ea60f1f5c982c8cb10654c0e981916704e6455a981c28b04fe4542980c36d19d94bfe10682248e6b1c8c39a52fd80ea029297dc3450c0a00f411352f98c0611fc32e52f7841e01ac1b58251101b0ea43f188cb10194bd616080bd02014bce088815081c316fc3aa40df81be004407052f18e5216dc3888752a5df076420d815f0401159e1fe867f0e71128643c887b1041081e0f082068937126c2b384a082b31df43e7415382a6004c0ac40ad842a01243108357054e090a055c0ad001e02aa3b6c05508b11dae006876d0ed54bb62e3874925d7237443847b991921ee2974c21706fe0a8c13652e78c52197a972c60504494b0e22092c2a5c7149423852e18c8609b296fc0bd05fe0402433c0070002219a96ec33907d14b6e220864108e14b66198838ca5af01540aa480fa58e203a96ad229184e032c5f452d38222064a3abc7290ead20464548810a5a310fc22f48b9887e085402b802a91474b3432e47739196228a296c773117112a625184a90a5a1632967cf3b1e721632966d2c711194b2e311805708b54b26437882ea58f23343ec52c58d9e1c6a961c52708e11f8626b8ba08227044c1f447778eee1f8205fc1e5017d219e301865d250a1142430c8a910cd1f2e43087caa58308b401552bf895a12ac18447818faa171c3c0887ca57b0f5c18452aba5561f2a95dc68d06114ae6394826f0c9219343ab52b78c9a09b295ac21704dd4ace08a818ca56304440c652af81fe0c22956c40d03e94aae46f8870a553052409b802a828704cc0a1802aa54f0b0418441f58b4607d2952c7090e1a17ea951d28f0b8d4a861de9276a53f16f40f080ff04114a7639485bb0d661d5294dc2170c9e09ba94cc407086520ae415879591821e52946c1df25194a5e096882d0f5322a43d4489d9182227294ac8cd10514a4e327826c90bb237c42e52918f8221ca947d23d10e5218646f88ce8efb1df4430528d880e07da945c82f10de1f7a944c40524dd4a1e40088c90f851d463948750a50b20a4466888ca507105c2108da0a5030b04183527f8bc21c5a93ec77f11b149ee060867724dd49e63228716a4ef10142165275877a10b2939c3b924610e4e1c983dd061949c610c821b07d149be16082e6a4db0f5c183524d8e464932929d253085149ae40f87c191a61f02934c22b08120b82933c3f307de3592932c0f90411045e08b8206a4c7110c222858ca4c312f428c525f82361b6c27f525d8662496292dc3f307e2308292cc2c108120fa292bc1d70b4207aa92ac11b0361494e91e881ea4a3102c927c13d2449364e20984111b2549362d08736a49705140ea524983c205e410352478c3e1172922c7d72487232c3f148238f02208a43fc76910fe177a920c111005548fe0f08208a47b234c468523b903a48e646f87caa46f23943e9c87b0fa5237646f88dca46b03041735233876e48c6201842ca45f1024171522d8bbe222c465887ea457237446f881c8eff1dfc3e35229a45235a40648acea453031c0678b0e83eb077c09f81f4a44f17cc2f581e1040e05ec0bc871aa44b077c0fa45cb83ae165c1f881ea8b9307642d68415040115962e585650b91488e33a83e30b19) (ReplayFast.packedGroup 6 0x1132229c43708a508060ec820083ff07640ff424d841e0932234c43908d109461078250849f083c127474b8e4a1d2a3a3c7250e8d1d1639287448e6f1c8c39b446b887211aa39cc7230e711d263928748904b11fc9c347d5904a1f523e4c8250f911ef641287bc8f4320943d0476f90f61dba422c87b10f1210e43d885a903721ec42747bb90f61eea3c1c81b0f051dd640d87748f1b206c3c6479190de1e423b8c86f0ee120ee437883a8f6321bc3d8479790de1e5a420c8af109920fe457883e8f3f22bc3cf4801919220023d2c8d30f491e3e469878e8ef3234c3bc404391a6010a40cc8d310911fbe46f87ee821f237c08740b791be02da038c8df00e1201646f8804880322a420048179152230a246c8c109190afe46682be8f2723343c944c1919613023d1c8cb0f450cbe465832e8ecf232c3b3466f912e19ba2efc8890bbd205644385de8ffb22142ef47f19106177a2b7c86d0add1fbe434856e8f4b21ac2b744c190a61302246c84309191e8e420848c8f2321142464401903210021e9c81707a51e3e40a83d2865f1ff419742bf8fde0afa3c1c7f1057d043e3d1810e8ef31e9408740b78f1e02da3b7c791016d01c63c1807080871de4021400d8ede00323b3c76700191dc63b8800c8eeb1dd4006482983be20a29dec06927790d9e0e48366a74f01bc9d3537d88824df29dcc47b27714d7610a935ca63f085c98f44c58e561312112c60b04494da63949368a65b01bc99652fb851e4bea3b6c43f0ed94b0e04192c2a5bf01f496f411983c6046236cc72b0db10b2e10c82ca8e9f1ca43a747538e521d4a3aac7290ea909ae10b826a84d3085c13441f183be07c20f9c1df03e507e60ef81f8848b08541224243842a090a11fc215047d090610a824084cf085c1334459887e116233ac72d0ce911c62208470867b086c19e44cf888a133a11ec2150479082e0f0820a840b0784102524d87fe493222dc43f08b5115e21f8456a56f020495b542f8b764fca463c64b118d4ba604092e881c31ca4070529b810a4a6a965c43f2595506e1ee838ca62b05c401542eb88fe506a129c62f041e4c5412942e585ca0f5c175542d8096110430f845aa8570c646d95387807e4e1a98bc27f262d50a6220852526f9509e30d93d28f8f1f1c1e9887b102d509619f8154a84701dc15093b08fdb206c3f65421852a196a9eac28327a9507e1bc83e8a62f083c17b9316a83b18b49a8541b807e4be49429386a7330a0c9cc54198506027498ad3150cb94ade10b8389256d505e2c1853ca82b0e041e25413842e0e043268268a763085c9d8541190e6215e4698856a70f10dc3019386a7ff10e49ff540f8c9a0e0496244e989ee13a2a06c20f05fa0942228c43708a1502e300865ca813083c12953d5841e18bc9ea54078206025a137c081042e0e2413754058c5a119a949c2172525500e01881a90131500607b802aa7ff14342345391841e4e42949c37f25254ff631793a0a7f7180c314865aa7f3042404b53f78c024d7a37bc6cf0c3e1bda9d8c64d27614d563c693550cb54fd69aa878ca7e71acc3ab53e983864fa29f1d32101254f0e3f685df10362222976c0832785139e273858c896b12d42c648c78882020c298847091031a542ef88a5119a220234dc20f0c6a0bf4334825327c61a6a45ec5ab25d91ece2a68bae801318c43348707117a231c466881b11021ecc2ef800902dd226e466889aa7e3183426e86ea8f33232c3cc48a79182229a9f7c2d70c12125c9e653ed8fc60c923d7c3730a261ebc9d353e78c7601bc10782f727cd0c9e1078326a7d707149f4c04701514f9e334825127cb1a549f1c7ed103622b222ec61508b94f861a48b8488bb13cc22e481391be204c1e953df8ec610ca104c52903221c642df8208a743083c13e93a0a6634cc49de4465887211929eec36b274d4f6e0e28865808e0292419c833119621942aa539f80de4e7c9d353d9842e4a4a970c1b70151141610b92e08a0314042b98504a7a301bc9e8539fa73e1fb2998c0f10f3a20da414c5a303e51fd641488cd00de4cc2193c251064e1f8e3fa87e2a61718ec037930aa7af190c15293b48f57232c3d553d586d6094a9e9c43f00a2116a417c36f107620bc38353d1a73a4e5404ec20f01394f3e17b8ce4a79b19a434253cb86b2054a9e4c6d507d14f1e2838718a78b04340b753c38c824b0a1bdc37b07d14f0621c837327064e9c9cad39510754b8e220863f25c54efe3198694a77b18cc23353bb80c6119a9dcc06327390e161c283e8a76f233444085de905f21bc462426d842e09b2296c52d105d22ee38388b1119622ea9dac6150ccd4ece3978e948def13e41ac86f6a66320d4996409d8c724cc204dc09b000202729d8c38104d94ebe21b803508a14b4e0dc92d2a75b1cfc691445d887e11729d5c7c10f994c6e98d8828a75300d49c7445d80aa11729d3c20f0c76094a974c64325d14e962b7886b11a64e8e43985c2a647083c0d0836b2646026a9d0c2f504a14e7e40d883d26594e7621c86370a1611a29cdc5bf040d225644a87eca7330dac1a4880d0fd14c2e98587eca72b21bc3f5476990764e5432b45238ed2209a28fc5230a3e16329cbd3930cb94e564378892a7274c14445539185ee09429c7c4370c1a1354228530b903620f4233453b88824c2a29cc5390af6)) (q (ReplayFast.packedGroup 6 0x954185559384b60e42ac8c13d06c5563e2da846f09715636359830aab1704fc4145535881654d22b3c5930ef6159aac4c2550721561e3538754ab0b37a41cb8e0aab0704fc27e558184aa55fea0d8306aafb0124330557b8c9a09a2abcc0c103e10d3e372834eaaef04bcabac4cb023155ce20183b9086155c603e8266aadf231c460838caac7558c46a556d884616cc3a4556b8b6e1d52ab4c491017d54d609e81f0a577046ca9a484386fe02049584807880610c2401c0e325751ffe3c7880706e915b612a830689c70d3c3ff88031026210c2b684e2aacf19fc2ce873aaacb16742b3556390b2138aab0c2610715557e37a921aaabb1c2c387955b8d121a1c2fd5559882e1d1aaabc3f90dca1cdaaaac3b10859554e1988360aaa3186c968554f84b60e2aaa6c8090f9d552e30f845aaa93192413455478d4e0c1c03e8308aa8b23743a455438d520c1aaa0c4c7023154fe1ff85a10cee1ce2a9ec13d06c154ee115835eaa7310142195537898614d2a9ac6db06c154ce0a28360aa6301f4015552f813e0ae2a96c46f02fe14e2a95c2a72a2d54a62118747246e080aa93c12103d554961b2952387ba0b8aa90c14b2449547e42c84deaa3b13942c6551b8e061d1aa8cd51909311ede3db81aeaa3321043e25517809202a2a8ac8d7108212723dbc7c10f6d544e02a9316aa230eac918514f80a608f285cc15b0dfa0e3a84ac25506091f463cf87d0a127453c84a806f00da424a84ad14f217201ac84a514f80be0184031914eaa1f1844a555507850e541aa86c0490481542e34b8347101d542602e81070125541e020869725164e3aa82c04d02ae077c0f7858ca48301ec92055038c760942a80d4ab02124c72a30c07d28c153fe0198109263a537aa7ec5b9040d53ee0d694f98212026aa1bc4dd286d50d62838369286953de31193d2919b01f446654f58c5e1972a79c0310902521aa78c04f048153be1a28220a9db0a24307834b01261f6411354c180a65302a12c611284953ae2dc923ea9d30a7c12154e781020dfc13654e580a618841ad8242a9c7217c28a54e180a21162a6fc6052955533e31194cea9bb1e2ca4654db903e10a2a6cc62d08fa00cc30294cca9af00d404c54d58c0a18a445194aaa80f00bc02e9406a9a704441aa8154a9a3149c46054cf80ae4b42a66d355012d532e25185218a42146c2c65471a8e2089aa64c2fd28d1531e16e83e8a98b13cc3b654c38c2a4f4a27cc05509f1520630794aa896b0a7ca4044b3896612d29c8c63527215306154861710d70d5412146998c6a21aa34bc3472981174634b85d10d3153063078226a97f0d14673480f901e0ea2a38d471025952f631a8250a9774c8412854b98c2e199aa5bc6430ccd52d60409480a967193c13554b180ee02a2a57c1bf25f952b603394a0a95700e416992fea95300fc1a28226a94f0124155937ea94b141c23554a380d60daca0454a181620414911549f8c42090aa4ec331071d4c6619293190b99526e2b88536a933102493754978c2e52563208666a92705d408c54918556012403b9480a91f185c120548d912617329a4c4c32691522e0208611290e0d144188777044d5226037863b2721521e26b8450a90b0a2c23f9482864f019c17a862f064d520e30892ff25161142a40c6430c2e51fe136826b04864974120547d8c46090aa3dc623048151e69ff850d106551de03a81bd014551d697d8605114551ce2de8206a8e31ea43ee546f8096029aa36c6050cb951ae3179380a84b0104228822709a25092a34c62f050a0942a33c80706ed519658e8b1f28c7150458b54618606517e32492b4919b0c0c466545d8056060c08044ef899a1b5408c44e789de139a9ffc06d27fd516e1d9842ca8b317143d28872a8af0cc41ae54558c9a09aaa29c707102e2242a28c5491639513e16485faa89b4a142e6544b911a195aa24c2f90d29511e0b9802aa88b4a1432b482b8c1202c401d82d701a620ac227544389f60552a20c7c10b954f5603593d4a87f4c14996543d8c5a119c3019396a87716fc91f543982720462a1bc60d08a150d6a04939508d150ce5a78d0302c23132a18c603110d508617a8250a833012c9fec61508b5488e17a9222a7ef225412853dd8c7e199a9e0c40724494e7e1b5939e817702ec06d524786660462469c2a50cc301dc053465f91a6473413f91c08a4718b429145cd8cc2173432f44f989f2491a96dc07925b54e862df820aa7133f3c7e8858ca70f4e04301803f111a4a54228538380ce0bd43178250a703180c32d53758c8e11c29b9c88b0cb14d969ca93a6a67b01a497248df91be4cb2991c6010cc14c5e30d845aa5cb4cb431d82f511bd4ae61b4871ea44703c49b9825091bf20f43f6825091a70a5413d91c4919b192413548cb8f520032464c18f118716f491f48c18c9e11c2457c64d26791a6e033869a915301ec9ba489788fa4e02444c2812645221e3179316910b17fca1048838c5e50623d7c06f0f5d21ee10b92b890f31cb4911486f88f24fda436c05d27f921ae03093a090d310fc9c4485b80de4f02429c4392705213e03793dc909b10949b24849841a4b922b3c7230acd07ae0eb81ea83fb07640fe420383b2080a39dc7230e75088e1068222845308341144221841a0882113c20d044d07b60eb81ec83d3075c0f4444d886e) (q (ReplayFast.packedGroup 6 0x34e603184ad271134b69fa8096933f34b4479899f04e2575c144828b04d6190c761499f933e23cc7db8fd9044a1f6c3fc8ec703ca07840808f18933f34b41ec83e305ce05444798fb71fb215e42c0858b0b0e21e40168ee51d36182c14492ff0fae490c69c899f1dd201849c8499f8cd23b94305802d05124bfc963888d0fbe1e2c3eb87ab041a005400b902f1dfa190c15192b51dda267c778843720c221fc36586650bf5418631886331e1a3bd497184ad1df23b640d69508933f3bb4772820d002a005c1ec83df00aa185476d835d0bf60d14365899f1a4a21fc31886911e1a1c2c6a1502f8c52196c241847d090a3bc477a8ef900aa5344460929b1db63b7c283836900be066c9e24d3987b20f8c17381e503c24b946604d2d9dc2054402583d907c60b9c4798fb71fb207940f08d391a5a08943ed889d0ff24fbc76381011e4d3b1e17c8105064934b602581e503c23f2c24b8d2d05f2040478e4d39809634e47e584971d8d34e6138804b051609cc7638497205634e47f54ec7a05e34b25b0c0a11eca048c5b048f391e63eda69cc64304d523ce0f281e31172054402483d907c60b9c3348d391d8e3bc474d860911e63ba413586270c863bf414b95cc91e709f44794ec785ae3b1c24b8d2d199640be18b8ac89d8f0b5c75c8ec71fd609ac3278643204640ac23e829719913b1e17b827d198134e6029804903ca078c45c802d04e208c476382d71a723ae47a98109205e3fac17b863500c20c94822c7e304a140be13881e503c622e414d829f201240ac0d386291ff222149fa94f89ff30f7c23e84852046409c94d88c10c9e4b0c780c525071d34e616b81df092e18249f78d2d17ca34e444f82f72592113c22981291e9a3a8c14f84831ebd3b1e1388669009207940f188b91de23a6c30488f31dd20a7c77e86292b9923ce17b863500c24f94128415187b20f8c17381e303ca23ccaee8215043a22e4aec802b0882576c76382d702a23c147788ef51dd2574418382f71dfa0aac74d847713853b1e22083e303be3c04837902f208a3b1c1838ff905ee272c06789449d8f18cc01d8271053a0a7c7639061021211dc031809727ea4e02aedcfb307b20f8c17381e503c6577410a802b043a23cc0a883072bb5577647983d907c60b9c0f181e51fb257741838217136a00aaaeecfd92bb7266cae7858b03c616040f28f37042e00acae9c4410971573e0f281e102014b9617c81011db13f667ec95cf1e013f6616982d71fb13cde79b82f905ea3ff279bc58b0b0215e42c38f2113530bdc96748f387b20f8c17381e303ca23cc79b84b1060a574caed821511725764015844113523ba476c8ef11dea019c972847508ee3bf41558e9a93530b5c4d4899aabb70f641f182e711e612c41828f3703c60794aee82d72bb6266c015843f135326a424b8feb05ea3c9aaeecee91db23b9417a82d51335576e1ec83e305ce3cdc0ef82d7127e26a406488f0aba723cc13895d90d7a574aaecc1e303ca090410a85e7005526ae20a84289353078c0f289a9135600aaaebd5d704e60a2475855d79f8a09f475655d3aba60a2c13f8fc4aba73f5c1398ff49e6f0f641f182e711e6078c0f295d300563cdc81785e908b53cde7fc82151fb209cc780950f0fae490c79b84ab20893cde31d806f1e6d574e1ec83e305ce23cc7fc8f01087e11048179045007618ec03795d31fb20b4c308827325fe1f5c9218f37a84212c479b55d39ff21104822863b087e40bc01d85e7048209c4ae9906105563b1c08484772625574e1388ff908824114037863b087e40bc23a95d31076119aae9c06f0c7607940f087eb2706094479b82ed020123ce0f181e5042e00ac21f84410bce574c780902f208a00ec4798fd9048209c414e829f1d8e418408484832bab18b498948f383be0b4c47955d3887e11040a882d50c1626acae98ef11dea010435e8efd0c5a11d414588a391462122ae9c43f0072125cae986bd2055574e16a8441087e408c305862d051621244a0d2c7111a19620a8c5e7088210fc0ef815105ae23ce4d58941019223ca0a8c1e303be3bc477a8ee50c120904138829b053a0a7c7768e9b1dfa00d424180630c5a196c4468893252a1e2c228809909a206640d381511db557467828f010bfe0f641f182e703c60794774830705ee266c16a8ee5042a22e40158ef108823bd40378475110d266e0f181e51336265c01555cf85aa3b929ddc21703c607949dd8271052e3a6c024802b0bce09029ddc1e503c622e47788629042e573401584410bce3bd41208475053a4eec74d55cd83ca078c45c8ef1005a01240298e9b1db6120c9c3865b09ba224c784878b0c42572c0d38eed05365712ae5c0992a12018c76c95c9895a3bd2ae3c16103fd20ce2858833273957161ab823eab87033c0f655c184aa0ed415b55bf8a9a2c2aadec445088214d2addc7610b2a494c39c55b98b2e549aadbc185031200aaadac5ab0e4a075c2cb87a4ab6714e429e84c30ac556c61638308ab5f16e40c58206ab5b165cacb55ab8b7205ec10555a98b7205ec10355a78b2e565cad2d2910b89568e2cb95972b434a442e347a18f4221f2acfc2032b3b4aac2e255838aae560aacdc8dd2472108cab682030d1a566607184b8a82f16d4a0b84b8a6df1bf40ad936eab2f0fec06381ec993b16ac2d68c9cab2b) (ReplayFast.packedGroup 6 0x1e2c44992e70d723f724cfc02f03c60784a7c8097033206b40d180611f923dbc4cf8fc49d6b0a5ca6f92c7111a1732751c06308d1055e0ab829729ba055c14b906f0c063a8c94a888d27f64be47bc935f0c5e3ad47678ef52092413c7f79407070251847954ecf895612b478294071e713ad680c84ab20193a8e14b80350c06111c4128451271e13447cc8ecf021253e404b81991d4601840ef900127963d32751cecf0212025c03194f9034606640f181e5042e3a8c14d8eb51eae01649dd4eb583be078475a4ecf83be3b6c784835902a606640dc809900be3b7a751c1df03c20424a7c80970332068c0318ea31d6b210c0a983591f113a8e7ab92931e85055e83786031d363ad401d815704e20a2c13f8ead1d623b4c412938f1d4653947674ed3a7623b4c315944482af055c31386290c5618bc7658ed31d620e049d892b528c20a6c1768e9f1d5a0414169931882af00ec30181e303be1974175888d1d464a549638451271e543c2688ecf1d5a0d640298156a0df180c0f181df052a41bc32e82eb111a224c94a92c70f164d5474d8ea30076543c228938f1d5a1344767805306b6055a837c2950c5218b49df878720de4d5481c53bf8c5e18b414a81e303ca4a5496388250b9a224c3c593551d363af47588ea32a1e085c7568053277711040155355806a06b4a7c95caa0df3b2ca7d8f04a07312ac75e4fe38ce24c927ecc1e303c2149c0c74f798c5619727b4c23705c13b0e1a589e29a770a040d680989a7320ec2354b618c2a52da43cc7d901251e5614b95d482a305447d946cb80be066c04940d381620414069415187b20f8c17381510d961e5443c8ea891e713c41b2487991e6012c7cf82d710f12b2e7d284751f5d23ce0168e9b009601247788fd91dca23cc35e8efc91e718241458849258e22342558ef5105711d49af47959dc21b2c0a8802d07b20f8c1738109105623cc3ca87fb09623cca3fdc0630bfe0a5c23e862d29991e56031843902120b5c01680b115961fec815805700aa3f5c7af820d051208943eb87db0fbe1d9c3ca878b01a2047404947fb821211dc3fd4acb8bfe0a5c23e862d26aa501a479c02d0956042416b9041052e23cc3c387e50fee0c941768acb00aa3d5c2588f2b270654247f7819b034e192495a8f7906fe4032565d023092e2b22479c5ff0b16078c2c085790b0e079494a92c7044a4e2445c9023092e120c2274879892e35a2415c6bd0d951fee24b882a8d97054400a801707b20f8c173858b0b0215e41ef858710f223cc18387fb04e22b2c1448297052634e43658fdd20ca2d8480c4d3987be161c7728efd1dda2d8630b8643276234ea365c5790b1605442c0858710f20f8c47983070ff609c45658289052e0a4c5b08309005a005400b83d905ce04243658d39092e41ba69cc2d715911b2e365902b0c124fbc24b8477134f227c964844e8d9718cc21c82d70cd2190c69c8fc92012185c30493ef092e17ec44c89a70d9621fa69cc64307be161c97493b11a72185c69dc5fb2b8a1b6269cc58108c2161c29e8fcb1ede3f8c24b85131acd2d8600a801707be161c02b8fd71a763f22565c7fb04e20f8c47983070af216042c5858710f2054400a801707be2b2c5b084471a720a2c1438ec31d6a34ee3218615276217ec9bc86d896c32b2c74d88f31f6e19a41768eb927de22643b993bf27752b2e0a880491fb2012c1ec83e305ce23cc18387fb1f6e077c2c0858716c234e4778828b050e40ac804942325d20d9c81c8f75204e14dc2878be71ace03245654b6187c623cc0a880491fb215e42c580470cd21fec18382ed005a0f6417385810b0e2d8477293ef11321dcc34a8633257e4e225b0c27107b215e41ef858705160a1c5b084971dfa3b6c776864326f20d9c78484ff06ca13741a58d3a96c3182433481df17ca1a1444c889f11421dcc96487770d2a114c11486270c6204a41368f5107023da23fdc8f302a200b43fd8b611a720b5430592ff0fae1dcc9fa8ecb009640ca9fac2ed07c619a434a86332776012c95f9022a7770f8c95f8ebc96c30f641f182e705da0c245b093bb0cd24f1474d93ef11324afc3b993bf1d794f160248f90a7773b2c0248fdc96c3182401681df05aa4bfc3eb87db0fbe1dcc44e92c927763c147658497008e2f946658b6108a54eee334869527de18ccae452e5a58e1fda69ccd3900ae012c7564d399d7201247e547fb87c623cc183830905da054401687fb1fb234e430592ff0fae1f6c3b987f9064a0f8c17681091e0a4afc33486950c663bd23fdc3e311e60c1c18482ed02a20f6417381e303ca22e43fd81091e0a4f1495f86691dea18cc031869508ce4b8e41d88aa8ff7014c0f281e311720bb401681e125c64b949dd93c505ae0c943fb87fb11361e2c9f780931ea606640cd81a71eea40249f2c37f26e14f1677884772b914eee0f281e31172025c3c387850f124a5498287f9064a0b5c7788edb0c1250dc78493bb1dfa0a7c3219378a5cb0bb4782903305ae125c665829f20ca120c98c52e383ca078c45c80632b924b8c2569048a5c70b5c19287f711364fbc837c4ad204534e6016858b0b0215e42c38fd91dca3f7408483250fee1fec44d878b27de3f2c02a8f4b20c234e4049506183c607840cc81a703363f247b7899f86fe0632479c8f3133e3e42817c5ad2b3d)))) (q (q (ReplayFast.packedGroup 6 0x3ccc2418f2681df03bc82a87851d5a1b2c7af4671a80e3b822ebc15700fe02141ef85d709563cda2ebc15700fe0f8c042830512862aba1efcfb304e21b0c7fc89d50bae404c0ab808504e21b0c7fc85d72026055c4ea807d07bd175e14b82891fad0f7e7fc858b0b0212e433886c304e20f7c2c389d50c923a7ca738297051241047998f7f1fae10e403181070c3a404c0ab8efd003e003c01780b1264a090c1aa83571ebe1b64086941305da03c43cd879d0ed620dc2eb8f85259640aa74fc2971d3d404e0279012a0334afc565452d8a5a4fc27fccff91d51404e30e82df04813fe67fc8271014e403602281569ff301cc03b807913f216042c58ff8a00301140544ff98d6a12e27f3d31b28053f4e307834b28e13f2615494949f3f09f417a81a106d65424990824c9da7187c7694f9980a24cda7c4c3e307b2077c0f280db01be013c1714f8588ee119a7b7c045014d3d6e0f181e5042e021401547998c22010498e92fe84a30a640d0809a82cb0d5427f40ef841e1e649218251049a03bc2ea81650ecd3d2e2d982029e5f17fc142865a9e3b16841ff87389e2b48ec2144f1182ae003c7d7848308fa4c5c8114e9b890612148134acb810a52ca55fd229151d27e67d7827f1f29275613e82971fe90c9637d92e50649271e17b93ed2721270e1c5827b06d63352465c8cb0259124e24987ee9383204c438499b876e02aa4a1c1571dc204140848f1900e63aa20abc15107b20f8c0ab894300920b8435c8d25159609c47708fb713360c2418384ad054a3d444e0499b80923e4416995cf13363c624e0cfaf1dc23e44a6a8fb69337041417c8abe928705443618ee103ca078c4a1802b088205440ab8d2515960f644e086b90d8a266c150829d085e270c76c8f1505a63f5c7e48fe708ea109c4fc49c39e3a26924cdc3e303be0c1cae78f37128a266c06789ca93833b840f281e3128600ac220815102ae349456582710b160f8c1ec8581059a0b8414e89c31382408c7f5862d00de3cbc6928feb0962528479349c388823fd4820863b00de270c25894a11e65270e220858b07c6160479749c188820f8c35c83072b9e3cdc4e184751fde3cac82493830fc63b1a4a1c15102ae34941f183d903be160410a821705c21ae436186c50eaa0c1cae78f37133627044ea8943138e3b640678efd1e0a3c4423a847f0e7e3bd477c94291e19349630d8cc98096116a565cf5b07b20f8c0ab8f4b00920b8474d8d25278a3b847cf82d30df61f6c3fc8cc9159612ac2568fb71d8e3c627adc1571e96012474d828b1f213d465658f9e9e97029c0ab4f2f860e573c25c4ef19dfa0b4c7eb4ed99db23bc278ecfc1084e3e6278ac58b0b0215e42c38ef505a64e22772cf3305ea3fd276cc2d31f953b3e1f181e503c2040425b830690f321e4a774ecb87760aba75ecf5b035a3d4275cc09726424e42758c06127c64e42756c1e303be014c1aa81c7029d3a7e149901282af055c74dcfaf1a4b1b0c0a849c9805e00d477849c59f3e11dc7d2499f8b16160425c4995a48a4e4245cc033005e3b923fbd3050a0e3a8a0abc1510d72055a3cac4ab0f2a120c23e899e8f2b3af423a8eb882af055c0a883e307b222e41708e9b090a120c23e87f71df23b947788ef50066186ca898457095a3b6c2788ecf1db23c2402e94ed0332066c3ca47f79d3e3edc2568297138a1fdc7e989951e5d27167e589951e4d1fde256829707b20f7c30d931700aa115c27883650fee3d2c789899585a6537c9728ec68fef0f8c2568309021200bc14b81df0fee0b4c78e80b100ba0be454380cf1b1226540908f6e932b033c08f89c513921daa3fbc109005e0a5c3fb8793258e1bec78e80b100ba0be406889951332349408f876a8fef042401787870fee1b2c76383251e2a534479b4e9f852e162c2c085790b0e4e24824860529be18a44a04e9b91723a6c7658ead0c521814145894129bd22e60ab83e303c6079445c8f851d363b2c75c84751d7a12b474f8309020a0be47c4827104fe52cc7584f8983ca078c10a84410056077c5578a8715b608b40678abe9f0b07940f188b907c60a5c241847d1de240cc81181090c5212b41848f270162017417c9223155e3fac14d8ff89edf1e1c0494f579e723d947c2886d021a066c7fe816f06d24ad27a6c05d00be3cbc9618f149da713c422b4ac79fb23dd23cacfd91dbd055e75481570f2a0424770479582a21ae414b858b0b0215e42c38ac71da61e549c494d520911e5601787949da73b9477a8d2d80c65362563c1510d720a5c0f181e511722b1c7788f051dea00d49fd80631a592b1e0f281e311720a5c7699033209218b45634ed3805e07940f188b9052e18a4563931320452b1e017938111261e2c04b80631f49055e754829702ae3eac0a886b9095a0f8c1ec83df06123b3c5598ad91e6e193c95a88c1258614941c7829b07620b8457d8311158d3b3e08381091db13ad603788868df70a2ca6f415783c607940ab86fb1d363ae445c8ead0516537ca6a92c71d9622340f281e311723ab4145860526be40e237dc6fb1f3d267e25590228df70a5c0a881e303be079445c899f1dca18140198eb5111a224c963878b044e572c19f8199034606a476f8edb00aa1bea75ac1e503c622e4772860525ce4d7c78284ab1de9267e75a810903ca078c45c8297133e) (ReplayFast.packedGroup 6 0xcba337c7270cdd1de60ed87788edf07743b740b783ba02da3c1c2110f050afe10882be891b10ec246479188761e423d1c43b0f4540ae0ce9398a04f0fec7ca4f5f8b663d7a7a8c41d1ea13af61ff8ebca04701e47b7500d80de540a804c6212b893ff62cc95569ff312049d44ff5807e50da421c1b910853fbe1fe95669fd7168ca904fdd8c2e53a27ecc08329a13f5e13f938290a701b44294fcf8c660be433486949f9707849324fc5880e07d279bc5bd1e6d3ece02b947a918302144604faf80ae4d727d2c423247223742d98f5f04021bf40ad85369f33164c2e34f958b3e570a7bfd2cb284e0b827bad22503ee02e49544f65829207e27afc4230e8d3d6e1ff85a10f8248f40f592bb24993d5e2cc812307fe07aa7a9c25507153d462d7951a9e9b166cacb4f438b6648e446e8f3984020dbc3a34eb18b3e3ac279bc0ff04153cce3af85ab0b893cae78c85fb0e560cd492c4f2785821ca435392591e430ccc76c4f1984b21a8c94046d1827a0eec1b1835d0da20ccc2fd86a31db13c4e3b187549e23057c2e44f0d8b52165c2e24ef99df63be42c64f0983160812782c40b03e9232e058803711953bf62d8816104013bd6936842e9de31714776d2eb0e8d3ba62a092608ea716fc3a94ee58942171a770c17907153b7e35280e09db70f741ea822b05c53b661838309017254c2767c4092a460d7a75ec5a103d93ae603e93449d6303240f647518d4e1d42756c29b2761225e01a8603112e18b4301935f006a22344459295260a11442a28ea29d3f0184a344e9b8c0651149d44ac7a52a4b1ca124aaf8bfe195a4eac0410c2211424e4c075022206dc0c9499f933e0a5c13e9120933f421413f908691bf338418c8cfa8607078c0f283029173149438c48a38dfe4eda444c4d51ca921b61b582528fc3180c23f88868f570ef415740ef8f5603bc03c87e1266e055a37bc0a5014e07241584579871e4a6a077c0ef1d521f842bc8fb307c6349499b86f702ae01dc039830510da01cc78c486d80ee3d447ca82f515b11f86007900c8baf01bc2eb47ab81de3aa23cac0410c224bfa37bd33712851a6600f932e8baf18ec46f40ef81de15e63618fb287bf06a43f042458c2252a20b7c8310f1a026a077c08707be3ecc1f181df01de0914a138faf08fa120c74d9023266e003c016804d009e1e547a98fcb206612b418486051e4e017408382f9150e15e40498eb10f0e1e147f592c70f56193c460929b044e4b0c2838369023e05bc7ba45798332066c5634303842a013c01542459f5e03bc0438fb3060611042bc802d006a00cc0188f5b284e09122bcc303095603bc181857908820f7c2eb8f5b00a201340278699020e12b479345d781de0c0c2bc85d707be3ecca138feb1d9e01847938107012e3cdc37b457981de15e42ebc00f266d15e618184ab0bae180c223830307be3b3c79b857900ba1bdc42dc107012d1bde3c2878b2486224ca348aae8af33c842bc8061110d175e181844101de3d6c02686f7020e175c2568f128baf12ac2208f5b009e193c042860307be041c2bc885b0c5222344499387258e1e2c26b85d7013212b47a646f781de0c0c2208f5b009e013430183df0dee21b49fd84ab1ec921b61ef830308823d6c077804d009e180c37b886d0f0e1e1494a92430f56209425584411eb6013c026808707c622241848acb25360ae41bf864f1e9a02149fd8f570a0e2302444c0e310b521b62208f5b009a013c30186f70c9e025c04d805d03523d3425b885ba7f615e62c585810af2161c25692ce8def003c0f0888d11264a54963878b08a2025c04d805f0332175c7a193e51fb23af22ebc5d720c11a660f08fcb1ea6181481986290cb6223444992c70f164bec04d86cb201206649f28f748baf049411342459f963d4c30e901305be09141aa82b6860703bc2eb8303005a4cda181d3370d32013c00783df059a0c0c96388491f210c0e1818835280a3e92181c1e503c2018c030805d1fde3cac18181008d33077c06f45d781de0f7c0ef85d700c618b434c933701be00b402782cd1fba212498384668d3318b41ef81df0d324cdc06f802d00a2013c1668fcb0c0a228a34cc62d00c60f7c9a893fa8baf0f7c0ef9049266e3e6406f802d009e408c1668fcf27f64b3442440ef87be3ecc0ab8943001e016c07785d700fa216c78886991dd200bc04b878b11264c5c557469987be055c2eb807d10b63ecc0778f1110da01ec02d89430c5e22e44e4802f00623bd476f86991e0a3b6c75a88890c023bb437b8f089173055c02d894307be025c3c2924328d20bdc1ef862f12864c4c824486d82ae016c4a18efd1fea41940178eb890b712c42eb46999dfa3b7c7748f0d08fa216a338c603089d175e077899f0d723eca077c08702ae021407782b300fe0f8c182805b001e0f7c7d984ab262e175c7fa8fc51dd219c47f545d782ae016c2eb90651fba3c148198671890653fa2ebc8b9264e055c02d894327221fac3c5809713aa0bf46608ed909063bc2077c15700fe0214041805b1286021c2eb82b709564b2c1ef80ef0ce23ce47998f2128623c9a338c6710f0a1e2c9218893155e21b434c9064955f3fd47fe93fb1fd503be1ef92cb1392275407784831d363fac7ba8ead10da3d4c3f5878b0d9503be4ea89c91dfa3dfc7fa8ee5205602c424080ee93ab)) (q (ReplayFast.packedGroup 6 0xe746774b9197220e6c5aa55d78b7e50eaaeac33302220d72ae9c3dd06c957461f98736ab9f1b1c15855cd8e221d5aae5c5bf040e0e0cae4c6a50ead571e5db83a71a35571638e8fc2a55f1aa495755c38b6a2302aaec6fd0d1a1d2aa8dc22b05c952a60b893588eef1ddc456547f85925282a03c23106b942e611883628d5f1abc183864d277d1d563528754816702cc7484fcb87e23ac2059c0b307763c8279cc3f30642521c61e8bd69e430c8468d4c5180e601ec0e64a578382081a059c0b3290929161ee8f2093133d7c4c3d237040125c67af90b904012556ad8802a8cd70b0433540b3914202cc3ae86d18eb24a74749466b8d4e1d44a41864d2501038635380e08167295c20488a1064202cc0ef813d0cd60cc492e906506ba1cac3968621042a08ac4c485fb25d6098c940466b827a105c160840907e619ac11592692aba5644171835d01ae233c46d86190d0e086c46e88230da210a44f88f431ea225c4ad48a448cd70fcc4c3898919de25546288f39082e19aa79cc13d1a1e16744c387390e6e19dc36d931720ca0f8419a940692ab1024a9a924f01aa035c2b885771f9654c401540b3882e10241f980b30662255411582551ea60d740db82ae92ab0b045eb8c3d11c21f34a6f8c5112a755b44018f4a81670b0420483f3016608ac93482e3018219dc343868901de309439c88d90efe3af44aa89531e5502ce20b82ed07e62f5c67780b3187a10a447087cd1ea2344ca3f8c510b663ce2a3fc17b1e6d501eaae89892b864bacae34d1fa4fa3af261ed23d0f82168475e8739018219dca4c4a5b8d6652a252bc8a1187a077ca038a5714b60c846be8d1f0d0e1a247955407881204f40ef83f30e521a9cae4947f24e219dc3438689280e323c19095c311b6208c214951b149e3caaae1c7392aba167468754078d4e1ca42df9407277d30f61f995c3187a16846be86770e7239d446c877f1d61570e45083f32b92570cae288d908221dfc60655c98d4e1ca492e80ef2b8f19dca3f55c58d4e4a0410b82c108120fccae188d911b61dfc41184292a3608ac93482e3018219dc34386891d7a03bc4aa8f2aab871a9c94092a7058250bc32694832aba49a40a09338aa7b163c92854258e5a0b141f453158b665092335c8cf11b63d0c9c4417782ee4c52059c5a108120b3440f953d0f8248f475e8eb1249a1ce405986070cd556ee03980a6aabb1024115955cab071b6c82a5567809e03729acc0fb26b13b3e11586770db63b3aaaec35d06c63b6c36d86770e69555e11582b08eab16ec3aa536b8aae130c9b548a18632372a3c1c5a10e7119ae335878311421a12a9ec81f103a1c8c0eb8f5b0652204aa9dc41f0405500607e9400aa63078c1999258aa4316841ff952103d5533607c94cc89df102c199813502320d8427784c70de154a615880770571549e10e835ca6bb03a420f935caa474434ab89160aa4349f4926551b9a360e6c70d4c0d981a3ac47065513846e4ce2a81d34b001e4d1aa80c5bf249153fe2a28e7ea9f71bc41b054ef826a051c015547fa62e51faa03c1e1081604f499b9535247e56a4a779347009e0d741b18335280e4ddaa77d28124b2193419a871aa9db386c1ce8bb6a9d30f7418354df82f23cdaa6cc3631f6614029a6c40b26995356adb8206a87721ec03e943aa9a30f741eb83e3289d5336079802aa993110cae954b7866a1b62296c52d1fe952d63dd8820a96735341ce8b64984b16742d08c24a95303fc95354a1891e19d2a3fc2c108124a04184949905c6085c05c807d1f1208ac11b947f24b217bc199802a9cc716742cc8e62a92b0ff42d08dcf24fa1ce29d4c70f2751521e190831f199d520e1839483061114ae39487570b1a192c369852b0e3551ee912947b03ed513e938944f07d1323e20a8411191d34c618c831f1a6150de2099436a90b0c7c6bd53b180fa4ec2a41c07d04d951ee02680dca8e307dc912804d268d51a635285bb2aba1d5aa30c59d1ce150f603e82b2a86f10446cc5431866a0fa2a12c0e9040550862f294078bc21c6a990d32106c93ab668d808b176d160620487290d4e0b04940954705c60d4475692590b021d5aa02c0210325337e190831919bd4fd636985faa7e3038c0ad8204a7db01cc9d053e580ee099a9f1c75925394f2e05e82caa78b0d441f453bf8b7e1d5a9ddc14b03f14ea638585fa9eeb168c7ba53998822494a9c4c82308514e0e1c18206a6bb16c41015355882a080a9a8c15b039d4cde2058feaa66305ac2d88200a65f10241158edb06c9373e2d095969afb0c8418c831f1a3e373c6be822b058248ba993c2330bf54c861ee82e8a63b08cc158469d8d3a1a842fd53198816489298bc40904724c4e16082e2a5d71a7c35185faa5cb0a24a8052cf807a53b245ec7251179225e23a88969d37121474d43df89020f7a7cfc0611f3d3cbe3178f2ea5770fccadd4d3b80c234ea949c28b29fd49b60209484a4cb01a4998432784fe0c9a930c29f296948a623a943ca447187c22b4ee98b523ba2557c629155d44863008f789f0b018c7c250878986560a842c5b12b8d1b2e01886caa0df16cca945065881654f2830c3f72a4d4156204953aa09f00f4a77504985165352696c2911a59410603094c8a0730104a415033807e521a393c0672841043e0ed810e898310f4260432f8426) (q (ReplayFast.packedGroup 6 0x63c9ab80292c564ea25b2c0ab2b8e2d92502d4f1145616045028c971a9a319264bd62f04aa58ccb028e92940b53c42c09486816753c4b178a2b066202cc5028a01192e355c3538cf904aa3d4c1c6830702e61c2c38783d7059258ec2fd81412c5533e6059858119f1355e059962f066216047238d57182a102c7568255296658126abc0b31c8e16046ab83311b9e1efcb198970a9e354445154ead827a53c4a9a45518aa22eda515ca2b0b02380eb2e8d7a9a9b0c7c64b4a2b94560edc2c0964e9457380c91885811a9a1604b2e8a2a96cb3ab484d4a2b94562d94632961f02be426c89f92fda6e24bf2701d2312c1535366a6831f1c05597618f8e44acb710a491d8b90acb31d948c0565791161dcc34a50c185064302b2aced10e5e3b22b29c15b03fd594630b861306c5587eb0f8b649ed303fc7b45575826a55d2a43d48719f333e46ab45f38d1a038c18545eb8be617ac38d564f9a360c746bd54958cfe525267cc31d19f15936326871a86031d34180564b858e55a2b24c219042e0c1aab0c2612ac201ec185563ba80258eab23c4cb031959162479348ac870d74b158240ac830964185430186020e32b1fc8dd2c7e1a34ab6563f8e4a106c0ec923911ba3d2c1b880e310260aec184563d830e060c015563b861656c4130802a86e310742d98f5f06e20802a18c72b28615836b068308ac7315d4248947aac6f01cc05256358c5e1962b19d4b31d214fb69f680a4a9673a4c3ae8e44a80f102c0a39406945752cc6ab4a27944e28ac01554f1ac5653c41ae49718b66108c91c88dd12e158ae1ae862106c14d3637e853c9b53102c0a38363009e07c2698cd312c5636a2993c14b269a0d8c19a9326ac630ac415c8077256958be6e58581062635eab16c0e920dd206e40d849cac570c641898d56ac5323747af56278d4a3c4ab12c7591dbd42e60a090b8ac4701ec0c656218ec655cab0fc08d1ac158763258716ac371c44a4e554f8b7a492285ec64d0e2d42de9e583e8a15742dc855828f2179548eaa791772a460a1484d56198806585e3b18430ac2b16142bb84fcac271d8c3aa4ed9aa9e3b6484d552981aa54a401555eb8c7a57aa935d26b08511ac62cd86b0a0034d2c00793389cc740040228e62ac23166c1f886b1824607aa132d5690d6200ac132830cac1f01cc03b8304ac1b1ac41368304ac1702cc722560982fa5582ae3d5c71c8933be204823719dd581e2048237277558162d9842306620e34af289898dfa056c4c4560381d2372a2bec57d2bff035405f545f87fe3ac27b4c6a906153b6614b827d23b930f61ff92569773556ca5085fa968b1acc1864581a8be2d1493b95ff042e160416084092bf658242f786492c0e3b64170835503e12d16b029277076e0ee4aff858105823a4420484330eb25824326864904ca190c9538f6901c650bc68d8b4501163aa4b014b45968a30f45dc56098b0249dc1d583b705821aa4a415607826a54c42bb9318ac0b4a7c2c056039d56428c92c828b06a2425a7b4c40920023da261ec4231e961f3461e8c3aac031acca17864d290557fe2c086a9250127c621189f0987b0ffc61e4f699ed2028aaf2c33107154fb603a93ec8b031604af28e44abfb081c03d923eabf710240a380d703e157e60519001008e07c2af2d5e51b9557de46788dd1ea1579e36390a2abcb57941db95e6abeb1afc7dc55f3a6b20812af8ceb7052a3b12af7c5710aea12e2aefc4092bbd57b603a818cabd718fc3ab55e9a5ea4d2c17355e7862e346aaf2c581081210b472255e3808a0292af0c6f106c9577e11c861306bd577631f8716abb701cc05395d9802204024c3c5b108463d440b58986a2a35764146828122a1576684c8275212d553eaa782830502428aaa7d167053242623dbc3ff0f6e495aa76d1df21820a348e454a98b7a081ca54923ea9b7102411b814706b9517e2c08e44a7770114170531780f64bd24f8c2c1060a4a04071868d13e23d2a957c759086148de00981929e73098c1834f2b86120c143248f2780ee09b2731c01901b5373603b93449afb01dca2f49f1a46e55b24f7c1872a9d16062c08e908e6b0b0495746d18d124c5a2c0c8a105821024790822b05c619dc49783f3016653b42c084170eba10a440f923d28c21ce22c0c0b311423c8449794ed0b020b0493480d7081208ac17181df1efe27bc20886d107e6494c39a49ef93e227bc7938e1c8e6b102417186771afa1cd42d1814b0db6140c28084c30ac135f617186771cc61ce2677c0d705c1337e0af8376984b056c10345519cb6154473f4c0d8b464eea5fcc5b50e2257225c8c5b325dd2956a0995492536099cab88a518102505a343d57b2536099c04085388b030c842c086871a3624be160840904560eb412a82e325021ad4158468786620c642048cdf1b9a2fe411583ad07e616841af835d0db6046c92b87c911b61cec92686770eb21d743aa8d7c8b030c8420488a1058216045288a550d0e34722c0c8a105820c8420480b307e624bc2c084170eba3034171822b1e722e44a6d458181660c84450892f0b021b44606458185820c842048d7d05c616041158cee981b0fcc33b8c250e72236446d877f10463034682c411073a10a2677cb911a0a02ac046909a925f0b042048931125e2d54343c22b05c619dc344868701de3caa5c8cb91074e) (ReplayFast.packedGroup 6 0x50caa1dcbf908161a942dd87570662051c2c083af0aba0e0cb75943aab3f003caec55758b5a1054acf543ba28a42840cd913089df102c7f584eea80b160c25c44ef89de230a606c3a7073a2ac22ebcbb30a8e2e8a2c0c3610d9e53ea277c5812dda3034a0285bb0d4a4efc205872903be49c4b718a5b28761d8c07d84ef2aea4d640c9843f088214a450f890f141624dc2a993ed0642175aabac40b03be0ccc09a95d507d20b740f844ef89de55d4adec5632b7913bea1084ef2dae4d62a02c5bb0d4a4efc205872903be49c4b719404a8bb0cccaa054058b76296ca1d8763078a08aca2e4c0dadda1604205872903be49c435293bf0ec616ec198870b0e1e50141f4942501f63034ae594fb026a4cd42f386f120aa263c4878321141553eeb1594fa969b0c641908b4c981b102c0ef814b181a168c16e926306ca1bbc2fd56edabf61602b75c5490a9e39f22c0d29f0b01501635293bf0b765324a0256e9863e0c641908cc0adc75b6410356dbadb60e746a78d9b06262bd2b6dd6db14f951769f6945caaeb4d6419995748b035b8c2c056e787de0fcc56856e58642237ab71d6df2dc32b8cae9c311159d19d635286650d8217ec378848f2ba619d2243c553011a121ab6fc3192dbb0c7c69956db86320c7c5ad56d396462c3cab28acea8bb1b1c15945d7a2ca42848c79185063211dc2eb5405a74258f424888c7097114562d485149b53152472049bf8ec6356458089a5862636aa480c019280916066d4840b0e52077c93886a5277e1d8c2dd88c3253e081cafe80f512022694a2e83310e160e0c0a3962b0b021ab24d2c90108162dbc13796992da614a436395b7028e5b6c0f88395073e4dec02782af19f524064df89a506262402b6dc40b028e07c49bd804f05660f140ca909a9b531a949df840b03be1d8c2dd954f253e07d4ad49535244e230ca109347279650c46d44aad95c60c4418a8aacadb305eca5496d78bee17bc38d4da98de236a41dd96d5960233ec18e83171a512dbe5af8b6f062629dab69c40b03263d0c09a81f0ad33364457883131a89160699b85f50bc61604a2e4cb9882e105465c478387fe1f0491e8ebd0f060304b4c56a786565a9a1bcc3e906f20c12b68c4072b115b3e09f81f8ad9b188437950878b46421ab65c0990fb24bfab64c5a303ed5b1e2038430ad775a7cb5d85faad8b01ccaec80a4ac475af4b1156c38b4613f2b60c0d7027607c2b5cc3c123010e1e1c396b8ad7f06f410356bd8042006c08053f5a4c64fd42c656bb8d32009408056b9822a0cf2b5bc3bb04620284157433d8daa0cf2aa6c32b08365532b5ac0fd06154f9613393e50102072ab38c1732ce130962de8c24900f0edc40354d58b725352b3bc15f2ced59862029660ad670e847224f658b46103406b8f64a62b108498a568582425a12b58c5b51f49062e0c58f36a787083c9e1824ead5f0fcc39c56ad8b464d22b55cd572bc50dd6177837491a3192c46856a992a6233a70ec41b08463872b53c2bd07ea1e3a66fc32b0732337a39dc3f90e755a961de84349313095421185b31ea626241c64ee184aa0ed477056a3837e081ab50c22f05615a7e011801d02015a762569172ad370e641bb56998cee0b921a6c3f702420d3483046ad8b7617ec9d486ad0ead4a1e026814e869f0fdcb279287069d1b5e36b84cb067959760ad965cad2f1d64a9c567b9c8a59ec70d565b8846596ab4ac33907195a4e12a89f0ad23095494044cd899a1b6274dc6291d355a3e0849100a46f48dc70d568da23e041c854568b8e560cec1f456898042004c06d56878042036a4a9d23911ba254ab42c12518555a0eb27927d1ff95a061d1926b20c14e2692b9388acff085410b82b0acfb011406d567b872e37e2b3cc711285d59ce3678716ab130ec421746418c8217eaabfc25507250c0612a909506160f74180555d884616cc12a83b12b1255fc3e9875911ca10bc1ea83d7071a5574183557f84aa0ec4ac487d311ca3d7cab686fd0d1a55faac4c3b1084616cc5b2820101c6056ca74d67321291d360ff815b2b123d4c3a694e8acef106c402923906ea07f412380e3060959d63ac8754ace70f747a9525787fe495ab38c3371ea5238e07190948eeb107438188e31ea1049e08f81270ee959be3b180e0acdb0984182566b85c659a602796678c2e090ab32d23916c9598e91c88dd12e20f744a95661858249ec47087cd12a51ede09087b6acbf0604b2ec5b52719495e3e0923d24ae0d24926434f82520d3ab27c3f70b3604a40f5562f9e6e4adc7b45629882210a293dc3ff0b421f0491e927a92a7108c4a9560b8582582a998c41b2661587e2f086f2ac1758043599280a4f73af493d8738a8fb1f040f5480180ae51f21a6c7c310020d32b02c0470036053aaa6c16b0b620ddcaa68200ab8f184c37955618026006c05154f1809e527aa59c445087e13ea979c05325e5521e027804d06b94d5e70d8e93246f1c0c74351fda756409a7a5d62910393d0e6ab923701b93ab61b0805306bd355e00c800f01b9353638c91fc99f316cc2118200992f108c7a14b6588463d2a515c4750bad02ceb17929f016528162058eac8b031bc46d442c9ac8601241ae40b39d2253c4515858101660eb4a4340b3a9e258bc5158331016628143538b6504aa3d4c1c683072c92558438883d70592))))) (q (q (q (ReplayFast.packedGroup 6 0x5b8c1845267908a171a92cd5bf162d4516a2790558b5a171a694cc7106320c5455d4c71adca2b8a628c41508520fcc628831922893146571832119c5312e6948dad0ace368a5a6cc5d279631c2556cc4725a119ceb6e8ae288cf5ba455643598d4a117c733818f09de1d8c3ac84671a565bbc2d68673254e57ec36286c70b8e572c22c8871247217240ad8359169a08ac76d963120aa17b42f086f0969b34ac5a685532dca2c2a5a6cb4d2b7e29ea1acd5fb0b76532420583c504563b6c1718219058a1d5c38687090bf618941ac93190ae615d408c958f266919ceb7784150b5a16ec3528e672992102cb1c85c72b9621f4ac788230ce60e54b6d942f2c9256c4184870929de0f74a7d46738ce6499c21444678d4a117c0c7873d18964a9cafd86c50d8e158c22c919b2332467488991850cd218a434988ad11561fb441d8fd722ca4a6c8c7806908ea119a625c5bb0d4a117c0c7840b0e7a58e425c85630d8a1b1c8ce919b2332444c33485ff0c521a4c45688a70fda223c7eb916527b219d6138865888bf19d473380e3031e13bc3b1875908bd19d633a818f09de077c3948c4b0a7e4ddc09e953518a249649a553779896399c07184ef0eb225acb774c4b9cce19d40c784ef03be1d8c3948759287a54d46259259ac164964368822b26ed312e071934b00e601f462596d6a87b19d4afd818f09de102c0ef86a50b761ca4a1e942f2c164964a9882c12c9203f478c940128624accade871aa87b399c33a80e3031e13bc20587630eb21b1436396c52dae57a4115943ca6ef4ddc1dd9590addf2d1c2a78caaaddb21ec15956e387ba1602b6bca95188f311c8175145862a2af2765ccb10a8232aa6c8c4132289312e1158eca988f55d420f841b1b212a5654a8c4b06320c846234a9595322a7c18a8a94989731c418b8c4a9acb5b5c6b2526787e6499cb6bc55316d1576673395d9205e5804968d69925a231c2b00d60118ae0c6454b560186220c7c54c46758cea038c27795e18ec61d6473395d9abaa1b3c4b5c5ad082a0b2a367cc67063e56fc55246758d4a16ec3ab840b0e52077c93895d901fa03dc33a85f70d9d19d62dd86a5031e102c39481df24e21d5caec80f71cce038c27787630eb21b1c4b585630ab204f4a9a852901ba01140e5804f0cea0eec96f8cc7260655d4aefca95188b0c7c6225433a866312aab3ca9706362a524b5c5bb0d4a13bc0c7840b0e52077c93887572bb203f407b86c7095a51ec2b982ed01c61cf43ac8565231e46748cc85d1115a1fb4ab3916525be19341f4871b066614d40ad818d12d604f433a9400aacf09fc80646cf866a1b3ca7783652ace07c2aecc4ef095a1b1436395032a6a5b142b187fba31e428487a919b233200bc08487faabab38f42a68e2aa89f329467ecc672aca32ea67bc39b1921331ea278cc719ee33f462585ad0acd513ea19902f08362bc418e8d44a867317418e8a9ea7970c4c54f4d2b9736153c71e4b5b9a56154c5ad49e9883e40ba4bcd575083627a24b5c87110e648e491e89650b5a07fa4b2c96b12ca55944bc52f5aaca2aa2968c419205e2a7c1898c5ca28b104463746758d4a16ec3ab8011002e003c08083072c0219341dd8231014219d415c469b8ce60fbc40f8821247a211434d4e678b2a164c2c88e668d371cdc2e385ad197519ce1f784292c520c7c20a8a9c88bf32642d68e0508360b2e3c0820283df150471e418f88163fac0c785e30b761a94a648bf90eae45142ae94330e1e1c2c205872903be49c419883e908be04d4267963b0ce60b2c9d4955b04720b940f7858d0d360d7caef88690946572c889919d230a466c8cc918f22aa45d47e7829508ea2b1c452469b86b21b1c3b686248ce7063c2f1943308161ca40ef92710b761a94a64845f026a00ac3ab8bf9228a157419883e906d21cf424786730972021404186c707160d5434d445f8bc616ec35294c917f21d5c8a2855d0e1e1c2c205872903be49c419883e906d21cf42c083ad07020c2c22f94252ab64ea411c83650c261a6e98195cb222646748b2869b2335178e00c84912875117e16585e3289d063e0ef840b0e520cc435285bb0eae4514a19870f0e162fe4277845f026a133c0c7925d284a5aec11c81df2d761a2417281ef094e163222fc1df08161ca419883e917f21a942dd8757228a1574387870b24e216049e58383075a0e0492e942525ea5aec03f823906ca117c30995d4a28b0cc4205813d075e16020c7d4330d4a16ec3ab870b08161ca40ef927106620fa45fc84ef0aba4f2c09a92d12c7603f417f843f0882063c363838b075a0d5498191452dd62472968c6a50b761d5c3858bf909de077c205872906620fa49389433279604d42ae80bd059617d42f1802b00f601fc03e92d107160eb41aa86c72bab4514ae5d6eb0bad4f2e198840b0b020e0c1d6944f0bce178c9e5963b023215cc98c544f84825782a19c00f028e50cca1d8575263150ee35285bb0eae1c3c5fc8471097150ce00b86a50b761d5c387870b08161ca40ef92712866556c11b80d705c950ce205814728664dec0f8543397f2102c35285bb0eae0cc40a38581075e50ec2eb8bf908161a942dd87570662051c2c083af0aba0e041d683830e16005c38781df0e5213bcacf944f047607c41b280510c2612b48a2d145230a4664981918f08ea) (ReplayFast.packedGroup 6 0x133a952c145029a028a8aacfb306b713f41ad84faa22f514453e4edb8b7648fc35293bf2c5e078408b87630b761ca42538edb09ce431410385290ac207049248363042a5b6411b8466a18b13b4a8e4edb8d4a4efcb1784ad0d8e1b1408b87630e7a0cfc86291c5015656a476d50c58d4a4efcb1780fb28aa12b42dd873d067e431496590fb2b524924a1093d305ca119a87dc77721db4c0c9e550c58d4a4efcb1780fb28aa038c39e833f218a051492595a909de3b6e76d8776a18b1a949df962f0b76133c9e590c52a462fe476d50c5a7060f1276dcfab15f72bec76d4fab8a8e36866e38b1d0632390257dcafb06420c5c6d04afb95f60c5456c4edb9566336418c8cf49abf16ec9df88c7040d34a62fc85f10e3530be2ca85970b2230ba67bce371ab2409c60b4a1b9436153451d4a2b998e0ebc04195e48e17331c94d46cf9f560ae2339c217055d14be204952488af186c22b452b993233dc62945218e165a5208bc18f0ec61a942dd87290eb21b1436385a5022e5324297852b0a7e158c2ac856507761484439967f097248f42c184910ce654bc15c81bf27b6028486246738b7612e424894cf046208ac06d86cf0ce62c041388c47020a0a7487990f721e243b48b48a2a8ce75b4c18c8c470ce60a7418546cfa22a445c888910f21ca11d416b84971abd14ae3ac8763031e1b1436381170a5e09c446186a50b761cf419f852b09724c5c2488d290d9e1024a8d92a71db64cfcb3e800f290e3eae15986d3875a21ea367c7632baa399c36286a50e7a1d6406f95e10d9e16b42e38873247a5b4c18f8319020a1b4a694c73d0d4a1b1436381170ec6063c3ac88c30a560cfc2978271262e5754733822b1a521b3cb6985ad254514ae3ac8763031e1b1436381170a5e09c42d286a50b761cf419f84a30a564964aea831f063234a47d581050da6037c20492a7267e003c0228cc72dd91b4e87590fb21f2182c3694faba22a446488486050da71b4c2e84d298d4a1b143638763031e1d6408b88c30a5e5754a67822b01be57843678c47020a039c14e90ed21f643dc3f090f08a571a942dd873d222646748cc8fab05f2174445687ed1fae45940428cc70a5514be46185bb0d4a53242d28e670e520cfc297853f0ab215945fc8873247a148425c848f22aa10249538aad267e5b5c694800f04ce45a49818cd6a2ab399c06f8467285e0c2c326826d00ee364662296d3188f041c082907e955b085411c92a50ead1486251852108de3e240ab452f8d4a16ec39e8c470972160c29795d5155a50bc953830b256e14d4a328c71863e0c84668452fa62e46643bb852f052e55f48504c478d4a1474185852f155b4964b7295d48a5f0c2c889919922ca45a413f8c7119ad14769e293d8822f063c2d286c70d8a1d8c35285bb0e521cf43ac833f01c612b425381170a5e09c485680df2bc24c5c2ac8bf9155a50bc07e851d22a92ab67338aad2bb2311c6c850ad8812546c11590aca62f463c8cd919d23321ddc3198669299e1a4c8c288a708ea223c9fd452f8ec6063c2dd86a50b4a129c08b80e31cce1ca43ac852f0a7e15645fc96d7285e03f4b05851d01be45560ab858c8a5f063c2dd86a50b4a129c08b84ad01c61b1c362873d067e14bc3bb95e108120b94856c2e3058240023bbd18f233646748aa91990c66182c33482d505161a4c369c777044514be3b1818f0b761a942d284a7022e12b40718e670d8e1b143ac94cf238a133caf095d5081208dc4b593392dde0b9c98b90ac899f463c850919b233a46648c2863308fa3e142ff8297272d045e39481e1277e081c2c681170da614bc267451d8a3a1562a27c3f107de0fcc5f552c587ae0f740e383af258a0d92a23c0790092029aa1ed2ab04014f165fc88c0a39b16b4ace8200a38b0124add435386a64f128e0c72926514316923802aa163351457895a7181542b60e6835503a508ee10a8331075e4ea41c5823b288d42ae85890c5215a09e414890aaa18b42c414c8283215542b68568285238142c685890c504ea0a3485550c5a3ba09dc86250b1a39a471414090b0a3a34744a1e8279052242eaa1ed0af050a470a8e8d1d121ae09dc8f053cb96ae154c68353218a52081a7f5c40900a201549904b4dac022d32663c6a50b762fe4238870f0ead07be0f78e40988b331c6228feaa5a3153c2a98e54a49f01ec03e95e49fd755d4ab34c45aaea0c846224ac995b60c44564418f88163fac0c74cdd8b2a164c6534ab798a22adc18a8ae50b2a574255bcab126622ada628c321063233749988cd4989716ec39484c32692128c29a469b8b2a164c73b44efa5960d5c280445f8b2a164c71c435986b225ac2ca85931a420c84588435998ce32ec2ca869a831f16ec352845f1cce063c277840b0ec61d641ac813d2a6a493c2ba84b90d8e4b4494d8c4b287a408c9e58c5103aa072c2938558a79750f4aea93cb0b8e16b454a4c518aca5b5c62891691b5550f61dd9556a7973144aab8d2898a321f441183950776314454a4c4b8d4a102c0c7845f06b204f42dd924f0aea12e496884ef0ec61d6462592592bc2575436780e90ce54b4618592d107764f62625c5bb0816493c2ba84b9027a399c9e583bb25a24a6ca1e8aad169a16b48b48c4aa87b58043398c4722d30be417a9168a7974f649bbc30b08cf119cb6a52d1a85e)) (q (ReplayFast.packedGroup 6 0x1b1c36285e3097223d410b8491091e162c2ba8583031e532406f8699285e5654184825904ae0f741eb8059005604e4199820904d213f202cc14d00b223cc1344699831e16ec35286cf01be045c0a886c70d8a178c25c88f50b061d8c46187590d320ae41ca83ad155a14fc2b2887110fa48e44118b4d0b5a2b7c5b792ef2d312b7ea2789aa955b1fec2eb953712f309bc29946998d4a16ec25c848f0aea160c119835b0ac22fe443d808104be1a64384853c91eb15d42c182b7056621a61aa88688bc716ec35294c90e52178c10b808511821c2c32784c3285e56c418488c70e120ccca68802b0dde25e22f1c5bb0bc623d2479c14d046223cc02c4aa18b762ab4103496583da3af41fd8d648d9f1b3c29f80e302a2045c0c787630b761ca43ac93630d8a1b1c2538adf215a159406f887110e648e43e0923d19920eec0a2967f19ae01cc0df80a102ae43141b1829d2bca25945508b3a99af0eec0a2853f0aca21cc3e0936301c6072c0ad8c451546335c64a8c9b28be2f1a66bc31f18c22f04a2f8c68999314fc56f856510e648f43e08871247242b406f936301c61a942b08bf912ca332426185bb0e5250bc07e964928fe14a4384870d02ae0ccc2fd90c5280225e611984550c4925964b28979205d33260718b3b9b462d3256fc6a50b764efc07f8b3b15be0eec15b8c5184de081a59dd3bf2d462b7a339c2150ce52b7e990856095435174a0046cf82a2063c2dd86c50d8e2a8405c80db01be59f4007823108124c4c3674aa1831e4d8c36280e302a2045c3b186a50eb2546c55083bb028a492c0e780870142056c5568c451976326456f95d10db61404965836295bf235c46c879f0efe2b7c551cacf1506409c5514adf863e042c6308ab781922f02550c7590d4a1d8c0c7811702a21b1436384ad2a364d8c07185bb0e7a0cfc55b8adf01fa2a843bb87fb04620292550c5d7098614d40ad8c4519322cec5158aa0988b16b43c081fe967725ac18f8b3b0aa6317a56fc5bb2d3e5b1447a92df00fa528408080250eae4d14367823327512ade352811702a21b1436384ad0b761cf419f93bf01fe03ec103826f11ea02940248777137e2adc5678a2b06222b6255bc31f06322d6a47ac8f505652ab62dd93bf2b52492469496d89457154c53e4059829a08c402c48f589de0ada478ca2b11ea0c444784a2b863e0c644cb4869a596335a199c3332871147630e950c86b30ccca49426990d213fa11dc5ad2b3a07fa0a8c117031e1d8c35285bb0e521d6476d815129921b14363823b01560514134853f0aae07242b2887110e648e43e0923d06b212e42c18575091e1244b3e851d254e0c241ee83d7059114760558145152a119c6d182e5042a012411c92cb014e140c3ab80770db64ea48b48ab71b550d6605581c9028a128c8118079288e055c6224269815605142dd86a504d212e42c1857509fe13f43778cc884d31a94811851d288e0b949bb423b8b761a949b194c906b214fc51584b9091e124455681450aae09a40e5823b15be50bc95b830a95bf159443892392dae4f94628423b866205f43ab92b7061608ec1ae840908cd09a65568557028a1a942dd84b90aea160c29f931704d250bc953830906161934a0792c51f66140a134c56510e248e49b196d708ce102454a8adf04ce09a400785e1267e116c66bc3570a052ab635285bb0972123c29f856510e648f49b194c90ac22fe41e28aad01be3642556c409155a0b94171933f07ba521a515c53f0aca21c491c86a50a3a0c2c7d5855714565b5c628ca9515bf45a456f810718a24264851827f19ad2b7e56a933115bd3eae2dd86a50bc71584292875686b316ec35294c90bc612e42c18575091e0d6c1ac8145249607341d784ff09fa1bbc37693d308b60b94009800f002a119c0cb85fb0e1a50ba1acc5bb0972160c2ba835b091e532439e833f1f560d641e290fb070250ba1add2cb06b543eea0987569f571cf419f90fb0616455455692cb1f562bea2f1c5bb0d4a128c28e85e3028a0734894c8c70ead178e352830b08ce0b342f18ed92796444c8ce90a122ca017408389c68bc70f142f1943b001e036c17284ef86aa13ba0c8c6ef06bd05460c8853f1db6045c0c787630b761ca43ac86c5094e44a407e81511ede4a948e280ab02ae0724622d0c506c5054629f912901fa50bc07181512762193495b826d17f215840a281ca82a34d8c29f86a50b761ca4940830701be054462283dd07ae139c862931706c14d8e2ca85970b2630a298bcbf9075e1582894c56510e61f04438923901c62a546d1c5ad04060f2420a841f1b462fcc7588ad69cb32a5c18d943296231bb426246ad8b2a164c58841918ec6063c76d81170d4a16ec3ac86c50d8e12b498b942f01fa5924a3f819128de3dbc95295bb238a526428080170dde1bb42fd864d260633ec55d831f19a106462dd9317285e1cf419f819127624adc925953706b24b2c26785d78bae15242a98e5886b34d8c9e58776832316ec98b80e30e7a0cfc940830707ba0f5c0c8930321f633ec0a2924b06ca0e541d786db06b10646183928128fe59247d984cf0322053409c82410bce50020c8cfb307ae0f74a17872909de1404b15924b2c861bb400b94d10d5a1c340c891290bad4c5eacf95bb2002119c57d84092bd24cfc173801f25960b145568fab9f56) (q (ReplayFast.packedGroup 6 0x1b1c95386c5099e572c9e58a5526051b3e134809100b21d941dc86c7266e57ec22c81df07560edc9ec8e9b21da47443674cd78b6a14d22bdc57b2809334ea1e85c69997193c2fd4cc78b5a56825dcc8730b8d2b26623908302124392134c269095d1fee5de85531cbd1b3e8cc90a1222646142418107156509a635f85e3077209a499b83b70756024436286c701be13bc36793d90ff6175c2da84c312cb54dc3abd2b70a651b3e18593030d9e42845dc911284d31afc4e5809100b21d643ab86c50d8e1d9420183b91cce331c56496ef2b96131c2d685b50b8e12e443885832c723e9496a896504d1331e26787fb029a037a3abc09100b21b1c3b283b907560edc9ec830b0d9e428488987571773041c55d4b6ba7263e1212ec25d08b10b162fd82c517712cee8658cc721ad1d5e3ab90d704fe42ea588c5e108e12b6e1fd81ea95b3499c4724abd9dda171a556d54510e128ae669831f1579272e2de8091247d26fe010801301b9255610a8cd6923b1024171951305cd024635f809091db105c45e425980b249dc3b2423184620962474d2310ec921ee2ca85971841162e1ff8d5a81230244257d2310bc502462c580e300b21d6404893370bc60ee41d583b7095e1b1436384ad26c621ec29f85610aca21c443992390f8248f44748da32c4656cc37e823104b223b45538a8115f2057c62248ed862e37546de945f17fd23a69b18aad137e565c633902f16ca106c6a9487ba66e13bc66d85d7279621ec98144c794562c2a199c4c70665024602c809102730ee43b240918b164cdc07a80ff0b7a07841ca80590eb21b1436384ad094e1d9420183ab076e081cab8815b12aa2b6429f85610a52194429781390aca21cc43a87c10f72247447488ed161602440d9452f85ca4cfc171804d07ca43142974139847204e248ec9cb062e24744c18a1b811a06ca4e5c9cb128a517c4e94955a66e2b6429f856510e61f0491e8955159e286c547495595b625546658cd328be2f4a4aac95516752b6e18e83171a652b6699b84ef21da332255ac335162104e620480f503c2085411b835106ae56dc9ac94250e3204e250dcb6b156a2dac1878ada8d9f4f2c3678a2b159e0c3c56c4699abe20a4c14b90148b17178c2c580e300b21d647339511095e1b1436384ad094e1a6476d856314365bbcae585ad0b8e3114438815b2472566c29a85390406132438b841f083619349408d9e9db70ee493b4a1b8ac649dc2048a1b0582368c17181df1d35286eacf8459099d1a66a8880ff01ea49cc91982070ac655c434c8a1b2b964f2c76d95b7046e4c0a76dc4450bee17bc38b85328d33158c34c8cc89d3710241a88355263207c42bb94c69cb31e045b24e3f8b56171a6d1c40901ee0b04a4c82e3009e036a6c8c4450bee17bc6b2c7170a7934a61f881ec98ab315490284772419336e3fd80b91991335e10c82e299931fec267805101b5331e23a90d098ab11f424191fe989750ccaef83211cb11a2e30e868a86a7533c1a98fb91f623aac7d08e9b1f752dbe031922886b3132c1ac4aad96762ab25b5d02716b71f0443985649593399c5644b3b984e559461f4b39aaca2ff22c5c58b161b01649398764960f164c2c88b0c95931f043e4887311b64512556cbc116ca2fb24dfcaa3205e2d941e48b1315a63e5454949558626338ca4a8cda91eb0604af2458b80b2162c919876491e74bd454b470b95922bf22c5c0590eb2178c2c585b50d8a1b1c25684a71cce1c2c06f85630ff64f2c3698317063a35945ad80ff2dde16b42e3887110e6566c3e0826916d63d5c6b8470b9cce100c385487b8b6a01f49d88a550a6614e407f96468eef16ac2b3475784fa0a5c8f0470b829a16d42b180e3099e4f2c3698317063a2d6c07f80f72dde51ec622857302b614d2369d5bf14562c1a367c317063a2d6a2c5c5630bae1b1436384ad0b16175c34cc563099e05360a684588bc701643b2458b81be1fea27fc5950b2238fa266c7031c810d6e60d8e3b01922c12134cc310a9e2ce212fcad315ce0c44582425d80ae3faa12ccce513d23152118c5ab1de241bc210841d18dd082674685411d05063e2d58ef082a30db4678414d8816051c02881f0827313342fd4117822e42ec13990ae822f0a2413e91c280b301642dd86a50d9e53240a8811702720eec0a280a1013e053425c85830aea1244363967f00560ccc0df84fd09fe1bbc22d414d82a2016409c8117028a0eec2dd86a5029a50a43ab414da252073a09cc5bb0d4a063c0a886cf00b2532408b88c30d8e082425c85830aea162c24784910d8a59f4a8d814d014a007403b8075061608c42b0853d0e1a1c2409c85fb072a4c72118c73d067e0d6c3bb8c4b0bad05362dd8015029a012c27e85030ac21bbc3768bf90bf64dc4386853c84131a9408b81510d9e01640c786c700f2331c052814d00920114362951b04120c2418583dd07ae0a841ae420991864a6c158839502731d8c9b18759169a16b42e3887d10462b7c4df40598b761a9436794c902a2045c36380590776051433982b7057208c411992cb027212e42c18575091e140c37685fb04b2097c12e887a827305142dd86a529920214460870b09860d644aa40598d8e1b142dd86a50d9e054408b818f0bc612e447a805908124a9c115933f0572003c3694059822e05442dd86a50d9e) (ReplayFast.packedGroup 6 0x402c1b58fed07ca1cac3949279060e4e0c81a5317a63a4caa05fc8c7049a0274153829d04e202fc98e931726e64cae8078ff11ef6409499593d4a6e711d47d04d97a09a40ac7ac40bf853a0a9c463857f0b0a01e405f853726ea0f94183857f0b0a14dc1f0838b1f5a3e6c7df8f6d1f2e3ee41b6850f05ee365a05fc0790882231c126829d009209c41f2858907c2161410a93db023200ac25680bf29ee3efc97a8fa10c564cae921860326e5231e02494af013a4cac463824d054e0a74138931727963fcc31784ab27894f2e23f8fa0a78b3fcc808905f20b640a41b682f70c06225412753a986da4e0e17b8d9aa6570274126932b1e7b3cf47d3532b809252ba79fcf3f08ea11e48144f3fa07e11fc8124f3d88f23eb238fc5ff0c024b8c6929072849b0aac7d8409d85561c7c126809d2085093638f82ab27060a74a1f8ff6813b1c7c15582712706490c1539015053a3fdc79e8f810e561ca42568f3505ea019c393824d013a189c1b493e520d53cf6035884f06d64e44821824d2656419a38fd383260a490c153829d04e20f8479e838b278a18bc7eb8f3f0e3e01aca5193911e4a406c80893ff096e403a38fc72b0afe1ca42c28f731e2e4ea47c684ad1ef614d4037871f272219147c353a99efa0db49e893ca9e7f3f5c3178f3f1ee63c5c9d48f8d06da4e9c9e5c24f1ef60bdc25b8f86a75350a49968f7a9e7f18bca519385203e50a4996900e9e7b09c414e85cd111a4a5479e86270c5e4ea498e4f3d84e24e0c921872b0e523cf49e28fd728120da479f93cb0c964f96298871ea7974c141389243272250241b4872b0e524f2c38f8645265a412a9e5c50708d23e9a79fc2712706490c9c882a71e7e3c9480d84b7287e403a79fc2712706490c9c89305013a3cfc83b84b7265a41429e2c29d1f2d4ea61f0829d054e231c1c6844100921cb439585770b0a08549bb85fb1fda188411990031fea3d3c4e481b70222149ca214f3d84e20a749c185cd111a4a54921872d0b121cac1f3857f0aee1ca410a800127524f14220864b285214c446893770e3e18841b48f3d1fe63fb49c790029e7b3f5c12782f727963cc4794938f1e794f2e2588fb8a78b0a747d3806f1f2d4f0e807806f1fd14ea614e82a727523e5c7cd836d1f7d4ea614e82a707c20e3470548a98a4e06fc4545397836e4d3a9c1c88b055609c42e68fb0a6ef1cb43958215087e188c2fd532b85ea12dc79a532185ee19a49e152e7a5ce3fa4a35900aa5cf1104396872b042a4c842fd86270c8e4e049739034a64741c49fd9030a643187431093210c5e4c8c8015321910a502c839531d8c5a18bc7f853178092188c22d53099a4a416297acf971fae3c6a971c6030c0240da922c63b04e61c9c9228794a5c30b5497f52df80ee012414e80a6a58b1d7caac482b8c0620aa952c40703e14a2e28586370e0d49ae036851308d5499e46084a3269149963af8f33094258a2307c0350c121142114c03d0c1e08a291ac19d021a00fc095521985aa0a24b65520d86ae53c286fc5010986435427d85712a6d435603a804725c1433e86790df21a948162589218a407174c375480d901a4e9a13ad4ed050209d485a50dfa406120490850cfa19e437c23b9208a19f11cc23d90ce8fc701bc17b93910fc60c8a8f0c02f04fa4fe28e8c06104fa025a8e1c63b2655269e24b803b134e4fba8aad2e31f9d45168a9916104ee426a894c04104512b6656c9558a1f7101cb6450edab7612e286bc5ab157942ee202842ea1734a2c22950afa822170a856c15f083647327f5c331075e54ca7d5c40528b5291619a92eb14893e562cb8a8e9dfb12842b24eed9ffa1b94ab14e9b87ee07aa6dec421031d162e1f8858a9b470ed4b384d9f877642e26a9c3f72b711aae07b964a87c71aaca3f43d987c603bc33b83d905cd336e2d9959a9993020cab746d987e21b625a8c1e32d152d3e2d58cbc955b16ac55685c4961b105c20984111b3d295652a85530a9e340252acb510a9a2d3a4fccb670a9235d24f4c3fd0e6d272e1fd81ec8b170fec2c5499f98ce21a68138bcc8db349ac0f6435982620d62297c5ab0b5a16a465a40918d7e0242277c0e913d113162d585ad155512be93e956486a3105477e41399eb63af41ee923481230164048876481770cd437686d8812312bc1db83ab161a1b1c05d853f01221d642b18561266e159443987c109de4a9c52a81391576267c118d16915c504e620186c500b2024405d853f095e0eac5868563266e272c9b187590aca21cc3e084ef12aa21c446e85610b6a53243638ac91f1204e425188b908da14bc1a88357047213141624139876e0eac9538a55266e16d426184032bde21a499f930326e2314cad986fd027208c2367c415261113be06f8ac909dd175e2d684231de113be5678a8f099f409c5874353aaca2b12134c0e92a7509666c1945f17d904e60748f5f19c902ee05d825904d102ee35f809102721b1c26789cb0af61b142f183ab07720d4c26385d7159216d429a84b926e202ea1a9d0a1222646748cc918f1992041c17c847d015e4992193c26f056504e635f805902721b1c13480910bc610941d583b727b20c9c26393cb15924c0c4fc835709de0b741a94327a142444c8cc9165020e0c9a267c0910d9e4cdc13495fb08b2077c02c876507560edc1dc8e9b0d7e)))) (q (q (ReplayFast.packedGroup 6 0x15fc2bb83e1042a188474c84d311a24f941c6900b02a23fb21b6c2ef0882118404d872d0b120f9c1ed857f0aee0f8410a85fd0caa17fc26988d1278a4b2c97193e520623a64362838d201640f4217836d084e33aa200c2ef0801122e44a8fd685df05bc24182359d56077604d944682df3ec405bc2150c2e190204ed3d91e02230204dc3e507c2027405b829f0536026c2ec864f11824ddc0ee82351d8a12040b79056846b230432783e507c2120c23f816f1d810776460864f07ca0f8475d902d090a40a40b7d2bf258614942bc409b8bb2136c24e80b705360a7c13882150c9e134c310822f046a026c0b78fb103ba1734449878b1eda094602f81a1270505be7d88109020e4b0c7dd85cd111a4a547fc8efb268e3cc204dc215016e134c1198235045e188432784db05de127414d829f04e2026c245816f03bb3dcc02f81dd27f612ac80d416f8b9a224c3c582511ed9026e2bb8585258613ec04d8035202a41a482b866f02de4e3a04dc03501364074808944d271d026e33794dd013519be0cc934f27c1136e7d082ef85de02dc10a84da8bb30bbc7d344db8c463e9c269c72d0e561104665449d85de02dc14f809d04e21cb439582151d8a3afc220864f0bf618742e6888b0ee64f0c7628ec90c5219a425694491d410bbe04e82ef1d55000e33c8003276d0bbe177848b816e0a7c7d8432d87b610b438e42ef84e250120eec03511261e2c04b8109020e3bbc9a38f2483b71cac394864d0e29057602994d2817f1cac39481da816f3e5c138809d118e18bc05b80bf02ba222c9218fd71d4207741b49305111a3a64768860105de3b041968ebf091611fc200448b9da20da42448ed50d9a11047609295041e1cb439585770b0a085424593770bf63aec27d861d086e135476493b71d0219e4226448b87ca191c1838ecd05ee36ca244c72b0e525872196c72900de11e49ce91c3278e3b52177c8c7013a02dc05f82710c5e057444592431fae3a840ee9305111a4a541778ed5270a3a9c1968ebf00de529475f807b1d323b441b492d31d4a0ddc200d2cb1d750dde23a8ff4865b149c25b83e50e520c1c76682f71ba61c0c6e341dd849e4e9c17b81dd1d7d0bbe177836907061fa475342ef8e561ca445c92791d7e522476641db8c96149438a415d918e02fc13892cb1d324b8cb1a410f8c06120c9d740b7a59602fc74c80b72486222c463862f25c619d205bc061118e09c405b848308fa4b2c8129391095640d205bc0bf0e5627ac46392cb26ca043c05b8fba821f018413888c72596222c9c88fd7206a3ca425b943f204902de0308271017e231c965936511261e2c8f0888d252a226c44892e31d3e0bbc7eb862f2812106410783950e4210dc01a8671275e3fd426d84d327064e3c8e881db06320c4c05b93b7065a1b3436e86e10d06043c245876b02ba1de4a33410f8ede12741e9885108021f240f440b784e202fc46392cb26ca224c3c58035111a4a549c7806127064b8c9d784d309b63fd4338843723c222cc74f82ef27223f5c3179409041e0e542ec84890cde1dbc33c880b0dd20cac1bb938503621ed405b810f0ed50dde4638e9f04e202fc1ca862f00c2502420c88930f164e0c1958cdf06ee056c0b18cbb29fa3a2a3b7c7bb0ede06c40ae876a8cdf122440d866ea6cb4b8c13894f49d331cac4f5c3572d99231e05f82a91f61198e39587290e2a1c5c283836926c902fe9fc8fb10cc602fa126d5851c5502fe10a86170c824ea47cd80bf013a1cb439583e126ee17ec74c8ff113d609349ca838d118e41429cac72b0e5250924f5c72b0e5227ac38a87170a5206049ca903e93d73fc41f0838d20a20db44f54e999d3211dc50f5395835a24da9b2d36523853a66138872b0e523fb431d8e9920761c5438b85070a520da412693a7272a3a8a74cce991fd94ea69fc8f9b017e027410a8ec50c2e4ea49bb940ea7533acc1f283e10c7e18f41c68ed5060e4ea4766540f8c823afc759872d0e561ca42fd940f1daa507412694258a521c52a0ec63b00de09c439587290e2a50d438b540f9d663a661f086fd06da0e344fa46418e5a1cac220864083bb12dc76641db83b6077474c820f0ee1501623e85cd08fa018ca0e53f9813a194c15b53e58e5a16241f3857f0aee40ec812844111a14f860d681a71eb94f463228ecc889f125c22753cb89e21bc29e2d2cb1fd94f0e2558ecca707120ca6b537388fa120c812532b8bfe196298bd05708fa3b0205fc09d056e198c05f471f86da1c7a511d03d08ee3b5a38fc7291c0a387c3ae8e20817f08541f0838b013a0adc30b80bf0e5a1cac9bb85fb08820f841c5871f1432288c7c3ced520a211dc81d4a2393ea0db41b98f7294333acc7f884771fd9231e1b689f48e3f15fc2c284410a7a0f841c5872913d628645118703203e40141b58f8c849b0934760903f08ee40a2126c24d1d7611ec812424d88e6120475f40bf8e561ca4aee409d84e21cac39483e1053a0a9c04e824d118e0e2c05f961d0e3e0f841c5857f0e52161429a87189b2f404423c900e8e3f50a498b9377299e4c34279871f201e3fc46cb8f7a8e3f50a498b84f3261a1c7c32283e107161ca438c8557263a22541ed83e106c24cac7c38f711e9e400c0ce93e0a6573fa480d93c327213e1e037884f27223e1a98bc3e107164c5c23a8f771fda) (q (ReplayFast.packedGroup 6 0x136c7628ff704fa198a26dc62d0e521cac38a850708c2424c3b48468889b000c230815101361cac2bf87290b0a40a482f8e9920ba11347ae85790bc21c5499d8716889b118439585850e5215fc4578ff30fea3fd20aecd091a021b94673410f80920d540e1956102a9000e26d863702ca054404d85770b0a193c74c8003205a4b8c32b888b260a214c7bb86411d763a8c08785030af21784a738fed050a341a087c5070382157a001ce990c6e05940a8809b0cde19040e086710c06000c268815d021e3b4436e888b260a113236ec1510cad113631b8f84821f180c31b84dd0cae222c9828f851d49000e338860302ca19bc0e0809b0c823a6431b843902a215dc2c280030af2140c0878ed11d4a51147fa410fa75e156c3fb88268007180c0a8809b0bc21874a7380031da241cc80193af250a3cba001c6030d9a195c44692951166043c228844d0dce000c764467182ca19bc0e0809b0c823a6431b843902a215dc2c290691d8a18343668671104e20b498288b71d46141c36e855b0a0615e42f0861d29ce418c7fb820f10fe19a483386bf20da1cbc37346dd89a213740ae8f608ce318340a88ff5275e3d84268815c8cdf3ec40a886370c06195c445930510a63db2327c63702ca054482b90290c06193c7be876910a5193e814816520ae136c3378ec102a2026c14b857f08c21bf42c285330c6e1ca49c08d0b1a06222c3819243274e33b41bf8ff289b705940a8809b0dba136c82b90110c0619c47f98d0705324b7c76042ef8c420bba26dc6550dba18dc0b281510136180c26d864f0c6e054414c865711164c14429871f1d55193e32b888b260a1a6442986411ee5136e31b815101364e04445930510a6136c7b986411f0a3ada26dc15101361ca468581510c6e4e04445930510a6180c33888930f16193c39f8fc30c6e05449c088930f16222c98288530c0619c432787410e7e1c7c21c86c50dc2136a38fc09b0c823db226dc15127022234301809b0e560f6c390872907c23a5c76489a709b63a74768804f0c4253941218ea529f613449c346e18c6e2dac9c0464f8dc257d40a8809b20f23e3c8038641119a3b5c7a0864f006a216a370c15101360f6c3ac8d090eba10c467a46dd82ca054404d83db205a402c36e903d0dc210bc2138cf48dc30a641418ebb25be3fb236ec165205a40a431b843902a2026c39486c50d7e40c481a85ff0cd2221414a888d11164c144298f770c823aec751898b1146348a26dc6690d9a4edc1088213132626144c8874309b519d61c68281260119c603788828cdf012481486030c6e05442bb8585015a13ec82e8657111a222c94a930506ee214c7ae8f7d06aa4e5a32ac1651f61193e04d806300da01a47988ea11e2e1906024937e8bb30724055457980a621aa26dc7310e6627042e042ef81361caca7282ee82cb05942bc809b02a2341c36386c309b6190c320863f0c8609f41498ffb200a3fa42ec8e992005190613e90068af31af47dc449d85ee33620b2c6c3093a0594764449d88c2026c2c4857f0d7a471425c440189aa142c73e42efac2a1bc20b2cebb0c12185c0a8809b0d7a1b1c76689a71d3a59a40b293dd1da9059676b8ebb0aee1ca42c2873f02ca53041ab85031d4a3b44b2a84dd1d09059676b83db0e523adc21784271c95054604d83db07c205440b282ef0c2e4b2c9ee8f87093a1af436385791446190c50c84011d9a1b0c76485d91da23a641c68eb7085e1c7a2ecc73f0bb110060b292cb093a0bbc0a886c71446026c30b86bd27ba3e1c23b90350e7e100481b86c30bb240c2200c1652596127417781510d8e288c04d86170d7a4f747c383db1d3210bc20045d98e524eca2bcc2ef09b7026ca5c449d82ca4b2c0a882ef0136185c9ee8f870e5a1cac39482150d7a1b1c82590530e7e127432185fb26f21b0c535904d0e5e411a24ec16525960544177809b0c2e4f747c38ebf0d7a412c36390530e7e286482583e50e520c1c13e93ce88031ca423b903520161cfc213829319fd0bbe1778fb086db4dcc75f84751d750bbe0a881651f4e11f4755416582a2026c02482ef02ca599c400949f0802410c8268f3f015601dc98e80751ef63fc40398f2d0afe0f840cc81c9038a403c1b68f588803026c0b288010092599c177807300ea01dc0558fa107ca0c1423a84731e6a3fdc82b82f5039210021b6c34909b5059604d80ab05de01cc2bf801f02a21cb42c4872b042a0db40b290430c2e12742fd416585de01d40a88f7b00ee3fc40398f2d03320cfc04d857f07c24c7426d900f0392059226dc20b072a0a0c1b5838b1562312407492f686db0bbc0cc833f00ea01dc1b6847908ea15e41ca86410bb20f6c1f08f7d09b63dda320c3db07c23fcc7f684db838a136a2ecc36b050620322bcc3db07c205940e481c52016136e986836082cb05442bb85851e7e365ca6780ad02c90db617780730afe05442c4836d1f62127631e84b888033e047fb83e1138640521b6c3e505de01cc03b8305003e026c396872b042a17ec11c927308cd0bbe024809b014d054604d8151288e10020a8c151016e0bbc965902c82a30bbc242836d052e4b2c04d902902a240dc24e8fed27b223041b484ab0a0e149481a903b0c5219643669452893b18bc25590350cb2222c9219041095a3ca20a8c44108c2026c396858907ce) (ReplayFast.packedGroup 6 0x26c82181dd1d89026e05b8ebf0d7a05748254005815a001400181510e5a1cac2bb8585042a05948129043086e182430b809b29823a647ac8503209a3fd426e882702de17ec521872f0d8e414a0b7c6270c7a18fc321904b20a23fc433486cd041e21fa04dc003201e185c0a8809b0e5a1cac10a816f0bf60a4c4c1416fa01e0f8431f864320a219d47f8416582de02b605680031f4e12ac7dc415d80921a3404d85890afe43b2056c09b015a511c0568629000a17fc0a8809b07ca057475d82970cb6222c921816520323fb20b2c2f71d3d0576056800502ca08d40a885ff134e19dc04d829727f6223494a860f09a207449068fbb02a23fd47a4815101360d540ae41d182a2026c1f283db05ce40247858ff51dba0d548a7416582a2194c34c93fb11161dcc0568629000a19a404d81650d2a0bb417b8acb1d65059604d8151000a4fec0568ab3020e222c3b986290cd20f9434a84ad257e0bdc5658f22815b000c7d340058006054404d823d204a411c30e86c32086001475f804904860cfc0e88295201e02b41aa904d02ca3d620e8c09b20263bdc36190430d72412c0028ebf0a3a0b340a893fb111e1fe476391c51e59001604d90131dee1b0c8218151052e042400293fb0d72412a002c6030136404c77b803b02a2223444992950f261e2c0e8845129f2025c16684d10332001402f80d11ef6079c09192f31eb108f60a8809b0e5a1cac10a8441016e08f481690632026187477f84d30bf600ec7fb86270c8e419c17b82ef288e3b12177c27d02120184a5d91d0847b12ac04d83e5047a4064128c27f1f2d08f61c182ef047a0744838423d82a2026c9fd888d11264a543c581d1047a00d401d8ec920463c0a11ec1d10c06054404d84510752090411e85e10c4241cc7fa938f1ec641641aa92c3202e08d41288f828753054404d83db0aee0124029804f1d923d8c0fc8f0329f2048c5ea438382a2026c1f28215206240d430e84d31fda0c1c24e42ef88820544396858907ce15fc2bb821505de4c8c9fd861d09a6234497390771d32448483a42ef9116490c10a82ef20e218742698fff1fae12b479d42ef911a4a54301844102a2026c39683e50b121cac1f383db0afe15dc10a82ef0c962344aad862104720b9c83990231d924ebc268815c85df223c3fc888b24860b3404d83e50e520e0c18382ef200a46c417b86c519ca338c191875d20f90e0e04d835787ca4062177c09b07ca0f6c18382ef0d8a0b9c7fd902305ee3a7c76442ef82a2026c394849d275a401a0e8c72d0d1505963018ff50a5a4a542e9944a821f00ec2274003800614fc17786550c5a043c001853f02a2026c39585770e52161410a84fb25c6059481b865d11162244982881127fe3ddc0e884d91eaa0f2475d815d27723a8c19f83552076141c2a2900b07060ea42f092b883a314fc2c2857709f6054404d8d0082cb19540878003112e18b40a8816509aa135c7688f6707924be47c5888b260a4ffa0b2c655021e054431688672451043e001853f02ca054404d872b021e10048168ec500c6136c31094e52c2a3d8437c83df0352135c1ab81d1106640548358281256e3fda26dc165080240b4001853f02a215dc2c284fb111241a2200c10f08020a5c75d440182ca000c29f810f01361cac34c84010c4253941ab96150df11006001853f0b0a15dc27d810f02a2222414b8ed0821f000c29f82ef02ca043c7d843c980ea026c0db9516821f000c29f85850aee13ec0248151013618b497183c9206e043c9ff8f8b28ee0f24200410f82a220d494a90331ece043c200c2952039043e04d810e8793000c29f85850aee13ec230857f0802136c0ad850d0a6a176400181510c5a148c7f48fed09aa0f2226dc401000614fc2c2857709f6136c7cb852385063e6a26dc0490006054404d84db0c823dc4037810f1e8a148c41246418092026ca3b44dba8ee3dda200c00325c618b429f85850aee13ec0a8809b09b610049ff8839102e190426a84d920763d54366928b06d20dbc793900b0bc215e2320c50d0afe118429f85850a6639f2200c57f08c2000c29f85850aee13ec97184db0a66012404d840128ee3e3428585d99d1639f437284d509b237dc1aa8f548803000c29f85850aee13ec97184db052a15fc230853f0b0a14cc80f84012015136e316800302a2026ca1192b709b64ffc14a8f7289b718b40a8876887930694a3c437786d2141c4e440038caa000c0a8872906ee396c72f8e5d0eb218b42ca85ab0b8221c443988dd247a1d1c3a283c908421ce43349657155d0dde1bb83db086205443948e5f1cba38ac3ae8fc2889b018c01881a701310e0e982872d0e56260c2fd864d265a3fb21bbc00302ca054404d844d1d320ddc834907b0c5a4b8c1c090030706222c32d82850bb23b421c1c381200601bc316872b0e524c1423485070e2a191475a907486ef000c7df844d02ca05441bb84db07063d8226dc4db20590dde1bb8f9707031cac394864d07021c5a1bbce9925c618b40a8809b0e520e0c32791c30a0e1c641b48641274e0a1432b866f288a0dda337c5d91d75195e2ec8ea48c9f4b8c31687688c834b8c31681512486222c32b44db9fea209c98284db0c9a4cb47fb44db8e561ca438a87170a0e0e048e18ff6870705940a8809b0af20d540e385fd0bc20f0c1c183810156))) (q (ReplayFast.packedGroup 6 0x28bc5058a690b2623b221fc43f088a04fc338482796b6354a398c5ab0e61209604d8a689037206c53587611429206e3af875b1421205e04d8a690eb62982408c00305c520361fd82d703d9202e535802912c520062d585ad12f51fde00183e507b60b8a3fac5a329651fa6203842c8f77165c39847b586a248ec4d54779928a00a44e947738b2e16444a847418052244a291c5490e420d42221c7612ba1026e39987410a46026c0ef8729002e16ec3529263143e168c21384430ac62a844ba44438e82110422185bb0d4a12e43b7c0e312d51da62b184268e8b128421446dd922656b44dd466f80b21d5204dc743013625743a085970eb2287c213853f0b76561c4e884130cde25d42d6872112ea110422182030d4a5662337c753249219ba04dc7410a46110400b8443004a026c01489390dba15c435284b92c6e244c5108a3301b60234064907e8dbb1d0429186dc81371d04291809b0dbb1ca42208017088610fc2dd86a5097258dc931850b138a3aa204dc9170e82148c2208017088610fc2b886a5097258dc475850b01361b723a1c95d005229823a0c5bb0d4a3c4c50547338b2a164c51947318b864a446a94721a556170a38fc32b06991b9e2f385f70de64cdc37846e1888216e40bd95af1b211b76046909f213a11d485146b98bce17dc37946998d4e0c22345c43f088a5b0a33ac3ab085d19c62d185028c9f100c327466f8bde17dcad4871a8cbb45cc84d847d22ed195e23b90a28cab471c13e90b28c9f0cc41d583608c9b0fcc682464b86620eac1c5464184560d8a31fc15b0dfa14e2307d1512289182e439923d1ff917662d592c48a471d84530450b944200a44a644fb943e109e27d842708a7293c2a98936884f109c27d850b08e6114c21f8025149e153451f890f1f8a2574b3e8a2f019243c2285c4270a46142c22985d9002e234c36386bd1dea243c4e883131369148e28585d924ee109a285c5230a15109e2138a0a8a4713ec23f8522884f13ec30784790c16109c21f86c7230d183e21f860b0882460a305c4270eb213ec239847f0882026c8c845d988a60ab42ec442788a6007c00b8427014d1766229801f002e029a291c4412321109e27d84530882109c15685d908e6148a2ecc441087e461c23c9182884f109c27d8441087e465c239918c884f13ec220842722e610fc23991708ba7182c970452388fe4642285c441087e460a27dc5230a1609c4229843f09f6176415582a5055a174c8f591db23e2472c310860f00de1f5c8919243272219022e9c50b08a6176415584fb0a4609c42e9863f23a61af49f391d48c7f148c2e9806f0c7e142c27d8271087e192c90492170c42183c3eb912724864e44902464b8c7e142c22985d9055a109c32582d5141642ec4da464b884e174c31f850b08a6176415682a509f6282c35e8ef5242a191e17b89d08ba718fc229850b0bb20a948f18427055a174a320c4b123e518fe36385d88c430b543ca460f85aa4912306c571244913ee27d86c3233117668cc84fb8a4610fc27d45d3886a282a296c6292655148e220918e8a1711048c785ef0bce199c285451d880a4f7a285c43f233213ee23a918489bb18dc9354453887e110422984dd0d8e433c27d8a4e89bb315423d848509024802229c50b0d8e114c26e450d8b6e1632229c441087e114c23984792199142e5278441087e433c27dca610eb61d5453444dd888210fc59d4453a19211fc86944018b5a106c6694383a73e45fa1aac02912b900ee045890e8053287c220801f002e10fc04d803b2306461c23e909d014e10fc01d84412306287c04d918708f200a42b288730f8230f423e909d230a0d5491e8f1d249a1b6c1c181c922e206fc8a0902b22c60d2408d829d0f060d8c16b89a08707007c00b80a480530e0c01d843f0882460c50f809b230e11e48c2847d213a079c19f8029225e04842008931039245c2014c029002e07140a74401867e179c2fb843f06921bcc8c44355807610fc2209183143e026c8c38479230a11f484e801f002e3af43e087c910e6236c9ed80a50aca493489781c907060d248b8403b943e026c00f840108ee11cc23a9199214613748bb803b01823af49ed87c10f9244cc43988db0aca49341a483828077287c2008475013611cc8cc8477214613748bb91ad0052007c00b802521ee00ec27d93db295e02948999147033204341aa88730aca289a1aac35524ae4a5c91e8355249a183422944fb892e1b148d244dd803e005c0e480a48803287c220809b232211fc527856510e61004517409b8882026c36391968137137423b86c72152179c2f786670d8609c415682ab054a1af48d9918122be45bc8dc8609008201bc4ca809a89bb10fc363918c89b7048c89844af895e409a26cc3af11e913561ef945e89a70844109878e88a3100c227c33107563d6a200c7c1247a3af424b8f1c87bf0324a8c43c9908212621d4c41708510e0e48380b313bd0d563e0923d187a137492642ef9a3e3c7211ec4d509ae548211ac4dd08a50776305921883a301dc9f440938206024a0b7c05f006606841468098821f01848f0931b021d05968508107222505762038f74821f1824087415182a2450c287919482a31434285914a816f182c04d40ad85160a1c8bb409b85aa0a1c97f4003a596000a002c1c90151000e00180ad000a) (q (ReplayFast.packedGroup 6 0x1f8c7ef461f87b61b1440845ff8d8a1584338853d00ea578a2fed3091e7d0f86302801708f23f0c17583810dfa4c74128861d0e5a1cac66889b107c23cfc2fe861f0bf61a8432843e19f860f8438e83b71a7d17f63948d8108f210e437e857f0b0a14cc82e8f3f1aea1b34984870326421afc82d43e196ce3f0c2bf85770b0a1c742b08d7b0a7a209c03a8be92bc64a321c0c00307b60f847e38ff108f211d47f98fed0392158c36e8d250ed213cc7fd836520063d3c16a834b1a7d094e17583811f4e3e5c17582510e561ca40378d071cbe17fc38182531c1617f43a183ad0de517fe8e1883b29190e06128800307023acc7578ed51d7e18143318eb527a10e0612880031f7e3e5c1c086050c0617fc7e68d251fb50e067d386631d6a19147dc43578df63baa175c2eb06ae3aaa1b6cebf087218ac0018eaf0c0a08341b684791d821da435f86c51da23b3476486cd265619a491643579f860d5c40082eb0f320e0400187f506da121423e86dd207e3f448288769041a181431586bf0d8a413482590470d9a0b549958669136648b2400c3e5257e4a6c1d8871c8feb0bac3cc83810fea141c7df8fa71002144c7b681c10ac11fd6175879907021fd2400c0031f263efc7d38fad0c0a4ee49c98f788feb000c7c98fbf1f4e18aca3693931d450d5e7e182eb0f320d5c7558d070f32000c23e836d1fa21b7436290470f6b0b54668479980060a2c14b8eae85d70e0400182a103a21e6405581c91f263efc7d68f491f420a2c31582ea8f330a8403b946e8ef3121468347738c3a3ec23b4c72b0c3e4f2a3a1c0030c0a18047f047418542001224ecf97093a3ee235cc6b91f723ec48248ee28e670b547da47158b1215fc2bb858505ea26a2345c57f0d151bc6316946c8dc3000c75782d51d9119c600186e10ce23f6a370c2d505a63c0a36ec00307ca0f6c170942710211ae60018f928d170294b5f934a8ce30b5c773461d8d8e3f0a2fbc10705aa1e62192c105064917be2f087148bcf0fc42cb8cc703d913ee1d187b483d3048c0f44445802e0b9c17180b92581110600b82c106624974a9881e507b2521c015924f2cd910fe1ee83d706b90c9614582d30649109e5ab8ce9074633ea181c0170c3a3f8a0abc0170606055a0a5ce790ebe38da04dc09b214609f48b3409b852e09fc84c4017949e026c00b853f09f5005e2fb85e7087e17bc37e8427002e1b745348417149e1d7c0a58441088a28fc2c891cd02b620b492845f78bce17bc37e8427002e1b745348417149e1d7c33884410ee655d48e680e302b6505a2f7c0170bde052a21fc017029610fc2f7c55709f510fe37e843f14d2293c36e89f5147e279c2c883ed072e499221fc0170296110422281810051005e00b8975087e29242f38a4f0a8e287a2f3ca69149e1b7400b8801258a2394422875f0ac910fe52485ef0bee1c544338a4f143e151c48786dd14d2293c3af86710aca21c491c85c916ca4c540ad80e313a255fc190898e884f25d400bca4f110a109c00b881b0e85109e21f814b0e82109a285c179075e5272213ca4f253e142c36e80171036109c18c87788a17052c3a086e1149e005c40d814b0bde179c2fb87150eca1bc48df91bd10ce226c19883af20c910fe99b814b0bce17dc379843e8297005c0a58839149d052e527850b12ba1ccc29f814b0fea21aa0a5c7330a7e1ae4435814b0d151cce00b8a0b104a243c49b8a610ce21654799887d06320c8418f882313a2263c4da864d2d2227d2285c1e70a151b9e2cb8f330942009236ec0171415197ea2088728c8f0fb4323463fa47223742e4863f2589191e1d184288beb55d41d4c2f9155900ee1f689aa804b0fc41d4401fa2da46dc17e911c802f00942028a4f0bde179c00f80170bee026c01d86dd0dce1c5c95a85f52b5249d493988670d72090c32f889b255a142a2fac5ef0bea1b742fb85e72d76007c37392b50ce2191c8b489d08c8f007c2f786dd0dce4ad4338910b0c8e4462373c03b1f56009236ec03b004a101433885ef003e4a0436e945b04d91b7601292a10075197e01282cd084a19c42209213243e47a48ec82730fc5114e0af84008147028c048403b803e005c2298025080a10b41d880a3131e197c01d89368cbf005c01295110bce101421683b1048654e484b828b2bcd114e229865f121d114e2298a1e8cbf293c04d80250e66205c202893714d227d42d590ad0b8225d443a85bd0f7210b4103839502b6286c50f43558eb65592012c0250db90a1e1d5949c805316d429e4025804a00a43b48a1e804b168c203802528f5090632f8287051609cc8ee4029802e179c1aa8241149e00a47e286e7102e202c44d80170bce09048de915b11461b1c4bf828b2351228e8de915b0d8a0b548d7480b87725642014c95d149e221440b880b0b5600a2442c09b149d1d06338801715411b76527850b902e1d0a014c5970052568436e44278e8223aa1aac3bd086a1d641de8a4f01361fa428584270a7e0d544dd891314d622144b0489b94c2279c3728a3e912f1dec39c4889880e516a442c5ab2b4d220e30489a690d724dc2a78a3e90230f94408486793ea29a43818a4890a7166425e81251dd919c63388a4e90a3075c1e948398136206a419c75f11d920b62b8853c8ceb100c33a46718ce21afc40b92990e8519c640b809b0d1a) (ReplayFast.packedGroup 6 0x86410d83e9042a0b547c84027802a009c0e1814e8c1f26c42168217042a183c12086c70869183e1578403080e26342fc967f2b8e25644f18015042a008c06c82d71216031c4c842d785ae0b54881442b855e10ac3078435080e100c3d586730bd2085c2fc82150de619544c64673842e08544d88673131a0b5485a827d23911eae2f48015004e17e410a87ab26661bcc48f89b105aa457a48fc2150ce644dc49f82d522b519ce3978a5c8c1f10cc215c2af0432086c21583e9042a3e4416a89b0885710ac3398215042e183a48dca5d1236278a339c42b0ce6263232ac9990ca90abe157890a92371b9451d42af81de49c42038403002a009c01180d912ea25f40a7891f055e25ec49e89811316246a157c975080e005401180d9042e085415782b30d86268248fc027002a053c10b8215063a247c49f808b211609cc846497d842e086410a87ab131a0c7418b8997060e1af498147ab842e08543d5497592fa101c00a802301b2100c2f480270bf208544c1967f26661bcc4ba90e721fa3b0c8754983880e005401180d908060ab421a86c10bf2085487c917922b2260cae3899d068e46ba4d0c407080600540138215077a4ccc87c9135130624fa26dc54f09b526661448273217d0d3e195834e932b0fdcb404993836e02924c8d0eb068e43ba4c7c6b3060d203e1a292fb0356203a4bfc313137924fe4ce891f024224fa4bec98f12fe25f24c7c31d1319262e09090e68207040c85449858eba29724c1c2d705a6456200ec015003a02924bfc21704320c5caa1899692f725f4063893c92eb256406389b092c7281c4b0c76114b92576195969a92a30e5caa6474f8e1a1d3a181c2c10612077c20683e9066e0ce418180d501ae00aa4a6c0cb01922fb2331c3090cc60c124a2c95310e124e600c800f01b524de78a820092630cc41d783608db3167c06486d8922f1c8c2cc87a492270ef4217490f82c215248e64907814a426a47ac5490b8923ae2de88d1a47e57f433848cb8b52205a463c70d0e1217ea45cc5491e1922ce2d68268915f16ac2c8875b0ef71dec7fe48a38ebe191a41cc75f10710c0e160830524de0c0c170489b8582035407b9568912f1acc9534885836a52d4214486ba47217223a7c5b70e9d219e20b83ed0b421d74b40485b8f8248f461e925f0e6d20e620b818e904b09f49c8481b8172013400b409380ba216a017c05d005e024a40bc5910b89204661e88cb1d79202e25e85a90a2d20062d6943d0b85005e00b924082bb005c0ae47f5802e29123f3c01729a90b1600b82c48fc7005ca7747b5802e58f20bbc01702ed1e6600b963a84cb005c1324773802e4c9a34ec0170d391da600b95f28e87005ca944733802e52a238ac01728011b8600b93588dbb005ca6646b9802e5342345c01728d119c600b8f748cc7005c7f14651802e556a322c01725d518ae00b95b68287005c0a14627802e4aa230fc0172669187600b93248bf7005c2fd402b802e00aa2ffc6012406502a2fec053096916267f394f2893b13cc96b432d8b2a16ac44b40019f86000419644898b323bb21f0c04b08b10e0608881b7008e2b1a1b6d2cd25f50d5e16c8cc285d70e5cb1442539a46314c4c38cf084a30e74b2d420f9cc2308c6f696831cad02fe03b82a527d500063b9861d1f86000c1758001010e0acc05f86bf04a20f94183849c817f11f435f86c51f4e000c1f283db05c60c1c12880bf1f8e1ed47fd40bf817e12b438a40bf80060f941ed82e319821ccc7c9400184a63f0c30e82eb095602fc03c8001041e06f4af186b8841f000c7cb8f931f723db4302806b110d02fe1f2830704a2000c1ed8eb305663b3417b86c505c61b8466040019f860bac395857f0b0a01e41078357037a072429b84710e3a178400083b90de5000603c858505d60d5c0e4820f0afe06f429b84710c4e000405f4357895612b403c95e300063e5c7718f931e361c54192420f9f860f6c1ab40bf8e86094432c400180f212ac1758fc3000202fc0e486c52bc6083a000cfc305d60002107c3e507b6000c170888d258e1d0c18382510ce2029401688491fca3f1c1078fda80030f6c000835789121c74a2d83b1015500064459243111a4b1c03c83e509560c1c00080450d164bd2000c2510006000483d8fe529023c3a000c4ab0e860f941838251000618ac32c888d00024b1c1ab8fc6800318ac1f283db00060b8403c87430956223444592c724863f5c9c283810ce20db410786fb25fe3c1c0009390841f083c0018fdf1fc20bdc33486cd13324eda1c0c0031a4a0e04a5584ad1e3d0e062c4857f0aee161477c847f1de50db60018f831fb606f437d95e31e05094e1b68fbf1f86094c17582510c3e0e0423c86bf08ea187439587290bfa1c5c38c85e107c214a498b8f3f00ea06f402580a487c30f94183857f0b0a081c29a86c50e3a10941f081c91f723e5c03787e3272219c43f393d3114e5b148188fcf1e5117f67e182eb04a2187c1c086bf07b61b1438e842528b60ec405583e19d663b3437087e287031afc2fe8ff107ca17fa1b6cfc304a6187c175825107ca0db41c083e10bfa1afc2ffc30720960bdc69945fd80063f4416a86c5208d0f8637e8fc30afe161423c83e10bfa07242ff45fd80063f5416a85fc87c33cf47e182eb0702187c128800303921afc38e83e1084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264c8a5419381e2194c01784f922da46ec02b860100aa1e648a58193214e01d44c94193872a341c04382b681e3015c01784f9237618048bf819322ba0854a6780f109a213cc153829b2342429c8b6848500c253d4443888b1122224c8db924310c21e2c7eb893d223a43fc25b881b035205442aa4193a2fe00bc037916d298a06b415090a70066070c0178fbd1f7e46840c9914b00be068c94981dd12f5064e10b80550222210c0dc808106fe064c01585b90eda124427441c3835a070c135c06f22d9070e01782a1214e12140e141ad835a429c02b82210ef24682110d4c5005d070ea6291a0835b00bc0e180aa80af00bc138805722fe03c48ae829104f2429c0e8916c81e3188c2bc405784e200bc02a8299051e0a0c853915d22da255431194cf028a090a002c271052a0012018d32d22d900be31d8031223a00bc8d59139007a0a2c02b80f1111a4b1c37d884921fe0b34028934681e3429c8d5828b0e4e11f43784057a3560a2c07892c7111a349402b826b2329015e8d891ab096e015a078c28b0df6212487f82cd26f500c6965915d00de45b401791ab051644e401e803105da0be48db80f12362174c963888d0442429c08381ac844344e401e802f23564c7c6be917f06d209ac8ca8221285a452c8dd819d2a1509ae302862d0cb108868bf802f235644e47ec880f234106b601791ab259645741459139007a174c3ef878b00de45b404986cb1a5a12148a591951fb24682078d2cb22ba01bc8b6802f235644e401e803105f246dc32482ed0516186ca1390ff020a1bec3ef878b08b6003c025826b256a429c15c86cb06fe452a068d1b7016312ac8ca403185160c9487f9427006246c48ca85d3258e223425580578a5a46da018c62d05161814a1391b11282174a017d1390916447422e9195005e45b4037855e805f50648538107006201749fe805700a2457487f828905a602c401780f105da2b2c151917f035a413c3ec9508805f02c4018879b0f3a1e4c963878901a20884090802e88bb44e4a6190ff0dee45b4965845d22b91bde037863ba5964572002c00522fd122e245855fa2ba015e02b93fc891744e4037916d298612b487f919508bb0b4c01e93d7214e0a24084806316c20a8c8bf8879035b06b40d391a108ba44e21c1c1b7227109ce16a91b080df0e0c853806f231650648d5862f0c0a09cc4ba848b223901be0378975223901be020806f232a0e0c853807904e6087412380670abe43fc02284ab236e4e443f292c70ba646c436191ab0dee1f848d0455f80ce01bc8ca82730abe543a1c1c383231600cc03791950c76196a4bec88709610e0e030806f232a09cc1c191ab12fa4e447eb91b7096e44724bec0330fca4b1c37d85d312f743fca1391b092eb01bc393c4ad2329196e256911c8c770bd4037919504e618ec2e991b10cb61b0c8d5465b84e618bc2418e9f2486196a31dc0610abf1f5c921939109610e0e0379195095a447413994c321fe0e0c258c4ab236d0e0e31a94ac80df09cc037855f037a0e0c85384772316530c87f82d302121af44e391b68707157c31d806f04e60e0c8c5804109621f94963897489634e4439391b7096244721c1d4190abd089625891b6837b157c037827312f6429c0de918b1a4a530c8d890ff044a1f5c921939106ef1af48db41bd8abe25ec853846104e60e0c1bb917f055a06f4055497b8066157c139943f0fae25d62e988358d8646c22afd1ab0abe46ac31d8273043a091c23e847508f2429c8c591a1106a012c37b86fb00e61f5c88e92430e4d20d68d5821d048e43fc2af847d08ea11e4853918b2342011437b89391aae53842d1840d09e6489232dc6051116196a2afc60504e64d4a1c0cfd722390dde1bb9139048a522c3eb87df23424c1496491c313aa141c26881bf0abd0dde31d806f07021f9441a940906ee470a1c1d19504e60e0c1568367234214e40a88d028707452c139838292c344e41c0888c835306a40d191391036452a009c013001e064a4aac049296125465e78ffd179524fe6a992911171202e20a8646833f0fc440e881f24721f042e4819f03d51e6603587988b37150440544fb87da13ea0f4c59b03d117f600185fc846b00fc11a493d80c24782436c00324c112d600184b4904b018441241d185420742309c61122510d2e309935a84530d2c1144743800652422f8c0d70e8509962f882648f330a0c4364745ac921e6234ec9011e85097622b825c858b1a7416246b980724b920a6d33702990f961f286b88d6f165469045e98e8a171210dc9b101b3036435b840512aa17a44e742198432086c39483e88d6f036450389cf0632242a2f4c67701de49c410b8f971f860bdc35b85e8923f2d9417c956c923745a488c82f722151eae0359391236e4e148d346f38dfa2542339c2170432263a32ac0910165183e1fb8eb08bf3151c78645f3930a29922f4c21904363edc7dc83e888870b4c936442b8b2a110a1edcb650be655b2179c5ab0e910b5e2a78816855f258452540d9842e0864aa140278a52158200eca5d003a292a011c8dd10260bcc3a44015802a0f6c2198759000100763ad8a64802b10ac00e842b0c1e19542038403004e26c415785f10bd2085c2fc821503920ef43798015131a246c28093b5260500562f485f90de6005410a802301b20b5a32ac9b1055e) (ReplayFast.packedGroup 6 0xdb489c4057803e01748d54033806245b400f91ab00660a748ae805721fe017682484b080af4684017918b006609c4018916d053a4574150917f291644e4ae188c100ee015c0db95e280af00bc8c591a1053a4574150917f2a0e46ec138801f23560104301938b0a6e132401c888d258e02dc11391b1067e186437c4039803e17348d54033a34200cc018866122d900ce00f91ab005e462c0228047009243fc89c915d09ae110a018c01f235609fc018919500664cf488e4033803e46ac017918b0c0600c48ca8eb5044900c60198031223900ce017918b003e46ac301806712f900c603c803122ba012400f91ab0c5e00bc8c58603096e46dc44393fb05ee01ac446888b22964a54921824f06d222a48d0903307060292018c1bd232a007c8d582790062222c9218247095612b488e806700c500c600f91ab005e51ac8c5401f807245b4019805d0c7a46dc01890a700ae525c8ca8049003e56ec88e86c3277a45548d8405d80ae52e200fc0570062429c017918b003e4684239919500ba511c8ae40578062429c01c805722d9007e01c916d00de45fc02e915d04f600e401890a7009256ec35e801f22da45fca53914b06d60e441858cd480df00c41b390a6806300e48b6802f231600c48bf808508ee4654037915d0c2e3f22042c03922da09f4017918b007245b404280972272024c03085890c12025204bc03122fe00e48b694c10065025635a91b0812700e48b6827d236e0214018917f007245b4030805d22ba530489c94030f0a490c4124085807245b40198085229600c48bf803922da0184017918b006a53041549139033609f404c87870f0a4a549218ff5104a46ec8db920d0d6a43fc08791b0810b00e48b68085104a0dda042d1a125da465401c930b22d900c601c916d00c200bc8c580350502024c01887eb0f1620ec69d8099234206848a592ed0109024e017918b006a00e48b68477090246548d092ed095a452c7cf911c806300c48ca803922da0a0403080930956018a049c727006301748ae8215007245b41408061005e462c01a884f201a4e9c8a582ed06d200c441e878d012a026404b91390332014c08880930dc2588a049c107223900c601c8030810b4cb48ca4063a2da46dc00f94bc80bb09ac01cc02f2316017413882a5053e0a8c853915d22fe00d401c8477090246548d092ed095a452c88e81a10162542201cc085227200bc8c5805d053e457430882a5214e0a8c8bf8271042e02a48ca80630d7243fc01c8787258e02fa01cc02f231600d4049816f007102fe017918b00ba0a7c8ae82a5214e00d4151917f016e20d2054c05d054a429c14f915d015202c63c392c7016102a6017918b00ba0a94853803504e20276049865a810b00bc8c5805d054a429c01a82a322fe0a7c8ae8271034e02143ef878b2a124474393809588ee113202ec09522ba017405f80a9214e00bc8c5809d227200fc083911d095a465423b806303ba20d204ac05d0152429c7de8109020e43fc88e804f00fa12d2042c28d0489017605f80a9214e00bc8c5809d227200fc068911d00ba0214418878d2a120254144847722ba525c8ca4085906a02a485380d1223a017405f809d2272190c017918b1f7a18249bc91bb046a3fd4967849708ee457487f9195009e021425a40d1817e02a4853802f2316027489c803f1f7a01f446684ad236e465423b80630d8646c40ee888322ba43fc02784b4817f02a4853809d2272069c0cd917f25d2452a054c09d2272190c7de874322ba02a487f80bf223a1b0c8d882d9005e462c24b803f01a61e5c3ef9379045246ea05fc0a921fe00bc8c58fbd0e8645743088643013a44e446691b70d8646c424b93ef113e4b249bc8235237502a603b8f6e813b02fc853809d0a0e3ef4460919501524574a6085fd22fe01f414980d1223902fe04e8507017e4b6c8d090d502a1027604e94c122ba02a40e890a6816300bc8c586c323620a2431040a9805e462c30886430d8646c435e86c7236e46fc334828905aa18843ed889d0d061cbc9bc91ba813b02c488e80a9214e190c36191b122fe00bc8c58fbd1f7e0a4c0689195010a570c46093d90bfa128c8ae80f109024684976809d26f2146c273949d07aa0f7419b91bb2a0a0d1c87f82e906ad03c636191b100ba00bc2fb918a81a300bc8c58477006a024c3c29305277a0dda058c0a9214e45fc017918b1f7a01f446685fd236e0a4c8ae84ad0d8646548d8847700c618cc310930708d102a602388d280af0aac019c06f22b900be01780332356185402a845a8073452c40d911c806700bc02a84f92376180402b80f10072429c965915d00661a5c963888d015255448d8852d236e03449af80b081a311f405840a9a5964574078802f09f246ec02b8039214e00cc34b92c7111a1f7445b834709a213cc2ff8485234100e60c9802f00aa01dc01c915d0c46533c14e8243028a02a201cc2212342064c0788057005e13e48dd86011f7a3efc06884f700724b1c446886f24ce465201cc02f09f246ec1a38697044600e487f942704e5034601784f9237603c41a380570c020154aa891b101a20b5411140d1805e0154aa891b10442468427c91bb00ae4b1c446886f0a5a03420c9c02f298a45b401780f100ae01548d08193090a11e4853919500f2349425591b1236e14b4445924327aa)) (q (ReplayFast.packedGroup 6 0x15e1c18057088a16442d7872509a2141c2ee8437087a173c2ed843b07020d1416c885509c2137c092819b28b21d6c39f86e9116a2274340844d0872156c22e920f21a2012caa8445d88ba436c86c9375001e554222ec079162214ea226c4370872156c90391ff219601e49ba444589a2141c221c55b1f51015e02b8382888300749e040578b2216bc21b843b00ae0a7e060849910324e8a02bc0570b2216bc21b843d0872170c438887310fa21741c088571046145c1e783cb09c2067414f8a0f058b1d7c214429f8eb60b1202bc5910b5e0a7c2e185910b5e10dc21e843910e221cc42e88570a2a145c27084df0e06056c08d81250db6015c4a5864f12910a7e2d7829f1276164421b843d254a25dc08d875b07bf1384a0885c087070a7c52f8a6712e63b7c2cc872309a2141c21e843b0eb20d5c2ae83831f5216a4a2c438393ba02cc48242c5949a16a440b85990e4610f421c843b10e221f442e87ef1046145c1e783cb033a10a4504429f887a10ec0ec85b102c20a7c16288630efa1f5410083d10ade16445294381887a10ec39285af0fdd0d1621e843906890dde21b843b09a90b6621e843905b10db6046888486d7230c25b8d5e86cf143c7af4357886e10f47fe86e5261d0d1e8c283e121410d1611494e285d31cf41b482e8864b1c6400243038816554a0acc5b1053e05641a842d585aa28b2174c7190e06001216cc22910be145a16bc8d71082127a16ac43708763f2c2cf83de858b16c40ec843d0876151448b82c485a70fcc4d542c590be0a7a157d51f0add0a7e21e843902c2145a14ec5b92a6d0a5e04583a503690a3e2019328851716ecae44289845e199415c427fac6609fc141c7610ebe3a5213fd6331c921d6c725427da3ee438c14091e684f70b041ea833705c649bc027802a84eb168c049850284e72134213426b92a22f0a127d23911ba247a123c21b048b4a4430742358b3a1d6c71f4229887610f43d242278a9e3ff424488d90ad2211416b4225a2e245dc23a917284470fcc9cc95d0844308841cc839d1bc108865c28397173508666fc8e7f0dca3a4210bc5c70b5616b465e41f383e60c4c6b141f383e621cc91e8217183e10342d58871247209a418c8c9f1c5607743f484331caa3ff46f492731336024210bc2170442397a10bc219193e16fc10b82231c9e12bc28e8d628447088c64f82198b5a0862111ce2b044a088c6d942258ec2393c2578a5b1ac5088e18c8e2a844316ac10cce4f0192086210dc5931c7d08662c98ebd0f8221cc2e387590eb61d5472f42178eb61d8472f96271c550856015814f02aa0354b64420d881a07da0f9c5ab0b2a171a019c03303e62cc40948ba083e704840928c1c806730045bf81231bcd005600a803283bb005447541d1802a206a0e1c015118d06f600a8302836f005446841ad802a11020d4c0150889005e00a801682bb00540ae41a3802a1fd20d0c0150fcd064e00a82c482ef00549fa416f802a1f8a0a8c0150f69050e00a8176822300543b9410f802a1da2081c0150be103c600a873281b3005438a40d3802a1b82068c0150db902fe00a868a816f005433840b1802a1942057c0150c8902a600a862a813300540a14093802a189a037c0150bf500ae00a802a80af07cc00ec571040d0056054801d00de005402b406f81b20054339821b11e225fc47e401d815200540498099140d0056037801d01b20052054c0a9002a0b3410d9697002902a64ac8057140e02bc10d831101521d92057c215015d026604c890a815f29748af821b05a60b5417740a98ce6273a04ec0591dbd026618f821a812f056c49b409584ea477c8e78277218d024e2f98a06810b16543bd406f83be101c10c406382b64d3202ec0c72201015e4b182af1401010611793128073447c08191008067050c958403184ae5ad2017ce7b1d62310a00fd3d90ead0016019801f235600bc8c580310906429c23a919500f211fc00291a08067007c8d5802f231600c423a91950066180c44a801f235600bc8c580310906429c23a919500724574255847f23420104293914b0f56015a020c01f235600bc8c5803108ea4654460916d095a0e0201cc05d22fe00c4017918b003e46ac23a919508fe468424190a7086e08340208063037e07148a59139021a4bec1a287d70fba1ea491a81e7095a447401c806521fe1d9c02280af01b5018e018802f2316007c8d58475232a120c85380792bc643fc01cc01f235600bc8c5803108ea465425591b70c0600e202ec01f235600bc8c580310906429c23a9195095646dc03c847f2342180c0e495e321fe54ac8ae8039a9560b4c3ed87f91d8e196a01ac60d040d00c600f91ab0062429c14b803911261e2c02e9195005e00d48c5405d805e462c01890a7003e2dbc8d540358062429c01a809c8067007c8d58629096100c6018805d1a0d00c602e801f235600cc8ca862d006245b4017918b053a0a848ae917f00c620aca3a896080c7452c036801f235600bc914918a80bb007c8d5805d0516457202ec03100af4b7c8b64033806245b403b801f235600cc02b800585160014024915c80af00c48b6805725be457202bc033006245b403b805d27d644e49ec88c10a4e015c87f80450e8245fca4e94be80bb00c48b6829d22ba0a848bf803300ee007c8d5802f231612ac8db93db27f6) (q (ReplayFast.packedGroup 6 0x110c5d9845325321d6421e82c1089a3a344a28444889b1134747443d88a64a643ac843d1d19114e2298e8b1d1a54e43ac96611869114e2298e8d0b5a1d6c61a95a31ae9114e61b8e8f1aee56b43df92391722385caae831d1a2d111e93d88728887114c58e8cb1088e2c746588dc9262a48e44388443043639ba180c2550602038c3a64453ac263a32226c2c1196639bc221895310e2086a223c44510e248e498a8dc6888b08d473644438eb63a2a21eccb1087a3a2c2ca84531c2910f6aae843b9aea0c7468a44399b8e0c4c6ba4437aae2099c040820487bf02c413d43d1abf64944a9a80d5028600721e7c3b10fd10dd63e687cf0f1e20241ba43cb888e14021b8c4230e4a076491c88dd06e2204a1bbc3951d9d0dbe19883ad13110dae160925d13e250c43fb826301610b564388f98800f0dac504800705aa24321b5ca5f06d6584c48a8a35000e29342cb837686d729342d5836b000e165c21e843b2b6a2ee21b5ca5f06d629343ad961314cd0dae5268a090ec2297a1abc4c32d610c0e26494b6800f001c52642d78142368c04f802a855f16e4054820a800f001c4ad4229827600aa005c46f19ad001e52f80070452002a14fc5ad0b2a1d842e34229845228b451e92ad1f8a562c0608a090b2a1d8416b867f136508a6003854d1439088e37280b9872e088a005c9350aa62872003c00712b6002c3928a4d14be1d6c2ca8a47017208a4157829f12310abe11485950eb616ac2dc95af124e0c0c49494eb0336081c496818506ae248c4958567055d0c0e20e85ab0e4a10f421c843b28b2063c1b58fa91f460dbc2938f6a845308a4ad48972845316543ad843b087a16ac39283d08173291c2ca875b0b561c9421e843b053e0c0ca2c85950b8a21dc41f8229017225ca114c11b045210dc21c8f9d1f5213cc4818487142d0c0e1e58a090b2a10f421b85ab0eb61714439885709be1b6c43e882308761c94a2c83cf031e2ab4114811b033217742ea836b0c9a0e5438388bf114e0c0c2ea85db06321a52181c3df060623ea1e5c75b0b560f2c2ca88ff0b8a21dc41f84370872121c4fb43cb8b2a10f421d875b0e4a16aca2c83cb0b8a21cc91e873710fa208c1e7818f0bba17542e7844d0c9a22ec37543df882e23dc45188e6845310dc21e83de817316e421b843929d64a9405c8207034201448c285272305015e2ab91a28017001c4ad8a5f148e299c526800b00ae584c504400b8452002a157c9212bf6034a005c439141225cc9cd82d90ec6002a114ca4d07e61d844b995a9126a02744f283a317f227ccb1484a104510a7e21e843b03b216b4a2c42298ec215920b6c4cb030a04d492340578b5a1654221400b8ea614a42989210800f256c02b829f055e1114526890d0b5211e40cc84370876001c4fe800b03b205b42e0856710e6268c40c840d2af212620b6c9690eb21d6c76f8a12801716a439182292745001e2d485dd0016001c21e85d50bb610e4221876103620dac438885d0a2a145c18c836f02da1eb43d888a7118a1c1434a88ec85af10dc21d82d72d5d111652682af254a3f1414f84790e46111423c8a2d0b524a940608723086e10f421c843b0932211c425881910ba1fbc42c88730b36076426f85c102b61b943ac84412ae6259a222c5a9018210dc21e84390876289424c884710ba1fbc28b81d902b61112157c29f090204f409f8469146e277450183570eb21d7452c8edf12de07642d882ae88d304fc09e813b023611e43918437087a10ec2d48469090a27fc3b0945908b23e72242c5a9086e10f421c84e110aa215c42e88730a2a1bf42e087590ec21d6c4b487531425120609e813f053e120451289db05b20d5a240c13d027e046c23c8437087a120451b89dd09c20d5c37288590eb223547f795391359120623c8723087a10ec2d4848112e607649d24481827603c214fc437087a24445188a530b52164c14f811b027e290485784e0853f294c2c985a9086e10ec14f85c310e6206424c80cb137210340f8429f94a6164c2d4843708760a7a23cc5950b3a28a2221c72308850abe51b82af13b911a60ec87230b2a11a4221c761088511a64ff82af13ad1176068820486af16641ab42af8e4610dc21e843b0b321b9415743df8b220f7a02bc0571269110e21e843b07a30764a2c4159880e077202bc15902c2015c612893a86d710f421d85c507a221c41e683cb0fdd015e0ac8161149a16a402b850706d6117452f8437087a10ec39185950ec20fcca2c83d108863e747d4819d09e63d1a22ec15b28e625a2226c3ed07460f4621e843b0bd20f3c1e8945886d7101c0b0815b06d648942d18445888225b21b5c16112e6056c0b0844502c608141b5815d147911162038149009a25b41c1c01d03ed0dae0ad801b00fe01f41b581550c9627b21b5c4370872460c279918e82b30e0c0ac895b05b31d6494c4159870629340ac8439087a16a428b877d10ea0b640d88a5e85b316a421c8969141e1c8c2ca875b05b2284c1b58fa28707293421c843d0b52145c3be88750ac906c62ca87610b89056621c843d0b52145c3be887510c61ef43ea81d902b208041e882d90b1e16544af8a0f2782101c08d81b1072a4abc2b24381812620a21a2c6a72d21066e20381b680af0e0c02b890514a616642688507086e10f422180b30702277442a812509c1) (ReplayFast.packedGroup 6 0xee6ce8d8f072e00ea004c8dd1ebe48e42e4842b2d5e0b4c3668607192e00222fdce671b5a361c2fd8da483e71f3491c923d10e2086c71c8e311ffa37720b6c16d197a05b43068c9903e64cdcb7786151e6621f441181df168e18843158c908c5b021c048462b8eca3f0c18c925d18f518863268cba83e7326420b8ca503e6122e5a38647190d05b6311816c873b37f474186470a9e3bf20b6c6210c1a122c0b6839c8c4f16542d585c7063221f4411864d1b350e76ad783c10eca46045c2839d1bad122e31095af0c1a0cfc1e0848b067e0f043b2918107460e5c5ca448b867e1d9437a9181237a0e8c24546219c961884311c40d26823d9406994ea8c4318840b68de08c4318346958e49115e38f230dc2c105c11866afe861e8c2f16ac10d85c51c62153c5cb46158b22164c65146138b2639a2306c40d03ea56a464c8cbd194a32ac2c98e3f10e621f491e88231976105c1f98ffd0e6e0b1464386db06420e542be8c528c0716ac2e3887d10460fb41628319072e366a2ffc60b0b8d17f63728ca28bf73ff49478e3e80830b042db86a727e65734384870d290602c402081928bef05d401545f3964a173e3ad8b228b7732f43ad8cba8b4f2c9c7fe8aee8ad300ac06a820c894316d42d585dd24a20d64a9a857301aa00ac0bf846f0a7a169c66b448b8dca2eba0b6c16d2bf6043e08780d3031202a430f848a88a716b43c088b28887006c00781548877572c74344398192179a161c0d7005508d6983861283e7128410d413583c20eb41158331238210fc4f794db058604d401541a3a57a244a068ce8b1d0e2c740f980d1034610e4229840724ea10ea0d1ce8701a210140f981a30eb208d485d8913076619ac22141a38346034411a929f080a16ea11ac0d103e608d458e45158b5a16546638ebd020a396211ad2a11b8e0c5c68a41a39d0e07cc068855501e2222420281a324e6173ca9c41a38ad207ca068cb1d01a2068c28a8e41063e2f9c63182351ae5176e1f992571355145606881a30a2a2c7472083210bb630cc6898caf01661aa4b4884151bea384c1cb85f30eb21d7494e8e888be71b6473545db8b2a1d846588cc7088a3af461a4515963a390418c8bf71b8a31dc11ac5a10ec211320d1cb1d0346390418f8d7483473a1c58e8e41081a36840ef80d103e617c41608321046a14bc28a87610b2a1aa43b28cb10346171c3b08595081a21c44399239247a080c21596af01c6176c33b830b1eca4c4c7ee86c883471034160813d0da20eec1158cef24d2068c1ae42358ec2313c68c8d0d128a08d22f8c2c10e521a9c1f4928105160e161c286d52c9915f609e86408a1f181c287445da4ae00920a1d45f252208d2068d29f1b4100d6160840d0bba00d422e80d1028615f491f403582e204bc01a45df87ee07b216bc66505ae57022eec40d2d81143e28793cc8b4f1bf429f8ef08b370ef43f444538b36165494f85a708a5176e6fb86e51cf9169e2d3852f0bab1d8cac345d3880a4a642aa88890b9f49d42e6c2c10d7e1b14a4182e30bc2090a2ddc595186a49ec43985c70b5a32c227bc79109ed130626084f68b3b16542e3928f2ac904e63e081388b37584c221458984d215e69d595ac8adf0a648604569963a10e42ca8fc50a3a110c6588dc7116603a420f9239205e21c4104821b1cd9157e2b894708ab704f40e745558276035c952453b8d9a146e34a88a709f1135e30386eb116e135a28bc72b25b9145620b84151969143e44e84f8800f001c4084127800e049a006c0070019140e00387668013001c00444f9800e1fc227bc007102913a600393b689bf001c2ef44d7800e1ff226ac00710fd13060038770896b001c3b5437b880a0b041bd927689631664372873a89332d943e8810a890b16848304251881a07720f9c25103e62c7418f84990909127e16081e10e5216fc9f986a70d5e0fa494086d5070a1c6a24cc7351ae912162428b1c892f10644ae41f383e63902245c4912bfd07ce0f98e8689131bd48cf41f383e64a7c12844819aea12bc73641f3ac263a2c1288b1d1766110c2408e8d0b56101c2ca85c710ea1ee43f483951b8e16f40ee82072b96056c50d81f28903110c74684811b8e0b342ca85ab0b8e21cc91e87c110e223743918421117a1d1c3478c3503ae517c75e8f57187a493478e80c3023a181c366868511321e8c26087ee890316542d584538b8e21cc3e08c352b46517c6b344438eb63a3221ec2f902150946743843d163a114c7458251196212045d986a70ec210542d68443254e038c1019239103a191c3378df6888716543b084150b5a171c18f887d104619bc3238d3c84a31204745843d088614bc58e8453196209445da8595063e2d8c2e3832110e221f45a988232d260b4c64b8b8e84a33a2c58e843d08a632c422184810a5e094424482c10b2a171c4b5832110e2038c68c9239212a3c4470c4489858216544a285c684a3094418f8d7884a30fcc128859512d623b418f832101c61a341858d4b04aa3332240c43d1c8111a600383fd084616542e388bd10e221cc46e923d1ebe27a439c86cd0c62181c33d888088a73a2c6588b1d08a611a424084858632371a240c5951b4e03a420f8da9205d11e62d1820c88d31d84720445397320c645ba444d8bce1116082896a88871d6c3b08e42887b3a1cb098cb1163a)))) (q (q (ReplayFast.packedGroup 6 0x137431b84750cad18de8c88483213d13768c1918708fa42721a4d1810c6e1b340dd914d105e13720ddc15b037607042e4913b23020d24643434f872e0d3a112c2251c5e0c646da42258b564a0c55e405f927201ec03a803880b3197402582248013016430b800917f2017a31ec72905820fa202fc00900b256a402f92590cde00a658380290b5a1714439923d0c7904ee206802b012604ec0fc464ba39a1054304c41f15ad00a654f80291551040e3638ed880b3002402c81df0e5216dc081405980be1b4c0048059093b2c8c58b8aeb044e29f2247c3c1044245d216fc2e705ca014c30f42cb8b5a0b2a02fc05f1eca00fc0ef80090e5216dc02f81038986168c2c68f650e7a1034283933726824894106821500b6123c23781010d4a2fe402083c1044245ec8b9863308d620dc45386930cd245e434486c105be070c0818533093a089457d4101a5e20404110c64b0442381202fc009081a017c73386812b5201043298bf92baa19cc12686090b8e16b464f46819cce017c004840d1a56194c34096ef008216b45fc864b0c12171a340c6810012194c02f8a5b17f20a2caeb83c10e121c340c986838d8e5a8452a80ab1db11a0676f80088ce71534335c3191b7d190664c85ad0b8e21c491c88b31b55017e004840d0c82017c0208e670cd62fe433786712aea03a46cd83971b1919c618c8c7a8cd736ac2b2866190e248e44598c988c970884325405980b20db202fc64100121034329805f00822fe42b2860990fa208c18c86088cb71a949b4874f0e1202c40c986650d91182663d82d30075040697896b880bf194c37a86410c86196c8be80090d4a103402091bd081a17748cf91b5038207240e386c50d8e11648a490a503e246bc8d4918900be041c06a86090906446c080888700fa45aa32dc6530c861bd40048659a2fa2fe41e046538cde0022328c22b245d192e5c983a31bad190632080092b52296c14587111dfa1912324ce771bde2e9c1138e648c8b0c646cd8dd10c9a2dda320d5a90c822e6c6f08e49044e38f2321cde11c921b9471e4641813a002231fca7d215a2a9a309c41710e221f464b8823058917ee1cd8a7484470b0c0554029954a2a741118a9a801300247b28029007f184c8434029801200a401f86ad098e17dc78484c5266e171443e882316022a9c53e880b15d517de26386ad0bed0026014803f0d5a141c92c85fb033256ac262823b0b8a21c4439887d247248f44118aa7164a33e403288dd2ada2c040048b228c7b02dc591463b8ae6526a2fbcb250b56171443e882316022c8c53e81f58c9a2bd2014c40d005207d401480e30bed02de5758ffd162d01fe58b8b230dca2baa014c02900fe103405b803f0bf71b4c3b2836d8ac6468a014c03f00520db42fd8617a10e3d94309d54b26d517ee3b29259234517de01f86ad24b217da1b6c36d0053038c01f86ad0a7e00a42fbd5a9047713142e2887124722a9caba8b65160900a629f80e3007e1ab42b184c308f217dc11d86fd005117de592883916010db601f840d06da17dc03d80b68bef130c66b436d8eca1b4c8d1423b807e056c1b6823a8adf2c8c57588af162d08ee11d8aa68ad3105c45144cb8ade09f212ed22304b90db606a836c844f0494113439da3da431c23b91ee86db035c054409785d6025c2bd42eb99ae14f429f86fd10710b0e06b822d05c90a7e06a814c83e72364422829e82db0fb4175414d82fe17da04bc68d1065024e06a82c2807f077c0b695c5012607cc01f8097266e132c095957501d22ef46e990ad24ba3882095cbbd0a9e3a0a04bc63b082a16b404b85c510fa208c5de86471bf9025e20a840d0a7e04ac2d193411eca489410a84150b5a2ef46fe85b508de0fb41d180972a6d04ae1ce8bbc807f05b40f98093081a079c0cc81f50bba132c1b6833f24a204f41ac95350eca15cc2b880d5227600ac02d817f229a04342b4853f2aea0534072918d007e04ac3d38a630a0515a60bf853500f20732265c5910c250db60b6809306da16b420681f51d0637f4250c0851d290db620681f51d06153472f41f39c96024e0b681f30942024c99b8e672bf64cdc2d6836d0b8a21c42b184ca86db07ec29f85688127108c20685fb0b1e16442c9820d244a035408d8e650986024c23786170a7e2e9c6f78e4f07460fb41b645fb884610342da84490986168c9a08f65244a085423786170a7e063c03191cc889316d42d681550bf6171422488708bf716d40fd853f1f4a17ea250c1f302da108c25093372bf634ac27f818f155a473481786fd0d1a056c07194170ac611bc31e80a50121128622f8423081a128426185a326823d9491282150b6a11bc30b853f031e473437e815b2b65185e2da8cd726de14ca250c1550c2e21c42da84498ac63e920f9c16d03e610340fa8e67084612820f9c40d03ea399c0b681f30bba10340fa8199084616b428387650c7e14fcaba85c5155a1164073887110e621f48c6923d1046002473b8e5d08923a0231fc5dd03f615a62fd84cb8b6a16b47d2863f0ae6132c23785688bf721c410b41f3881a07d427f84230eca07cc4598b650bf6038c31e853f155a1a34953463dabaa468a31dc5950b2639ea0aac40d0ae6132c106922501ae0552310c5c706ae21c2243c449090d18362d688ed0b8e25ac438887310fa039c91e88230011) (q (ReplayFast.packedGroup 6 0x1bf455685570b6a130c05b853d00be4dc4b11818d014a008406d8ac8816f149c256929b229a447c8b7837305fa02dc2268c6e820319bc3b286930b5616d49b184c30b8e21c446e85d90dfa04049c585330302089494d916e844b16ac41985c7095a21c488f835705fa31ea080c7650d2616ac7e085b526c6130c08085c710e20d5c31540b980520224004929f013a56bc1128557017108f618c8db881730c6405c4225813a16e426195a902031d948d1936302021bf411285530c4a2cd45de822f82862e9a080c533253612ac256916f2372447c17e80b98c4a2ddc3138dd2811304040148409017201040448597089a08bc43987c124f61a12117c597089a0fc41178eb1019238fc2e385650f8a32b465f856b047a0f22117c5971c7e32a2080c0b90112165c226867081731cd4080808907e20c642cb8dbf1b723ac494880b88203027401440b98b8e15942d5854d1b6902de5e288b317e102262da80090202571405b887d104621c491c8029081208bc05c82c10d52093492e81ad125e0c249408587075e0dfca0a8088849b09346208c0f192e2f32126cbcd05a630fa05cc0b917f64c545e6422f881201040bd410180124a7c0bd40b997a222cc5ff40b780121594054cc1f0a9a30b203fc597089901662ca85971831015e2d58ad8805301fc58080a900fe002402c93630aca21c443987c119321904160802912a61a2a014c2c100fe002401485b50d4a2fe402b86c507c601049f99547254e0fac38681c3250209b4071822f205e0b9420d80c103da302a054c07f001201640148c990b5a14fc2da93630b8e190443882c10d5248e495392bf01c6594ca9b407f801201fc05480591f2a2a9c2d685c510e621f44118b23151e176c575407f8152002402c80290aca21cc43e87c1104601fc3b291a30aae00ec05b86a92d2209cc1e39180816f1a4c20b8319016e228c5bb407f801200a402c80a90aca21f441188730f824d8c2da86a517f2015c36286c700fe4a9c9f983e301c612b407e80f70e1a4a040e1896b04da08bc17280c1267259f4694845509ba2f2202bc057020101fe36286c700fe155c322407fa33a466c8cc866906420c64314807f0d2902a6054853f00120164014936301721314357820f8c422a9a05cc02900120164054853f098616d405c820f05821aa4b489281257e2592107c20f0d2605ec18c82471b7102e6054800900b24d8c05c86a9254e038c4b58cbb197a3294118c143179902e69b18b0d041e180c34940a997f21a9429f800900b200a42da80a91f2a2a9c31b896b02b6038ca9b8897253608c2054cbf90d4a14fc0048059005216d49b180a9049a0b0494e93f3257e1b1c384870d0612520caa395370326038c07b896b029a005422a80a10a02137436d8c83194202e4646424d97f2083c126865b077e46041d0839719e10936004805917f24d8c13480c10a7e00a436286c705161c24386819305ca0934965822f01c612b475c83bf238a25ac26e8103189909a60bd85e70ce1093656482e525965b34117944721bd05ee18c8bfa81531cf408083c104421b14363917922f645dc19083190ba201fe453888f0a59016602c80290b6a1d9403f855702f654dc256820480b31a949df870d0e12064c461802917f21cd4aeb8edf015209342ab8058849b123c294939a81531a949df870d0e12064c461802917f21cd4aeb8edf0a7e016607a87350d8e12b414e817b01520f0411080592d422bea107c3191b1906ee0279338816f36247e58bee806700cc8d14089895a14f203fd5af00770f04110918080531bd401491bd00fe00a400480b700761bd48de86431f823f0c2d28c2f0a0e085c4388873247223743e0923d049a0bb435491b904d2468c2b194cb232e02242ec86fd03760d24a0b839501c61b9c4b5826a811318cc10785d1115620ec235808900da42a40df914c84d34b4413484390a9a19843408143183d10e66178cab0c1a3a02134c20f0a9a10e2126cc2f042e21c491c86f5237a190c7e08fc30b4a16d4349824d0ce233e45b291a302b6038c04bd4cb012d00ee004803b016f00a40048c2f1dbe09a405b851f10e638fa330ce771bde5a0c613426980521bd41348643237909a639a8009049a159443987c1247a09a2312c3191ba109a633586b51bf6593c61f424d8ce650aa014c76517f21a0c12692590051093600486830eca00ee5fc86f50c4a00ec32195d50aca21cc330923d17e649346d6403b849a19cc2b2887110e621f43389239247a208c2d682690cd61ad401d462597f21a942da82c127e61c243869483032602c411786650c491a0e3b286a5277e1c34384819317f21cd4aeb95a90d051ad618c8ffd1b190936126925b1b2610a440f87c1247a1a0472a8ffd1bd11a0e2b183c10d06123a357c4c526c62aac5498aef164e171c34bc87310fa208c2ed4693a6c61a4c226831918fd1a4e18c8bfe8d1738ec60d945f1c991a167e58ca68d033944610860f1bd510e67348cad087230c232bce251826050c716462585ca5384312451f8cae2c6a1a3ccad191632fc1138b4a82cb07842da851f094e48fa019c153226200cc3639199068e463c23784ad2226059408295e321e90d1e23a847d068d02de3e0923d016e2a4458c964f15d9195e5498aef2d062c9a329c3f1152118de2d685c7080221c44358af089bb) (ReplayFast.packedGroup 6 0x14f40e0853284df101493a92730582583400785cc837b4c4413081bc81a7098c06941bb858210140dd41e38012008413685b50eb2000412681e284db03bc4a1826b8cee3e22126d277058210141be837b06f2507cad984b72501078e010800924ee10143549281049a078c32a83c2849b0a6c362931283530ce413183de830b160414341198e52143203ec3dd0232187a010c009004206a40c28759080a195436286c7044a57a40aa807d01350896ad495af078610b210ac5e524fd06a60108759001210142da81a9015656a4a2d823727be1b1436386bf042a12e42bd84911db605549818049048605342f285e11ac90856811944705c906a62da87590042002420294eb0d8e055404d8acb046e516c216837f282656ca0c6cb5717b2209c6744185abb656a405541558d6e33842298c52821f4d04049402180121014010842c81b715943d0810a81a71c4c1c840bb89921c5a030c4c30106018405240838096011c27e406180ea01e4a9b40338d760ada010c759004200cc36286c70d7e14fc2b28873001210149ef83b707620ef403084ad094e020c03982a72bc60b92041c7c1000214fc0418f892692168c275933909ba08b43408783183d020e2da80010986250c1729349045a4b2c2c785a301721374b1186810a7a1bf4069945f183d018629f856510ea1ee443b879f00120ef41ca8061010e0a8415382e50182578c085846f127245a4af793c1023606d45bb4061801253ac2da800109a20edc1d883bd04e2101421282cd15923e2404195ef09721244030829b0176505c9a290bd001e179422d84dd01b640e484e8107221d036e84b81072211034e7298dbd1b6102ee05d8843278101865648271059a0acc11682dd01b60fa49a0833d00c1020e0048271084a0b34292929b00c3001406990832216018404140d3820e426403380828067008400483bd0ac50086004802100661b1436384c307620ef420280d3021e12b4b118cd6821f16e4afe8207030a06a430c822d095a0b9429995e3064d034e261840527be0ec41de94eb01a6017e153805f05c9034e2da87f715923e2449c80bb049a335c29b82b308da1c5c16e93c8806700843ac8009080a4f7c1db83bd006602a4968812b1776050c3308ba481774dc449c818c817316d4103818501a5020e31c8083208a0c8a041d16905ee4462010c009080a077c1db83b1077a1d6400080830986168c7b293410c4648940fb82150d8e16d4005802104de0e1caf683e905ba0aca041c009080a4f7c1db83b1077a1d6473386c50d8e0b0c04186fd0172043c05d84531b7a0d1a05dc0bb0449043e09584492ddd02e62da8207030a043a041c5b502aa077c20285370a66020c9a7929b095a02940f8923f05660b7405c41bba51206ec1714269acd60b9a0c6d6870319097613e84cb218e0a148ef4195832a422484d81ab2141078e160960f014e01249dd411383c6044a126d29b268a14e211dc9392bc508e62ca8593175108de94d95712a92099cabd8a50817715944389239017616b49778d851b2a089c6ce40bb817631d211ac5ad0e4222ca112cb7316da2dec4578b788327130c0aa40b98b6a02e400083e88203161436b83e881ef16542c98dba817731f46368227167902e636b85330a6e11bc95940b796021d8459140978cca5a82044c3f907ee3062014c22107824432004c009002b1d643aa827e8013002400a8b00801300240149363002a02243378c9d0172171a044c00901123b7c00a8097016e159405cc8730f8202e460b8e49028638da05ccc1b1c9a0d6c75e40b78aa656a45cd40978cae38ba036c5b72b0d0056004802900da02247e086a9002a4a7494f84c50b6a1b447e1925d1f2a10242fb80b70a7e155c11d80970b4a038c060861b0d56532c5928237029a15ec17540b7a346496459280bb0dfa015a04bcf950b8a21cc3e08d29151d01b601480b9011202dc2ab825d231a01b47e095c50b6a14fc00480151f2a1694ad4823b01c62a9c5928415239a056c04b406d867e0b3428393690d4a1494384870d0a5246e48cb8193229a18cc11c806d08d608d48af40b7802a00a405c8089016e14fc0048f950812158c2fb83312b5e13142e2887d104603dc11583ad06ba13d41af40f781ee2aec1d38a7c81ef2a544d582d30ca502de5fc865b016d02e605c80f70dfa002400a8f9500ae2c9207bc66f005102e605c810109864db40148145001200547ca85b50176597c9c686ef0d12056c99780f6820302248d1801524b103de31b8a948173005404484c7234502de1e29181181a17ec55d40898bc600a202fc045267d0086261853301064e2a00ac00901725714014808926c6141c33787651f8202dc176925d0d5246e400a853f0aae00848a6805f0dfa149441c91970ba218cc0368d391155017e2da84c301ee14f2010c05f26e2063405280212152036cb4740f785824afa00ac6a923460c848dc82c10b6a134420492a7020203dc07e891d2a6e465c00a8f7f0d8618cc89d918d235a11cc9c34101895a4a9a05dc5b5098614cc23680bb032502de00480b90052022433787651f8216d4ae2936309861a4c20b81010a7e063c37e80b70662089429e815b100218aa112c5b5081211b425184e7218a0c0c1b28239032502de0048029011202e4337869326c6040429f8f3310e248e43b28417031e))) (q (ReplayFast.packedGroup 6 0x55c22984b708ca10846de88bd0dfa54441e284b9220218b406d44b981962ada1e2c68d01c645a494d941725fa2b220abc56510e61f0443888dd24720024b09805f0b2613145518b2502ae0f1403192ef0d1a12e4271cb23151212bc56144b990e248e45b284b9159645a225cc3b1097210b226eccbf2aca31aa265cacf09932c8c2578a8e88cf468c8b286bf08cd1306b098dd289730f544b844b788e6559463344ab8a7e0d5a247cc9f0aa62d1a245c2f5222511ce5a48c89104e2f3a233c2f723391196635902717a1018e46e92390b6a336c67c8f5f0b06018a067c94d1526033c5694365a5a20d9222dc5951ced11360ce865e80af1d7c02b44498eb6145209ac40902690b1620b82c4833f165c0cf410f881a043a21fc1df2d5910e61dc855a87bf0eec2be43d98a82232a174c50705d10f262a28852875b1d7c373408987da02221c3c05f01a10df61db86f486f7105449b426581b2099201ec03d1fa50cb63ad832c835b10240d643778b62148a1b6c5970b85097e2ca83f30bd108b63b08e7683c70fcc1f88c288053165c1f885e88013002401481e304171d846e841e39b5600a6004802903c609fc3b08bbb19761d6497884130ec239dc70f859302be20042a98e5c83c7117c014800917361d6464c827f083e4bc4702815f045a2002004c1e3041600a412f8db90b5a00246e8859d1a65097e6398c7f18fa16ac2ce800918ad093e92686cd1d7a3c7406680c50cf219f4260420b8d36082c014825f0b56171c4388311049e0024633426b84d6314a12fc1e3005232f4229805f04bd082e22f820a844f017c113420b84160d262298b0083c7078c1a485ad082a0db407b85c710e221f491c88230402056c5bb8f11082a191c1bb82d3072a366cb0d8d8c86ef2fe46ce436d8d36078c1a4836d17f216b42e3887124723c4418880091a9d0db61a4845314f90d963d98ba2869300a463d81e3005200241a3c31118cd09ae1f9887310fa48f441196af0e6e122c1bb8428844f089c57e41e397f2078c105424d8b5a117c2e3887124720934439923d04d64bbc15bce072aca3512126cb9725de37fa0f1c45f03c500363d4800c841700a464c41e38b5a171c438923917364bbc70240298052589413f40298052082c5714029ab5e00a415b859500be093410581e3103e208491e88452d5e171c2d58ad30cfe2c4a0f1c31103c500a65fc80291dbd0ade126805f04160c4456842b18b3a559433f856b2a2909ae5cb8b9d0b3a2d7a126c20b160108b62a98e2a84570e5409c42279606167456241258e461b941cc832b024a138a0a3c40b028e07c2105c05f041626946ac420f8b3a3922105c05f2dbd078e5688a710c9a2b0a0abca7f150229c43bb8a7881f7042484d40298bc603ec3ac805f04420f045a6802901c65b14a81909b21de0424263870b0b2640bcaba8608805303ec11083c100be119c138875902ae00a43b2913f00ca16d4283873d0d4a45ec17c85d1115a22ac3f6883b2722458494d95b30d8e45cc6e6865d08c9055e5a683c10442056cb1192fd0052426c08384c70e16164c32540fb8bc61b1c10580fb0782078c2da805f095a56cc75c81568417078c2da820a83c7178c3b283c10312017caeb86c702af034c23341019c4e38b41138dda81a70ac415b80490149017e004805f2a7102e6160815680bf002402f80b9058210140b2810107660604444851701a602c40dd86a9254d0406004805f017205943548101254d02e601080090d5a017c0b287630eb216d43548735254e1314263800101c609342e280b910e25994553416581de09ac1ec405f8042002402f95a92c2613141a385f31f8a3e542ab820f164902462da929b06ca335a02fc1e300be002404880ab04560edc1d680a500ee573a09cd23d0271017e01086ad0042002426383470eb21d8c02f8b2502ca131426184050b8a21c446e83c50d1a2a9c211902f15c610b48b483b106f9059602f875900422c8c2ca84c70c7e2bd205cca81155642b457c405fab5e0024202822500121014216802100120d1c3ac87630b72066c592837b0b563e541b685c5031e21cc37e80090b7248fc05c822d040e00841a3819b1f2a1d64261840500020e1c293805f05460a84362816505ca13ac06084dd06922a3202fc6c50d8e017c1594387895a14ca1b6c021098d0d1e004834706da55cc010838706da56a42628b07162e17cc1e4436d80421b4c1a383870be60db21bdc41d06f50d1e004834724e60d1c01083872b5213145838759162e0f2692c85c510e648f42b785a6868f0f241a380ab01210f260049233068d0f16556956d08422a621d6c047087e581a1c3c51d00110df611b85b51596504c1bf853c827354fc09c437b88422b52124c24922c90d9694d897886bb1cb4b22435b880a55521a4c7c10f06177c57643478eb2008424e42579e320b0414d82570c364c4c0498b5101610c9e5dd875b17790c8e73c8e9528be3102181cdd30eb6374217ec55304e50bae691875b1a410b0e3ad829c817702ec29c429d987e37ec3988e9484fb36cc11a8c9e84e7397c3ad8e5c84df1d6c73b426d8a9e3992095c12b0eb62eec2a78e80804300840f1d5390011055e13081a902ae0fa2010c02100123eac0f140218012008413681e304de0406202927524ee49cc16081010b6a1aa494093d92762) (q (ReplayFast.packedGroup 6 0x6f41f480fd04f5036e2c980d10a92109c2d585c510e223741ed95110a92109c63d8dbd0dfa16ac2e2887111ba10843a48cbb07b621dc3cf8873247a101c2308c8707f21ce418b867702aa0ec406d80c1087a023413e40db8b4607e4173813705be096ca0d40cb858a03442c98549084e03442c985ab0b8a21c446e8f5115ea2a9ca88840703ba1272036c4330b2616ac2a485c510e223747a8818d058a032c06d844d08660634a8885ab0a92164c2e2887300da159c61f40db8b2616ac2a485c510e223747a881432b460f146a840cb8b26171443987c101b609640658a8508a22b420c6c4330b5615242c985c110e223747a8818d181e387c0a18af4831b08c4202842d08660ec4a88929f0a92164c239818d02860a720c6c54917f60c5c0c644738a9216ac54787bb15d510ce16280d084630b1406885930b5615242e2887111ba3d44213823108662a740a18c9284635444553823108e5120692a93c088cb13347024461997632ac1e48c86889b30442ce8be08867109c7a88bc4884f108c48743db9ea232421e2c593073e22e443987c1204e14dc67b84511afd0e7e2408e8a8727107c48742c5858a00ec02f83539ad20bfe18f8b0e858b002401d8e36833f0fc42cb85ad082a067c2e285e9089a4732010c08b073e06ca004c0090042055c1624021804200ec13742c5807639e2136cc2720c237ba010c00902ae00ec73c80210b7200ec16285230336081c3f4815b072a2e9c2d585c710ea1ee401d826d161e06cc0458d1124661922162c5ab00be00ec5878d692b46309a010c00902ae00ec73c82ff007616ac16288710076017c0048ca5080e23747af84650dfa008217fc03b00be002458785ab05da35a4ad18ca51852253c23442c588b6171a127c329043a0d3201dc009253e00ea065ca8520c22b02036c7c10b2601b41278bec80db1454265403b80762d1c00482c50b5a00ec036875900be032a162c2c500760c9a17ecb67204e2cd2162c03b00be16b4065cb670b3a2eea01dc03b0eb2002494e80cb0b7600ea065c03b0eb2002494e80cb04fe00ea158c6a32c81032e00480cb0076017c2c9824d05620b1417f8e2102be106c17e42ff8b261d6c2118e1f02be0bf617e8800858b1d64b68831d05d50ac612687590b2610cc21a83d708060e5418e82eb076214e43ad8c3f1bf6387c29b832b2cee1efa126cd810eb635fa065c5f30077093401d82c501960ac465d42c580be00ec633424d954e00ee01d805f0b2616b416285c710e221f491c882305fe16b497780092cf2093420a8647063e19bc69b42ff807616dc2ea8008858b16b42c985c710e248e4977803b001259e457a4227895215ba0d2c353160500ee2c983c5007621cc91e805f19f9018e2d58c670ace32ea01dc873247a017c2ad81a50eca21c491c85ad25de21dc41f88dd05fe017c0048cf916ca55b47af815b01c61a3437e8227058a093401d8063266e0c7c2308d49090e351a162d57f0726109c130840b2bf25a32113c87d104621cc91e805f0012089c27396e72afe0b141d38aba834b0bfc02f81a510e648f42ad41a5880e0024438923911ba017c67c8f5f12a6056c37e82c707b60692232c953058e23747af86fd247233e40ad8407034b0694a3d43db92a60b1c203805f0b4651ea17fc59305fe0f167cc85ad0b090bfe02f88730f820bfc551846510d2143217fc8712472017c06f85ad05fe0f1420a82030eca440408284ca878b0bfc43987c100be33da17fc873247a017c2ad887100be037c00484ab25a221c44a983d7085a237491c83db05fe16b497780df078912ae4a983d7085a48e446e83db05fe16b497784ab00be0f161e284e315920a8405543c58b5a5444aae80ab159209641e24585969e171a2bec003017115eeab28e1e8ab7156c74a41ab9bf6559469f41a58ac618ea0cfc3f10356067c4d587bf034a21aa0d5c5cb07e2067c0d589aa8adf2d3c7cc456b90e61f044cf4427878e460421383a526c1156eab28d808a9f0fe4196867f1ad914de83090271a7d12a62d68f98849f41848138d4282af16dc2ea40918c62093a010c5b503be130c2d181570a6e14cc00084a880130024b09809106060024b0980910042017c2a745539d7a409c6c1454f8be60c4c6c045398b5a388462091fd25dd14b60eb959707f61f1a275c4210e4a5a9a010c09109d600843ad8529862635fa275c5cf012302442758db88a4716e40cd8e668a3f2d6cacb44eb812213ac1898b0e89d7017c6b444c78b2e309a262d61319791306b098c408563164c158409181220024260809100be164c2d585c710e648f4247cdd12aca34ca12cc56510e61f0427540db9586159c57b409180be0244263831316ce154c6b14091891e036c00496130b6a017c12c8407247e56bc23394710ae60242247c593098a131c229848e898b0024b09805f0b261314229831318cd131602f84c5159e159c59140db8012584c2da853f01b6096427ac19b0ac509662b288730f82017c27a851f0626096228fc3130a19145628a8beb048e350228ac7c128be2fa2286cbe9028635fa27ac05f099513ae813856715210f1654288271581036e1e280da89cf2c8cab28ac2896f2c9cab28ad2878b0024203805f0ac6055e0ef85b50b464894a3d80010922139a06dc53f0aca21cc91e87c10012584c02f859301be) (ReplayFast.packedGroup 6 0x84324406d823a008416281011cda01b42ca8cdd08be13ec6f84101ac26032a07cc0c501f2027406540f9a6c60b1401080f91cda01b603688712472040208ec66f0195040671b8351194903e69b18021058a39b40368873018a309c1b480f8818b4d8c1628021018a39b2065c0cb0b2a008473b40cb823a008473c81350202008416284170b5610940ef87651cda15240368839155a21cc43e86fd0e061a3491e88231cee383c2b483f308565abc6f785e90db619dc2058331072a1b241af8ead0196527209ac0211cf2040409a8021058a39b4036887111ba38dc7a895111c1d052e1e48e64826b00841628e6d084e329471b81590c91040601084c702021094010814b058a00840808c271cda39e40f1806d10fa208c68288730f824184b08923d0a92105c1d68839155a0e9c37f870102c60eb41ca8e771c1e344409a87370662560c6b4416393b237c419687370cd2135a09acf33065a21cc3e0880c820300842638101023b00840314101804210cc0628e37184e01b4439887111ba39e47a880f9880639dc2278e0e818b01b443987c104d9018e1378e788043018c0108759058a0a0c76f87611d16164c1bb8cba8043018c3ac80211dbe031206dc4052c2d031601080630eb24a7416280c501a215240318593193202dc11a8daa818b584c01040bf8d521d1205ccc3f0eb63102038c40d03c20b0405c402180c61d642c982c504fe03442f992990b5215242e188730f820c8c2a485a90be6170c43a87b904fe1d643ad82c30cea201c70f802105d501b62d488f480c701b405f806300e20a2c2c982c501a215242d485c510fa208c439923d013a4d9c68281ab0c8e104c2478f691e6e0e242bd80da80db02fc03180710b2601b452d82c501a215242d485c510e648f404e80c515c6374435a82511b7d01c603680bf00c6164c16284330b5215242e2887110e648e491e835119fa164c20685490b521714438923906a2077c03885f118f5036e6bf864d1a9d03162a485a90b8a21f441180c501b60c6459140db863207d2062c4130c8e0c540628135019b0c6457540c586322aea038c5490b521714438923906a2040465d406d80da02fc0318593058a03140668c350b5215242e28873247a036c94f807081b70c445f440cd873e22e443987c10b2619bc29b40c58b26031461a85a90a9217144388873247248f41a881f8818b067c062856b117103160cf80db095e318a038cb3917b901b605f8063058a01b4068866f0b2616a42a485c510e248e41a8887d104632ec52d816317fa0674603406d81a219bc2c985a90a921714438923906a221cc3e0806d14b60632036c5930b5215242e2887d104601b45fd84130c8e3012036c5930b5215242e28873247a5abc33c88570f8221c439181d700da172c6949061019a031408e84950f4a12fc6c685a90a921714439923d2d5e10ac303887d1046193442283f30e46104c07c8070833b104c32341638b2616a42a485c510e61f047e58b22820316a42a485c510e248e41a88413062a09aa06dccb3033e30da05fc0db036606f40da8063058a164c1c385490b52170c4388805033a103424f809d05161bf405f8dab02c60e1a05fc09d070e152412880bf0c86157437a8101011a437411193ec82c738146f08163092d067604e8593070e15242d485c310e61f0460b819d28be378a0dac1b501b706cc21985490b52036a0dac1b30866018c2c985490b52170c4389239193242140718897036908c6180842e83f32f04ab28bce83d3296c553415182a24e6a0dec1b3160106d664c83931b5506ceb098062834f0e4c571406d83ae12f435881e9024601b20cecd53182d06365e69061190d0586163932880e316a42a485c510e648f4215872310fa208c4228871082610a40d3819d0dd622c426a832f0a060f4c231824b05e201c20aac6db085504de1ee83d706c1032e43692d880c7018c1628425019503e6108821310a2251a06dcd590ace3922067cac5204e2a2a05cc0b90a2e1a2405880af1e7102e6160840d03be49bc17187f701aa02e41f4830501f209ea031c2c500c6032e06885490eca15848d1406380c60b1406580d1164a164c06780db2466348a06dc0cf0b5215242e288750f720084a888e208043058c01040cf8b5215242e288750f72033c2d485490b8a21d43dc8e951bfa348c1e48e830b460f3c710816307321202067c08b1bfa0e940aa81b302c232f2065c2c50196033c06d8c3917da16a42ce8c4281b7154c3e0887311723a32065cb25070e164c2a485a90b8621cc3e0832280db13841e6849280c701b416280d10196036c031929f026d05560aa81b4826f164c2d585490b8a21c446e8f51080e06342ce81372a2248cc6938317198906362c985ab0a92171443888dd1ea214a469a831d19c60f3c6ce41378b2616ac2a485c510e648f40d581dd0792153a031c593058a0344213854900c6036e06d929f01b6032c16280d10b2616ac2a485c510e223747a888750f721fa41ca81370b7a081c0ad8a1b1c1504de1e795110fd20e542c985ab01a215242e288750f72101c09b8ce11b1a022c14b81558366046c0ad8440826f15242de81dd040e15741bf846681b7032c16280d10b2616ac2a485c510e223747a8842701b63244a8882c110e648f420381df0b2632ec64383f90e7219dc94487f701aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc14184869f0c3a1bbc088422b85fa2e9a0c8c3dd03220f9204ac25d291e025205dc0bb0a69088e1118b24816f0cfc94f806380c601c405b9613064d02de0388063007600dc04e826f016e0eac1988b47045648e44b8935d150102de03180b704dd09ee2ca8597166d09be038803b013a2d1c5c99331247208ae43882278b5208e42e340b787565862043c7611775018e1378071006e0c6453e403b81a202dc031809d006e021c02f961300760b6cb09805f083e16b42c9845304562b445428ad307fe0b5491c88dd040608047af82f305f6056c37e8371044d08ae2c98453099100ee01b961300be00ec2f98313049900ee02f8037013a021c2c98453159e00dc2c9809d010e114c01d95350182017c09e9613083e07641dc8403057a09ec3928b230456559213dcb27096e1c8c115c3fd0cfe09ea113c2871585021e15b805f2c26021c15c822b0b56089c54b814318d1089e25795a31551021eb09805f00760ee4928813d2a6a0304a81822710e221cc43b88dd247a1e7c47984dd08420bcc346843d010e07540e585272bdd0ae654183131781018e05b82b92c26018a16dc5ad017209342c485f285730b1401b82b905be49442c782da85bf4d8c16dc453161d0b0e740875b1d050ae604e8ca4856f584c2dd429d969e569a13dc8cf11ae204c3f983292a4e0b6a05bc0b701a108ae65f8c6b095e2f4205bc03704f608ac3b080b7070e35fa115c22b04f600dc14e83870b26114cae9429d84f600dc18c8b0e84f700dc13d805f1ab202de18980b684f70b1413d8557045616b471b866f05aa0d5c725429787fe16b481791cd0b8a4a4400342919e0a0b1213dc037045613fc1a4422b813a00dc115805f068d09669a885c88457027464c420b8972329201bcd8d005309640148dd1013a31ec10585ad1a6600dc5fd827b1a662b8c066c5ad2b4500de1dc8db90b3a1d64b634029819a027463d8dab04b237440148bfb00fe2b8a014c0291e0a36fa014c0290a9a36ca014c3f3082a16b40ec85950e46171412f8873108a1f0491e842b017a1b6c01b8bfb005220346994037872a102c09e90652aa60ca46cd83d307360b4467083df1a6500a620484150b5a16542e28029045621ca003c065000e07aa006c03700190a3e0b5840084f7584c181420b80be1474a88827a819b082c6d540a38a26001204ec0cd014602746c68dab2c4256a4142d54f04f509f694895ac813b09f4b09827d0146033404e8d8684f709ec6e3427d8146032c5bb427b8e3200146e987031b3509de2f6961e8147028c13b851d04f5028e0518dfd014609dc1c3827d00be553c141c719000a1c0c6eb427784ee028c575427784ee028c13d961304f109de13b827d2b52028c06882830b52568c69f427784f609f405187e9077a09dc1898cc285070c4c5ef427d814601c45c2427b814603346f042799bfa1d6c6fd4277861e0c5c560419184660642051c09d014509be0388b9a84db15245cd41399c82151c71540a381460334939813884d70ba457a41399602392c09c842104d6017c137827f04d909be37e850b08c909b62cb90d684d709fc09c85ab2b46356209cd273027109262a08c2c8273305c725813d263215c492495a90e321194002412b856e37fa051c139019a028c135826d01721d6499b80092d8e201c1d5812b0aba0bac21b82491c4109b63ad8c3f0eb61d6400496c701a20eac1748e1e84d7033409c827f0147028c0368b9a814701b459a8a7d0b7a0c4cafe8b672a7257ec91980a284b73d445c54139827208be06583268273032c09c82c501a229f4135822f04b509ae2108597155a36f434786910dfe2eec2d585970b8a21cc3e095a728be09aa09cc0cb058a165c5408bab176a16a42e388730f82517c09c426b8b56165c2e28873247a2ab439281d707fe0cb439b84d30a1d096e2a48bba804337c40108b86827301c45df40cd819a36340668ae3013a03346e88dd302722fecb6e83d104b301c45bb4139828636e2066c139019908b66b6854d1ac504e609c8319045a0f4421280b700da29f2125c7651a9904e618c8b23084a02dc12595d3062a10241c38a8f15760eec09c8b0b10e617e2125c3191646109405b8413045a0e1c02f84090b52445c0d8825f10e60e5409c8a8e845b0c64ae942239d0631047a68d80842735fcad68c3e8423150473441fd83b2057c1ba81fd05ea0bc43ff40e18eb2038413f41f983f242cc8eb8285238d07e60fc8279052242fa0fcd1e504ee43820d5c1ab1d0d078e0cc81e283eb003c0a741e3a9fe10ea0dec3dd076a0e2a0dbc5b5029a14f2099c33702665502012cf4b004906d67d782b883673a4c38c9237000906ae2a58e5a833b10940988df8831b0cc45024131ad66346a096c131028200aa006c00d0259058e1088213102505663818b9282a33d445c9414b96520e84596414788120daa09ac3ff10b504061eb82c728f5001e086800681f310340db40c583be103431e4071820201b4010822d1c6d01b603880cb013a01b2038c021018a0b140688071044238dc6f785490b52383c1f6841108b617a2062c2c5018a0344065802100da16fc0cd8e77029637ba05ec5952d5d01c605e806d01f2008471b81351c6e01c41a94135847a2c3a05ec0cb00da16fc07c81df0e52230c203819b026a0cc41d5828f017a0544a438146826b) (ReplayFast.packedGroup 6 0x65c02c85ad063e2c8c2ce8b0e80b3065c00f866f010e0164a9e9233042648ccaea42138b5a0bb42e28873247a392c72483550b5a27ec2344197803e084c33781970b5a08b46c085c506de35fc1f986131a9d084e00f92331ab1065e2ca85911add04b6ad18b00815321c4309966317c1016602c8acf025a01645478c2f01520fec2d685c510e61f0491e8197101a1ce20cbc059164504b602c82168153496402cc059045a02a4066929f1976319c037cbcd095e329202ccc2f003e016409685ad0b8a21c443987c100de569c0cb822304260dbc1fe963f181d08ae12a84d8832f1d8c403406f97d230bc09685ad0b8a21cc91e87c110e248e402c8403010e007c1dd819701a20d646bf83ff1eb63af461e924d0e720f7419a80c102361b6c33b8d9f06c60f8c132823300dd065e00f8403010e0eec99881971b020dbc6a741978b5a08c46a74059825a16b402c831f04a504b694f812d0b56065c115866f17a108ae337829c832f19bc635412d84de319a02ec12d1ae901665f4807f1ab1007e00f933700b9007e00f8b23010e01740a2822b00b2007c58083b90a7e536436d929f032e2a9c2d68f950501017600f925900b1007e00f933700b908be7e2813880bb021c00f814500b214fc1158197045e16b402e83b929b21b6c14395a3187d0a1e2ca8281a54627a202ec66f0eca037c02e8c16832f08ac0c68d58807316542cb8bea803f016429f822b00724a7c0438287081604f414095d5077249449528439059210c42b9857126f6065c00f83dd168a23a2143c059045e08b42d695a3015104b62a08d6c80b308ac02c818d16010166096933704564a7c0c6805884df569c5e64239a53e319a02cc059050e16b413782390b5a171443987c117c60a36a2f8d54850f326c62e8bc7095e3252096c22b031a04b4724418da4e6021a096c22f0b5a16542e28873247a21c491c8087007204b4140822b0cde1d946ac89e90db606341ac82870392468a143c281027a564409b80492a1a03642f08f270d520c320c6c0d126620632140c13d08160cc41d782c8825b08bc2d68c2f0b8a21cc3e0812d042509be60c95a71ab504b611785ad185e1714438822b0072094c096826f07fa569cb1f84c084df04b404383b9080616b461785c510e609bc7ad8be884df30bc20d902f01c60da41ee8f2a825b021c1dc84030b5a30bc2e28873247a21c413795a713d21b6c60783310c9e0d7c001812c84df021c6a7833112e20b246c087290259094e6ac8239ab4e305a117c22b010e4a7c9398c98845731c4567831b1575085e94f8aa6816f151c60f408186420c7c5e94039810e02041d783b9072a4a7c05b853f007204f492881cd0b1e056c10b822b08023812115c5ad06f60fcc143414198ce04ae18f8aa6807302dc29f808701020ee41ca822f0b5a04ac0a281cd02b608ac5808059010e05140e6815b0cde1d9406f803901c63112095c22f016e021c04083b9072a575461785ad1dca2b7a05bc08701020ebc1dc8395045e16b405b92510b1e1714439923d025605043378765047105062d685c510fa208c0a082d3145502de05b808701020ee412985570bc6468a129c22f0b5a021c04083af07720e5461785c510fa208c56f90b10cde106c3b2902f047342a40838b00845f021c04083b9253e312a115d44f06f502de0438081077203441d7929f0cde094c05b8c4a842f2a9c64c831f18cd06367008e090b2211942eb40b7816e38144c38e4a816f0c8405b41418b5a10542f483212dcd04760b5837a812b0144aa540818cde23a410b8087031a07540a0924b03a6468c8549181012a047414c8080842f4a7c043818d03aa04f43378216823b060433a811c842f1adc1158216825b0cc4b048161025908ae43987c10455063629f929f0cde48c40c6822e845708ac668422f810e1d9485491810a5608bc0e5815b04720a0414c916f010302048d642398d6e4734211841b19e508be2d68087023605140a0813d185e171443987c1045e0a6414691ad291e457a117ccfb19a2172c0f2c31f151d0636918818c82c307940b0418d810e0634198866f0a7e4a7c3b290a9230209bc0a285570472072c2978cc9231a056c8cb847710f617144389239045e0a0414c916f235a098cb28866684df19bc3b290a9010e063429f929f185e1d948c08c4b052616b42e288712cc6348a0cbd535137e355c0cb423989e209ba117cc4d0b9233d2095d02f2aea106c095422b97b256b455d41599c763d446ff411d81a207bc2a09465063e35b2067c0cf15f902de18d8ace810f02dc08e81592d2e021a0acc0b7067e018c11595c502b249742f18fc082b302dc1c3811d0cde0562115c0b7070e047419f8063246254441db960b02b102de337822f0cde0b1415b8071016e27e45d38bbb095e4cdc59a40b7858a02dc29782b700e208e42e288730f824cdc038822a856f19bc038833f00c60bb405b82c52b960ada05ac1d90b8a21c491c887308462ab40c78b6519f2134c33486310dfe144427c9459016a1232043c08717350ade15b8b470a5e07642e28bbd10e61c94211923d155a063c3188bbb16ce0ff4196873709a619ec303853a856f16542c88bb0850f0fbc6bf427d84fa0db2137cfb309e60d8a12ed47d10e50206040850484b7096c5cf41598a0e1c64002815917790446158840b0322)) (q (ReplayFast.packedGroup 6 0xa601480e3023604b42d6841500fe080c3e687c1099e046c096807f159d04b600f811b0052038c00180df0256318462c8a970192183c3e287c1095a1e7c43990f30216159423d8c5e8257007c095411d82e604ca08dc1e517d102a664a84af1935020647087cd10e604742e24029805235640408029015216b409640a9805204e2040cc170053007c00180290b2e020403f820b1a521f0440f887306320c7c6308c5918ae091c0b685c718d6316c2d4967901a102060c285ad0052165c08d85c68053007c00180df151e063420a80a90d4a0c7c5ef8be50b26114c1658bdd088a0204623958d2b2a0a8401490ee8153007c54780df031a1054001831f17be2f945f683ed0b26114c10d883305962f740408c470d1a0c2c15080a8831b0c7c5e0411b8b2e21cc3e0811b1a51061600f8aa682ef25ac17c883282e3115427e416182b60dea0a2c01f18cd04e600f8c98826f48e446e811d86ce33e2088c0031a7d03fe1cb811c80bb2f3400fc0072c26001c2df872900ba0784001828b0dfa007cad485a3027e0344924929f11864e6cafe958b01e2314491385a9284203d40ad937b009e01449ad82750a0212ec2c1853f14ae14640bb877d2bd621d485582b50221007e003828b0006103c46180ff2b521ca40f0939b2a0205c400f411ba5aa2afa088c6b70b81007e2f5833d216d001e088805d026e3f1408d8007253e553c0a2809c800f001c09b805d1f8a553c28385a9063e117c09c801e800f046c09b805d1f8a16f4aa78007040e05840ad8af506560e5c3ba416195fa0694afb8af08237360409b805d02363f1418f8e4a823704dc02e8fc515a62c14188811a828b356401d8d4e826f051409b85a90006058469f8acf048e35a20b0c59700062b4c6b58d4302b309142e3414597d204de09b85a92b460514aa78507001a0c920a2c1370b52568c6204137959e2c940038a8f026e075c7a888e109d64a7c5714137aa9e2bd208dd29f15cd03b62a38b0a8147000c602405dab52028c06885a9253e3a0473280ed11b22114733811b00ba1702076d5651ad9028e051939b02b656a4068828b0dfa3ba43be887507b1028e0518b1701da0c4c6b640ed81464a7c58b80ed0b56046e6978db70b3a3702076cd710626370a051c0a3253e03b4088d5a901a103b604e954f0a8216ac2c885c1010a21c446e80cd9ea2387a051d5a901a216a42a0929f09420272037d5a12c9d01667a88c0e80773d44915816c80530e5c607401f8b8221c446e8e490ace0162006c703181d001e94f809c8007028c0068007067e000c04e801f00de32ea00fc33f019a001e00380a3001b3c140434007867e000c01d80070a8e007c014800d026e2a3c18c8c16801b0cfc001803b000e151c6b14007810e028c78293630146021c782833f000600ec2d485c510e61f04014841f239a059c438902f01da03ac00f80a309a2021c0cc81110622305c2c5800715b6272c506800c8223107c19f808703322fa42c5800703d607b44db800c803f028c19f80871f8a000c01d811126c6151c2018029083e13442d4819902363fac36d801f026e30fc54789e90f964d7200fcd7f17d20ffc00f924c82373f142a3811b026e303c4c384c0826f0564585411ba6c6114c5674111810e028c7e29363067e000c01d85a90b8a21cc91e8029083e13bc043840301463f14268819902223fac36d811b13d22c8a08dcad1150a23bc14b4111883e47340b584ef15ee044447c829681470cfc001809d007616a40518c671976167465240a381460cfc001803b0a0e00a409b811b28ca0c640f7413789fe0c64583411b867e000c01480a309de574c58040a3867e021c09b8003007600a408d80a2826f54f4617411b8a0e017602e831328c9028e19f8087000600a420f80a30076141c27791cd151e056c2ac84388223107c8e684ef02d62a22051c33f000600ec2d48507013a028c7658111026d028e2cb833f000600ec2838029010e107c0518331075e05140ac94651e1a4734439815b0f822b6c188811b1602100c0c241598af24d720a2c5970a0e01742778ace826f0cfc066c003013a319a051c597083e028c09b80cd15e904de2cb850702d6473406694648147107c283805d09de47340b58ac28007028c09b8003253e04aa09bc003032d0446ad38aa68147000c11c405982b238ca00fc8cf11b248e43bf8201000f48e439181d90406058c0034003831a000c82a859502c235fa001c18d082a028c0c8808700b2051400f800308160eec2d688712472080c07182b1026e1a6438c8ab5022106360518191010e01647e285ad031a117c11785c48323016414880a3a6c6007c02c81ff014648e443890548147021c20a8425077616b40a285c90322080c0ad80e30666073c0e582b10aae028404f847101a200ac16386990eca1c64051919683ff4d8c82a818d803e16b40438871247207fc0689331032206347024191877606420ffc8712472007c04385ad00b2063411583590aae0eec0a281cf2496056c0bf80a1040207fc67c802b0836038c70482c70d31064619882551b4658241c596b70056056c16388e303fd058618f8b228007102c1dd81610006515a0a0cd5b17c60a34562413783221bb409b4059a53e01640a0821282c30eec20583311b460584b0494070055084e02c8197a53e007c9198c9880b3) (q (ReplayFast.packedGroup 6 0x860628020832303140cb819103da321a0c8c1910132007c02f80388323031401b8197063206420f7c09915da01fc60341ed81322bac03f8c0483d3296c00f4197ac2603146f04191818a2baa095c0990a8204aa05cc0990172007a0acc0e301a216a49b18099182e2c040ac8e3681c70264162805f003d036604c801f16be569c59740c5813201b40f680e3018a064404c838714fa033c5d78f652c262e6c206831926822ddc16080d90d31038e062819103da584c04c838714fa2cd45cd831916ee089c0d6841106422e4c1a28b56818b07b402f819701c600e620680c503be1a9c9408039285d038e0cb8191013207b402f80d10b5216540f780e303d2171c43e882302da303c1a2832117b107a62ca8099005201fc52d8ca481c707b4160805f01a216a404c8b0f05aa48e434c80e326aa07a20f7c0990322584c0f6805f01a216a42ca8b0103de305a0cbc1ed032e02e40ff8191013207b402f80d10b521654101831917f600a46dc4203832207b402f80d1013216a42ca8a8f15c6104c0d685c6832f07fc04c819103da017c06880cf032e4ab46df8319162d065e0ff81970632080a0cbc1970321080e04c8c7b00fe2fea0cbc099154e065c57141ff81320644b0981ed00be03440678e3d03fe4ab460b42019c6e04b464c41ff8132584c0c881ed00be034458085a90b2a07be0148e36832307b40f7819116460c6452d8dd0832307bc1f6809900be03442d48b23197603fc70f80990632374403f8c3f018a1acc44d8191250107beb098e4883db026400f9613173629f418f8b6683cb0e1c00f41a78b2a02640d340f19822183c7084099acea09fc3ac80992ae6021a04cd613013209e205cc5dd01e10266b3a827f0eb2079494c80992cea0c9c161833f0172054c2b184da83cb07b4b3a81e5070e0934175831d0be507b63ac96a483cb0264b3a82c30be61d6494c80b92d2e07941264099acea09fc16c8098834756bc068409981325a5c00a4099acea09fc0f780d1058a59d405c80d126c6037c2ab95a903da59d43ac85f3049a16ecacb86a90d561efc3e287c92472210446d8099063a2d9417580e3034502662f980c7063a39e46918e951fde00c433f86db01320f2c24d41efacea02e49b196750be659d412695ad0f8221cc0f7827283cb16a40f241edacea09fcb3a830303da59d406587592d4a0c9a0f6c1ed2cea0c5c17541ef8b52151c2e141edacea17ca0f5c5a32d9d07962a0827c83c70534abb802a83b7105c5dd81ad044d073e0368ba6836301b45a341ad87ee21cc9c4887c8353326422e8cba804710843928022834b0ebc0d641978b2a1c8c20a85ad03b20fb44b585c705e221cc43e878f247a208cae88343135504c62128130832309840d4403983b600e20c6d6eb03c505ce1b2855082671054099412580e209ea05ec7610179047e01b8d8a82230b340b94063867e018a065c199019501b60cc806c80e306640384091882617d2032c3f902490176206825680730f741c24029ab42517a00fc0292c2605cc014801f00ba3f1463380391ad206342d685c710e221cc91c88dd0f8248f40888be9135e360461e8423117a2d9467c8f5f023e0194048418d9afe05ce0b9818d032212bc2d695a3161d06460b985ad031a568c591418d831a16540b9802900ba3f145478957023613020c6c02900ba3f1461f4173805201747e2801f02e6584c0144173997a16ac55395a3179902162ab81d480bb01746b680850b5a164402e80031afe17fc69f412b87ee05ca042c01f18ce0176014961300ba02140958a391d023a0c2ca811a8257017400f8caa814716b4ad18c2c810b2c5c02ec01f00ba327c72e85ad0b3a393a02ec0a3005201742c880030a9a04ac11a85910b5a17044388407031a0fd40428dd127be222474a963f1c3d06366fd89e102364f7c6fe412b80061534014801f1976321c04285ab0989028e00f8003154e2bac2d695bf010a2c8a037c46f036d017600f800300ba153464f806f1bd101760c685910a3e01742d680a3010a04aa0c6c01f00062a3c1fd8aa715d605ce2c88129028901be2c885ad00de307a0a2c5ad04ba1712095c5ad185e30fc74095a52c9d00a60148d590052007c64c812b0b5a083a095c0291c6d046e2d6845308d100a60148d69023616b40148593025605142e383ed0b2610542d6887110fa48e441185c9040626ac0ad80e3159e353c1ca83a108a63344a748d32828b164c2d68ee502d905065fc8764825700a4088411b828a00a609585ad05fe164c014831f0006050477283ef13560c6c0b6839515ea06043b7811a82830c7c57540a98b5602a2014c029003e050409f8191031a32c42d681731d1506360c8859302560c7c076818c82e71054ab2817311b214fc42281b0832339b400f8ca51cee16540c685471c9d05067338141031a0c7ca32418d882a16b41f79575239a17142f480e3063e0c6c0ad887d072a208c08d41858a8239920a0c01f1962000c00f8ecb0c2a16a40a04173aaca19fc46792bb24720e5412c41418b8a21cc91e8cbb2aca10ac2fe8c84827319b434a87911155046e0018aeb157605b457a94e92dc1033e30583d88153105c2f440298052046c2cb80a9019e0502054c0290236007c05485ad0b2e5682067d597019d02a60548c5c8267108c20f8dae825b164c229411b982e) (ReplayFast.packedGroup 6 0x28c08e411b82362d1a08ec0c30b56024404c8b670b3a2e9a07fc0911775033e0488b9a81870394048c091019e001c04c801f006a003406180f785d23242067c091000e026400f80350271024601b869b019e030c0068091010248f42118099130e007c00382ed1c1e387c10d95d102561b6c1908dd707be33c2067c0c3012200342118099130e001c1768e0f1c3e381410d92730256375a061c099003e028e04e80068123001c04c801f05820034048809d01460a3c01080991c4637641f981f30e7219dc190865119e5028e0038099003e024404e80a30019027620681df0139028e2d4802101320fb407f8e2080c70b0428b80af00c5024604c801f081a077c0038091013b226c354806281230034010809d24e63f140488dfc813b008404c828f1c11024604c800d00423a0c0678e9480c70b0428b928104c615f405882e2806f29f401b800d000e026400f803503be039c5538aeb130e051c57a4037800e026400f8035001a2a9c20680e7130e2bd401b85a303d6047406a813b04c227c201bc099162e033c591400d81320792003c0210196003401b80210132018c1c380e3000e2dd2031c00d0a0e2ddc006803700420a12006c02101960034051809100c600dc04e8099166a02e61238ba6801b026400f80372b52028c0488063013a553c1c3802101320ba438c8005001a091c70740a394fa00dc0318099003e553c1358386812300dc048800901a2101c04e8099017207745dd80cf175d024601b80b901220c645cd4091806e02e453e4009ab520022031c0210196039403180e70132007c9508021062e348a031c063014500a604c802101c603442d485951cf200a462040638632039a021c021188100de01b8c7b006e010c0318091179a03ac0618021019629ba075c02101962d2a062c099168224fc64040c3813201b45a18247167d010e04880370186010c04c801f070e16a42ca8099194a00a45e640c3806e32ea048c037012202640d840918122010c01b80c31f8a0c6406240c39976026400f805f070e10842ca80991d960c640c78c990e0622246484091806e04e2021caa7006f02440758043018607fc1078037004202645ff893f16f5030e07b804395c6024407580430402049c0ff80991f2a13442138a6d018629e2093c021019629fa075c5ad0132007c1c380eb006e06442118dd10b2a04ac2e340eb81d603de04c8091025a03dc73b8099025a112461340f7813204b40108e7881d72b8c048804301ce03ac59140818b5a026404040c387fe1c9420f85ad03b2026416a8163018503ae7ca8099003e0e1c0cc84d1151e242458780c387fe1c9420f85ad03b2026416a923911ba04dc67c8b650e921d1c786832d052e05a407586910d1e1bfc439867d024e137a048c043018602440ff819101322ddc07b84268123026400f840d012104ae1fc87250b5a076404c887110e6237409b8163247a1d243a3832d0e6e1c0437f81118cd21b8c28d40c3818607fa072c0211779030e02180c31f8a0264072812d0132073a072ca7d034e2c8a061c0c3013204b418c8e368187026435680e702ee2c02051c0211c9502460108099003e3f140f5838702662b8c0c889871b5636e46cd8593023a435c19080930dfa237c0be83b52b25010e04c80430122030c0728111014634ba088c20b070d03960ff8037025607a2061c091008630bc04c84ef01ca0d9404c812d185e13bc45987cd0f8204443e988e50b5a107c3a4868f01d241bc3188725247a076400f83870dfe14243d28e81049228e475e924d1e3a030c30384f68223008461895ad1ae2017c10440e5813215041c3801f06c902460218099012200dc56e8ae52d062a1a048c04301ce0264048801f042d02466178203070d010e048809900da038c068815502d600dc0f681550132261c08880431112366a021c0370132399c0aa8423008636dc4e68da51b8207cc05e842b117a435c33e86790dbe18c428d4043806e108c39285ad03b2026407284bd0a82033ca2c902f239a063c5568dad0cda059c38086ff008505ae07180d1084606120aace67004202640aa80371baa033c6e1415580420264096821109dd024604c80e301a205544c38213042e05ac048421781c6034404c806d00c629ec53980cf14fd084e04c803715ba033c572416b91122bd2048c0e3160e0264a3280911601055607180d1160e008404c820116362b9c593801f019e0f642a0841f081a2bbc43991cd027a48f40b58af9111224c40aa8b04841f0264036803716e2091c595420b806e2fec0958dbe8407107c04c9463075240ba100c09900da00845d58b7b025a2a020c2c099025a03a40c28e67205d04e60108cbc81cb108c39285ad03b202642c88541097a063c8178aad28b21c04072813883db2dcc0678b78824f1f041fb8e9b09a6049a0f4c03701322ff40678bf4832f10fc06840e780422c92021c0e501ce026410d88730b26108c39281d907da02a42698105020e512445284b509d20afc225821f0f1e0d0402141918042374a076c09900060e1c57a816b01da4732062c09904022c02010c66f004216540f48197018a064404e809900da038c5c08a7301a20c7c2d48b5d0052127c2068b2c804300840f4c0c50322027404c81e8832303146438197032207b40ffc0e301a107b620a80c5013200842ca890f1709)))) (q (q (ReplayFast.packedGroup 6 0xd60018007003e025c01a809984324ab4a4240978006007c003805704fe021c7904035803e001c01a8091863e02060018d7a806b000c02b800700120fe40ef840d058200d4040851719720244098946124a61cda048d69104aa0ed404b80ae810f1a9c12a83b52b021484183870f058e0b5c1f2408180ae141c01c407f800632da038c05f00db000c0598b1e80bf000c6fc405780ae007c02cc0031141015e0038003080e141c4448043a7be06ca01dc0032c0500be00193568053000c6e54021800639fa00fc003163d00360018e928013000c74840079c8a000e003929f003e021c00680990006001c2048021005200ec004802f24f623841ed402f80ae002604c801f0006021c0038009007600a42ca8021001a10244c3808124f6303a014c021003e021c0068029005e03dc01dc099003e000c043800724e657140d2402f8b2e007c043800d0132000c00392730846261c0178e0500fe03b2017c14707ce0692014c02100122f3c04c801f010e00344c38003000e00240b28147181d008600f80870132000c20480a30052007c0438099000e000c1609273001200845498bd1183607cc05e86770ca20c845ed40298086026400f808724e600845938cbf00fe393200fc07100be00bc03685ab00b2007c01480990075017e00f80290042032c5c4405980be007c0148387005e016406780a90a8e2dfa02fc01f0052024402f806c812300bc04880b900b1017e0388b7d063e2d7202cc0291bf5007e01480210132007c006805f016a101402c80b50132007c20280a3005d02d604c801f005e02d405b80b980da050c01480070132377403f8735190902de04c801f005200240038de303de1cd464440b5805e001c04c801f005200845778de500fe1cd464540a9870e1524067409180120084014800701322bbc6048de500fe4a7c645406d80522baa02cd45b050500eead18b5c805f00246028029805e00a4036803b00b101b60048090805300a40038099003e101403680a3001a02a493d88e11ea202d4123945b1c1d02d604c801f080a516c57a40a9813239dc1238b228147002400693630b52026400f800700423a5493d8bb880db002400693630b52026400f80211882171c202887111ba3d44a2d8c0e805300bc051802900b207fc04c854903b609b201dc09900da038c05c91168053028c0178029001a026400f8009000e056401d80a9048e01fc70794df194902a62d4800701322c3c16a81370e6a2a9a014c00900422c940148e94814700bc00480a30123024421940a3805e002405b800c8123152459a405980421fea02bc009179900be04c8057005e01642d580910b2e171443987c11aa6028c05480cf018a29f2054c5ab0132165c2e2887111ba29fc5ca95a71ea20e1c5b440a38b5602642cb85c510e61f046a9887d104621c446e8009004203fc0519257075a036412d838681472e745ca83970759024602b802f0145016602b802f0186010a017c0090132007c00680591e1a21c443988dd0f8200bc7a88091019e03c457b40918132003402c8f0d10e223740178f5110e6024492b83ad1c09024604c800d00b23c3443888dd019a00be02c8099001a3c3443987c107ee007c00480210122033c0178b268123016404c800d1e1a21f44118021013238840b68e4a80b300342d480990012010c02c800d00120ba460840598b2a171443888dd00b1015e0488057016a02a2067c00701320e1c20284471e1902d61fb8597000e026405a80c30b560cb42e2867710e61f046a985df018229f494480c5ab4e2d9a061c099104e039205ac597000e026405a85ab0b8a21cc3e08d53177502d61fb8597004202645df893f024203440a2818b197d02a602b80a3801201c459a405780ae02460038099012216ac05480a30b2e171443987c11aa602d420b83ad107206b4556839507421bf4346958116b102d62cb85ab0132171443987c11aa648f400487250112001c5ce8a7701b20cb40a1924d070e1b8c05a929f0189028e05480a3012102a604880a9018602640068f0d0b2e001c0678417075a20e40d68aad06420e5437e868d2b023482067c0990152024406182470b2e0034786887310fa208c91e80070b561c9400480891c920cb492686e3016a537c0d440c38132003478680991602105c0d68b228153024406780990b56002400380d3082e30fc9b1825f10722ab419083950dfa1a34ac08bd88123026402180e70152030c1c380d1012256bc03f80ea8187008404c80c28153008404c8a81160a02a449f81a281cf039c04c8043001a3c34439801f000e00847258e950d2e49ec65e832107aa3b8469140ff94ee05b453a40a380120264036812501462cba069c009182d033e0048a8e818724fc5de40a980420264540819f1555010e00480428147105c1f68009000e026441c80a9155a1bf41ca83a302961a34ac040918012008404c8c1b160a3574ad3800700424a7c64e405781323eac00f40378d8e034a004c021019602440438b850186002401b859507da028c048800705da026407180d1007624945c6821b1066015c43987010dfe48f439b81110e7100de04c80090186028c0488b95007610ca004c0ff0b2a030c2d58091006e02642e380cf070e0022067c87111ba028c061809101320542004c0d1019e00242ca809916ce24cc08d40a381fe) (q (ReplayFast.packedGroup 6 0x2bc2dc85071dbe09fc8f791f9224a18cc034846b107a1fb407082772ce614cc29e8ed3031201041ce95e3020a4412070d1f90082023486380ab04e250348ef8077054a09d469286c881af09fcb2c40b98b7207842c68119000309fc00040a380e2005cad480af00da028c5fc81250dea0f042b1817323e9028e03880172b5201b42b1817304fe1d94092955e80e356bc038407b890a1f143cf8041011a03bc064810a80e301c403d80a280e303bc03880092b52032c04c801f0732010406484850f8a1e7c046810b27e21eda051c01f00da4a7c06b95a90196007c94f80a302f602e2051c0e11dbe09fc00495af253e028a070d5af253e00243ac80850147001c08180a281af047c18c80ce81a708f407140a78246034a032c31300c9020e13f8082814716844ca409380fe01ee0428017803e005c2dc807b2b5213d203dc0170fd216e40cd95a900f60edc1be812502e6467a03dc017080e02cc1124065862e02f200ec047008a4a9200bc0d1006a03d4a398901003a046c20385bd0d3a005c0f8401d81ea034401a8407003a004c06b8382803b101c2169473080e03d400e80d501a200d4065929f1186074403d93c1025a028c049810f0b1e03fc07d811301ce106415d82dd0a8a019407083b7086e57e4053855d022d046e07a80d1006a101c00982050abe081a00ec1f7003a15c4afe40f5a8e6034401a8183030e232406880350306061c065815d01ea4a94049937b0aba06541d5811a81eb061c0ae80d1006a032c07a816f023500760f881f725a6007200bd23f002e081a096c0d501ae06849e085a301a200d406580b3023715740c68115824a1222089c40703be044c91f8207022a005c1f485772781044e20385710afe044c9e040838eca020a057c12f0195016609780cb00da02bc08d8007003e04b40438058815f02bc08dc06d023502be09780cb000e01b4006801f025a02441ca8319005202bc03f827f2d2502be12a81791dc253a40de833901e615b416b80ae825f001c1d180708007000cb42412d80060672095c0030355049e0019236824b000c10c411d8006387208dc0032cf502ce00180b28223000c6474103800650da07fc00315e503ee0018ae081ef000c63c40f1800639ca077c0031ce103b60018d9881d7000c70640e780062c52072c0031759038e0018e3481c3000c57440d980062e0a069c0031be5033e0018dde819b000c59940cb80062eda062c00318c9030e0018b54817b000c66740bb8006347205cc003182902de0018c02816b000c61540b180062f5a054c0031a1d029e0018ab88147000c59040a18006391a04dc0031ce9018e33b868901de018a04ac0fb21dd02160018c3a8107000c37a8219237900fe00c803501a200fc04280030dea086405080b680bb000c058403f8d8e00d4068803f00ba072404a85a326d6130c84380832a950256001803f00ba072400c86f504320254051827f243a486c003809b08fe0f8490540a3812a006401a80d1014316dcac3805a812b00fc02e8019006a03443b28141077e028404f82a100b61a9c18383dd058e078a02ec03501a20214001805d0dea086405b875500bb00d4068805d010b4dacac58095210d0176001803501a21d942db803f00321bd410c8085077e028c05486bf00b64fcc01a80d100ba00c405384ad0a6256c411481cc8153006401a80d10146000c10c86f50eca16dc02d93f30a4a029e85291a908fa464a042c7652cf2016a01fc03501a202a401f8003010a1bd410c80b70006086437a8085006a029c06840a9810a00d406880a90aae000c10c86f5016a02de13f91bc816b000c10c86f5014f4bc405340a9800600d406881d303aa060409f967b0161021601a80d1010a02a401fc5a30986155c01f40b18dea08648be4085806a0344054813f010902a6001803501a21bd410c8141014f59ec8be40a3800638a404dcd61063e2c2201fc083007d01f60018e03003d016e02d8079800634c202dc00315fe2b341888ae08083000c72d40198082174c00180410aaa00d40688fc5003201e405a80a908b21bd410c88890d0e0854121805b006a0344053807d00bb04bc0ba81cc80b74f740bf805b111216d423780bb0d42017203ec40d0c3e024c17040798006006402085551f8a02d428e88890dea0864abd821504864f7403c81c903f2346a03cc0030482346a00cc041006a034400c80a3025e01e4049928d0c7606e493b4079803200d4a9680d080330064020803501a222242aa840d0b36099c0538079038e070491281f10ae60354049807d036e078c19d846d016209a404d803880f300640208555014e222413380b68033010401a80d10aaa02d400c406f82fe071403c92250ae620b200cc019111208dc03785732782071c0e280b7886a000c0818d1a816b166c02040a98a3a0102051c5dd081a48940f8829f0c7501768d4916b2312467c3f091b48083000c020876504fe015c160803501a20274354967b0c2e086437a91fb077e0174183404180ae103401a804101a1015e00f804380b2001a01ac06d000637e400180350a0e015c2038042812f000c0d94057911200d201cc0031a3500d60038057006a025c01c40998006386a04bc0030eb209fc07087511c361bcc65b40398006001c00f8099000e007c048803500ae141c01c87650e3200bc91092ad0de9) (ReplayFast.packedGroup 6 0xa020d511007900fe00b803d80da020c010c03d0ab200840368114804300f406880f30041000e092855d00060634065403d801201b4b098bf9007a032c01f808500be001c010834f013100f609286f5025e066432c4039803e02ac047909a805700ac042403585ea00a2019c0330002007a019c05727c6015c94f8057010a001c03f80af0d9e207491c967901a20d44065402b82420392001c6f50006054c89e4025859e14b200cc3c101ad001601c800100320204000803300120ef43f480850032024c01280c71b9e00143df87590ec60bbc168800d06e20262002c001077a00140198009005210bc1eb87e9004a373c3df92390056055c0689331013100ae3df92390f82000400c8103023a00f4006802b19f21bf4b2e8126806700140128001005200e4aae8087001900ae2d988e10f9a1d2c4018b64804b040c03f4005862600ac000c04300da00fc0008103000a0024012803501a2001c01987590ea2017c03f86f3013100d600480250d4e55ac3ac80070067016408880850db203ba012c05900da022404b827f000e021403f800d0b660584012400580b200e404383b501ad00060028557000200cc01a403d81161c8c03680850102008402f807f0132033c08e832b020100d60368009024a006408184350eb21d8c03f800d01c210b43f483eb07ae022cb548736806700041de8038800b000400c800507660ef404b806500521d8c9ef87510d4e0f5c18493b1060d00160198001086a01b400c80d528b60f541c6838f118206fc01c86c7036a0012019c001086a035400084350eb200d4036801900661d8c05693dd047e028a019c00128b60f5c1ea8435007a09547a9856d037e00ca01ec0010032040c06284350dfa1d8c3ac800d2c5a00a201ac03501a1001607f80ec8003039c01c806d007e09c402e8059000202541da81c100823aa48488005213e02ec851803d213201ac31780510aae02d48528601000e0c649fb40b589da139413b84b308e224e45644051824a03d201ec8c12536570c2ab852527e6020a002c1c12122071c844810d00da09c40cc8005214602d484e80510536425c01e94e108ae0b9201ec4d109e200f48524051a14602d484e92cb05650016086827105460aa484c90970f5e00141a590a501860492020c03900ba040c036803f01ce016404a8109020e010402882a305521b0c35e82e52502400448d80288187134401e405181f6030c07f80512671030e88880db22290106083806d007e017405d84ad15924454020910f27a653842f08557127211c205dc03900ba039c02c8095054612b435e891b01850256144909b012a041c88693d322e202ecb4e40eda13a428c05a909e813f037c96a8ac920fe12b407d86c7253a09fc880405d8072017402c809e80bb155c02c806d0392017204fc1c9038a44b40df913f021a01b404f819901a2044c0028513021623049ba839122c245ec04b837305ee50bc07641138ab21344138937d22e6044c8bb82ab22a600f41a5917c822702d48b8930d22fa00f496591528217072402c917282074a7c08180190085040e94f80e082030b4429640ff81fe461c05d919081ff036c020918281f743cc06d90f6807300e400f8321063a00ac00340c3861600a2047c08f00c6030a07bc0df20fd03d637a90a481270ffc1fe8be8804b09fc01286cf01061bf440f84c30c76024a020c4830081023e047804081e7150c02040db88fa010205dc477008102d623a804080e30b04080406780ce01c2054c41903f9024e2d08134811b006c0fa408b8b32168405a4063811a0102027c1e70125008e20280230a3a54e4aaa875900fe002400680392cc203da011c0230cee013c20280ef0052002406482ef0eb256240584023809e022c01181e1080a039409080ef0052167c30780630f7e1f0c1ee88dd0f7206bc0ad80a9076202c618b8038815300a406d8435071e00343ac86fd08421d1c01385af01a1008e07283f70242075c1ca80db086a003407780290eb2183c00487bf004e548406883430b5e008a045c35b011600e2031c7f705c6093c1f4404f83c2101407281210166079c0cc82c10162145c05480630fee0b8c02783e9043a022c194834d0b4202ea031c2c10d12018c0798662809f0b0420292890fee0b8c0dd8e632d12013c1bc814f211d0396059805e81b3581443240cd8132032c1cc805e805f00bc12540b7ad124a1a053c561025645d2001c003019a036409480e48007000c05380b680df1ca438e827f2041000639480008057020400cc0190a3a03d4a9c802b00de01fa015c02b003e03de18b802881eb56a4a9c840528b603563b1809680df1d64004800d2cc20212015d2a1007100662aa8fc52a72101400c8035027a54d492888890772034406a857506b205340158439039601bc0398581066a4d0cac740cfac9e49f425840898112033c1f880b681cf024400340c5818a0c4c07b40e180520c4c04040bd804e025a05cc0c9217102c612a955507ae550a056c5e50bdd02a602f80cb074a00e2051c0a3015a455c14a9152814702ec05e80b1095e02a2038c6352819009e03880a30b46130c00b80b9094601c400b80a30986168c05c849103c20d74ad484a701c21d9414581c327420abc013814902e10386038801700da56a405184c30b46007c05c84a71e120f0425284910196))) (q (ReplayFast.packedGroup 5 0xf1c01c40078002032c03180152152001c3b24013800202cc065802b003a00840118013016e2b22009c023000202cc00e80cb002600ac00c83c70042053c1e096bd0d525a4404f40238002032c01580b3003a0364010c063211258dc88381050476439a00ec03d09a200040658085016600641e3801d005a003c138802b00c6422415382ad2bc6012c895913321ce44bc30280b92a1d00760168271009a011c02a805300c641fc84e90970192031c30890b90f29006600080cb005601648968019008e018c84d4019800202cc02c80cb005644b40468063120d004e0008003004e016405983c100324e6c00980cb0256158403193ed2185006613f802e802f01fc005c01f000a005c014800b0162007a005c01f0196018c00c800b003a0f3c065801f010a008c96a80f6803b01b402f8017005200241fc87230196026419583990151002e00b81fb2d8a007c00c806d000e007411d96ab2bc60f3c03a8077012e00a448d8507032603a4252800b1e36065c2b1401d802e07ecb62801f00da0074042803b0196039487280c900f603c200ed0fb003a4a9422180a48033005c00f81fb007a0064b628021005203a4872805b01a6032423c80848043005c00f80cb00c6001c0184019802e007c0658063000e00640108031818200a4074831909320282010c03d0b46007c00b820d00f1006603680cb003e02140159089016e41fc06480d2802f007c065806d00c6001c3548017010a03940158019006200840199089013e02dcb48907f0012088406487b702be03aa019c01f019600ac072808510ca578c87380c9013603c443380e280431aa4018801f019600ac01088652bc60294873804925aa101430d4021803e032c015806d01ca02140319089016e311c03d80088033007c0658017005601b404280630156422405b803f20fd005e01080cb002e00cc055801f00da00dc13086a900c6006402840378d52007c031830b01fa01b40ae805080671aa4b688255076200c401b4021802e1aa4036801f0196018c3f483c300620064028801d014900662d1815d00e20c2200bc06d000e00841108018800f001cb0980170066008604e807c802f584c02c8021003e1a9c00b80cb00da0f040318039213600c443295e3225a20a40154017800a007a003d61300ad000e0039613253e000c166805a8007000c00380330b7e03e404040078082001caa7806d002e007c06592d501be009c00f802b0ac2018c09590e901b24202020c0072a9e005c042801f0046032a01fc0c901dd001e006803f000e01b402f8041010a219c0044041800e007c0018251012100feaa780ca8007010401f954f2b5e) (q (ReplayFast.packedGroup 3 0x1c8c0598001000a032c07280e1019a59bc006809901021c7c20e832b0049001e005804f0003001c009803d001e0004008804507010006007800700020292007c0150032001c00e82a1000202cc1e080cb0036003c03980bf025615848b2848b0051005600c8007003a0a8400080b3078200f40098bf90eca0054ae2916f087e1244010801b001e01cc05f8035223d00861c08045021e037200ec001019601640538007007a004c2d18001003a16d4030401d80b201bc00c8271000e004c000803d0a0e168c0ef81972996124425284a722e645ec886863300d211ac41e87ed00ce458403b95e30701006602c80010166) (ReplayFast.packedGroup 0 0x1f0002005c00180050a3a02f2002c007010a005c00180090b42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37456 : (runProg 6 (evenMask 217) (s37456,get4 s37456 0) p37456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h88 h95 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z6438,(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z4534 u112 112),Z7735,(R Z747 u16 16)⟩,⟨Z1526,(R Z5117 u100 100),Z1526,Z1526⟩,⟨(R u49 Z2524 49),Z5656,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3767,Z6724,(R u65 Z128 65)⟩,⟨Z997,(R Z4750 u72 72),Z997,Z997⟩,⟨Z1833,Z5236,Z1833,Z1833⟩,⟨(R Z2755 u56 56),(R (R (R Z5850 u60 60) u124 124) u126 126),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4008 u72 72),(R (R Z6945 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1187,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1187,Z1187⟩,⟨Z2186,(R Z5375 u100 100),Z2186,Z2186⟩,⟨Z3016,Z6082,Z3016,Z3016⟩⟩,⟨⟨Z548,Z4262,(R (R Z7443 u16 16) u80 80),Z548⟩,⟨Z1395,(R Z4982 u102 102),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z5507 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z6272,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z6532,(R u65 Z28 65)⟩,⟨Z904,(R (R Z4584 u100 100) u126 126),Z7852,Z904⟩,⟨(R u29 Z1568 29),(R (R Z5155 u100 100) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,Z3817,(R (R Z6786 u16 16) u80 80),Z181⟩,⟨Z1023,(R (R Z4774 u72 72) u100 100),Z1023,Z1023⟩,⟨(R Z1950 u40 40),(R (R Z5275 u100 100) u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z5960,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z471,Z4063,Z7101,Z471⟩,⟨(R u24 Z1218 24),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2220,(R (R (R Z5415 u60 60) u124 124) u126 126),Z2220,Z2220⟩,⟨Z3105,Z6118,Z3105,Z3105⟩⟩,⟨⟨Z573,Z4320,(R (R Z7472 u16 16) u80 80),Z573⟩,⟨Z1424,(R Z5014 u100 100),Z1424,Z1424⟩,⟨(R u45 Z2339 45),(R Z5532 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3399,(R (R Z6312 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z6578,(R u1 Z45 1)⟩,⟨Z932,(R Z4667 u126 126),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5191 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z5740 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3854,Z6817,Z247⟩,⟨(R u93 Z1070 93),(R Z4800 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2107,Z5313,Z2107,Z2107⟩,⟨(R u120 Z2877 120),Z6004,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z499,Z4132,(R (R Z7297 u16 16) u80 80),Z499⟩,⟨Z1310,Z4926,Z1310,Z1310⟩,⟨Z2243,(R Z5441 u126 126),Z2243,Z2243⟩,⟨Z3228,Z6168,Z3228,Z3228⟩⟩,⟨⟨Z601,(R Z4382 u100 100),Z7490,Z601⟩,⟨(R Z1462 u124 124),Z5058,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2456 u40 40),(R Z5570 u126 126),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3452,(R (R Z6346 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z6654,(R u1 Z91 1)⟩,⟨Z979,(R (R (R Z4724 u60 60) u124 124) u126 126),Z979,Z979⟩,⟨Z1765,(R Z5213 u102 102),Z1765,Z1765⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z5788 u100 100) u126 126),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3882,Z6871,(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1142 u88 88),(R (R Z4821 u72 72) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,(R (R Z5337 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2956,(R (R Z6042 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z519,(R Z4184 u126 126),(R (R Z7412 u16 16) u80 80),Z519⟩,⟨Z1356,(R Z4957 u102 102),Z1356,Z1356⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5468 u100 100) u112 112),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3280,Z6212,Z3280,Z3280⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4457 u60 60) u124 124),Z7612,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5090,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R (R Z5605 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,Z6392,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z6494,(R u1 Z15 1)⟩,⟨(R (R Z774 u80 80) u95 95),(R (R Z4543 u60 60) u124 124),Z7753,(R (R Z774 u80 80) u95 95)⟩,⟨(R u93 Z1531 93),Z5126,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z5662,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z148,Z3774,(R (R Z6749 u16 16) u80 80),Z148⟩,⟨(R u24 Z1001 24),(R Z4756 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1879 45),(R Z5245 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2773 120),(R Z5856 u112 112),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4037 u60 60) u72 72) u124 124),(R (R Z7068 u16 16) u80 80),(R u24 Z365 24)⟩,⟨(R (R Z1198 u88 88) u95 95),(R (R (R Z4863 u72 72) u100 100) u112 112),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2192,(R (R Z5380 u100 100) u126 126),Z2192,Z2192⟩,⟨Z3037,Z6090,Z3037,Z3037⟩⟩,⟨⟨Z556,(R Z4296 u112 112),(R (R Z7450 u16 16) u80 80),Z556⟩,⟨Z1406,Z4990,Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R Z5512 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,Z6282,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z6544,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4603 u102 102) u112 112),Z908,Z908⟩,⟨(R Z1629 u16 16),(R (R Z5163 u102 102) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2576 49),(R (R Z5712 u100 100) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3823,(R (R Z6792 u16 16) u80 80),(R Z191 u100 100)⟩,⟨Z1030,(R (R Z4782 u72 72) u126 126),Z1030,Z1030⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5284 u102 102),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z5970 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z478,Z4079,(R (R Z7173 u16 16) u80 80),Z478⟩,⟨Z1254,Z4905,Z1254,Z1254⟩,⟨Z2225,Z5420,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6132,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z580,(R Z4334 u102 102),(R (R Z7476 u16 16) u80 80),Z580⟩,⟨(R Z1437 u60 60),(R (R Z5027 u102 102) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2383 45),(R Z5537 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,(R (R Z6321 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,Z6586,(R u65 Z64 65)⟩,⟨Z941,(R (R Z4684 u60 60) u124 124),Z941,Z941⟩,⟨Z1723,Z5196,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,Z3861,Z6839,Z262⟩,⟨(R u93 Z1083 93),(R (R Z4804 u72 72) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R Z5317 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6012,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z503,Z4139,(R (R Z7304 u16 16) u80 80),Z503⟩,⟨Z1323,(R Z4935 u126 126),Z1323,Z1323⟩,⟨Z2249,Z5447,Z2249,Z2249⟩,⟨Z3235,(R (R Z6176 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨Z611,(R Z4387 u102 102),Z7500,Z611⟩,⟨(R u29 Z1468 29),(R Z5063 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z5575 u126 126),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3458,Z6358,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z6664,(R u1 Z101 1)⟩,⟨Z984,(R (R Z4728 u60 60) u124 124),Z984,Z984⟩,⟨Z1789,(R Z5220 u126 126),Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R Z5801 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,(R Z3976 u72 72),Z6910,Z308⟩,⟨Z1146,(R (R Z4833 u72 72) u112 112),Z1146,Z1146⟩,⟨Z2171,(R (R Z5349 u60 60) u124 124),Z2171,Z2171⟩,⟨(R Z2968 u60 60),Z6050,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z530,Z4211,(R (R Z7419 u16 16) u80 80),Z530⟩,⟨Z1360,(R Z4964 u126 126),Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,Z6226,Z3318,Z3318⟩⟩,⟨⟨(R Z693 u16 16),Z4472,Z7630,(R Z693 u16 16)⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z5099 u60 60) u124 124),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u113 Z2510 113),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3503,Z6408,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z6508,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4548 u126 126),Z7781,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5136 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),(R (R Z5678 u102 102) u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z161,Z3797,(R (R Z6764 u16 16) u80 80),Z161⟩,⟨Z1005,(R (R Z4766 u72 72) u126 126),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5255 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2805,(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4043 u72 72) u126 126),(R (R Z7073 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z4874 u72 72) u102 102) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2205,(R (R (R Z5387 u60 60) u102 102) u124 124),Z2205,Z2205⟩,⟨Z3044,Z6098,Z3044,Z3044⟩⟩,⟨⟨Z561,(R Z4305 u126 126),(R (R Z7455 u16 16) u80 80),Z561⟩,⟨(R Z1411 u95 95),(R Z4997 u112 112),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2330 45),Z5521,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3368,(R (R Z6294 u16 16) u80 80),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z6552,(R u1 Z37 1)⟩,⟨Z923,(R (R Z4615 u102 102) u126 126),Z923,Z923⟩,⟨(R (R Z1655 u80 80) u95 95),Z5177,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u49 Z2586 49),(R Z5718 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,Z6800,(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R Z4787 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5300 u60 60) u124 124),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2832 103),Z5978,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z488,(R Z4104 u112 112),(R (R Z7195 u16 16) u80 80),Z488⟩,⟨(R u93 Z1281 93),(R Z4911 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R Z5426 u112 112),Z2235,Z2235⟩,⟨Z3175,Z6144,Z3175,Z3175⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4358 u60 60) u124 124),(R (R Z7481 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1444,(R Z5040 u126 126),Z1444,Z1444⟩,⟨(R u45 Z2395 45),(R (R Z5542 u100 100) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3428,(R (R Z6328 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z6596,(R u65 Z68 65)⟩,⟨Z959,(R (R Z4702 u112 112) u126 126),Z959,Z959⟩,⟨Z1736,(R Z5203 u112 112),Z1736,Z1736⟩,⟨Z2626,(R (R (R Z5759 u100 100) u102 102) u126 126),Z2626,Z2626⟩⟩,⟨⟨Z268,Z3874,Z6849,Z268⟩,⟨(R u24 Z1099 24),(R (R Z4811 u72 72) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2136,(R (R Z5324 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6020,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z507,Z4164,(R (R Z7398 u16 16) u80 80),Z507⟩,⟨Z1335,Z4945,Z1335,Z1335⟩,⟨Z2257,(R Z5452 u126 126),Z2257,Z2257⟩,⟨(R Z3259 u95 95),Z6190,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z615,(R (R Z4412 u60 60) u124 124),Z7546,Z615⟩,⟨(R u29 Z1476 29),Z5072,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,Z6368,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z113,Z3758,Z6676,Z113⟩,⟨Z989,(R Z4736 u72 72),Z989,Z989⟩,⟨(R Z1815 u100 100),Z5224,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2708 113),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3990 u72 72),(R (R Z6936 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u24 Z1151 24),(R Z4838 u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2176,(R (R Z5360 u60 60) u124 124),Z2176,Z2176⟩,⟨(R (R Z2993 u124 124) u126 126),Z6062,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z539,(R Z4236 u112 112),(R (R Z7434 u16 16) u80 80),Z539⟩,⟨Z1376,(R Z4970 u102 102),Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z5493,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,Z6244,Z3325,Z3325⟩⟩,⟨⟨(R Z718 u80 80),(R Z4496 u112 112),Z7713,(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R (R Z5623 u102 102) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3525,Z6416,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z6518,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4568 u100 100),Z7829,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5146 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z5697,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z165,Z3810,(R (R Z6780 u16 16) u80 80),Z165⟩,⟨Z1009,(R Z4770 u72 72),Z1009,Z1009⟩,⟨(R Z1946 u40 40),(R (R Z5265 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2812 u39 39) u56 56),Z5902,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z455,Z4055,(R (R Z7078 u16 16) u80 80),Z455⟩,⟨(R u24 Z1209 24),(R (R Z4887 u72 72) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2212,Z5407,Z2212,Z2212⟩,⟨(R Z3048 u124 124),(R (R Z6110 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z565,Z4315,(R (R Z7468 u16 16) u80 80),Z565⟩,⟨Z1416,Z5006,Z1416,Z1416⟩,⟨(R u45 Z2335 45),(R Z5527 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,(R (R Z6306 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z6562,(R u1 Z41 1)⟩,⟨Z927,(R (R Z4661 u60 60) u124 124),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z5723 u102 102) u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,Z6809,(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R (R Z4794 u72 72) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5306 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z5990,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z495,(R Z4116 u126 126),(R (R Z7200 u16 16) u80 80),Z495⟩,⟨(R u93 Z1293 93),Z4920,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,(R Z5434 u102 102),Z2239,Z2239⟩,⟨Z3182,Z6154,Z3182,Z3182⟩⟩,⟨⟨Z594,(R Z4363 u126 126),(R (R Z7485 u16 16) u80 80),Z594⟩,⟨Z1451,(R Z5050 u112 112),Z1451,Z1451⟩,⟨(R u109 Z2421 109),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R (R Z6336 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z6636,Z87⟩,⟨Z969,(R Z4707 u112 112),Z969,Z969⟩,⟨(R (R Z1760 u100 100) u102 102),Z5209,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z5776 u60 60) u100 100) u124 124),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z294 u72 72),Z3878,Z6864,(R Z294 u72 72)⟩,⟨Z1114,(R (R Z4816 u72 72) u100 100),Z1114,Z1114⟩,⟨Z2152,(R Z5330 u100 100),Z2152,Z2152⟩,⟨Z2942,Z6030,Z2942,Z2942⟩⟩,⟨⟨Z511,(R (R Z4178 u60 60) u124 124),(R (R Z7406 u16 16) u80 80),Z511⟩,⟨Z1349,(R Z4950 u126 126),Z1349,Z1349⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5461 u60 60) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3264,Z6200,Z3264,Z3264⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4433 u102 102),Z7564,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2499 49),Z5597,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3489,Z6382,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,Z6700,(R u65 Z118 65)⟩,⟨Z993,(R (R Z4742 u72 72) u102 102),Z993,Z993⟩,⟨Z1826,(R Z5230 u112 112),Z1826,Z1826⟩,⟨Z2742,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z343,(R Z4001 u72 72),(R (R Z6941 u16 16) u80 80),Z343⟩,⟨(R u24 Z1158 24),(R Z4848 u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2182,(R Z5368 u112 112),Z2182,Z2182⟩,⟨(R Z2997 u126 126),Z6074,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z544,(R Z4248 u126 126),(R (R Z7439 u16 16) u80 80),Z544⟩,⟨Z1388,(R Z4977 u126 126),Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z5498,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3330,Z6258,Z3330,Z3330⟩⟩,⟨⟨Z722,(R Z4516 u100 100),Z7729,Z722⟩,⟨(R u29 Z1507 29),(R Z5110 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,Z6430,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z6440,(R u1 Z6 1)⟩,⟨(R Z748 u16 16),(R Z4535 u112 112),Z7740,(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5122 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R Z5658 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3769,(R (R Z6733 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z998,(R Z4751 u72 72),Z998,Z998⟩,⟨Z1834,(R Z5237 u100 100),Z1834,Z1834⟩,⟨(R Z2756 u56 56),(R (R Z5851 u60 60) u124 124),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z354,(R Z4023 u72 72),Z6956,Z354⟩,⟨Z1193,(R (R Z4857 u72 72) u126 126),Z1193,Z1193⟩,⟨Z2187,(R Z5376 u100 100),Z2187,Z2187⟩,⟨Z3018,Z6084,Z3018,Z3018⟩⟩,⟨⟨Z550,(R Z4276 u100 100),(R (R Z7444 u16 16) u80 80),Z550⟩,⟨Z1396,(R Z4986 u112 112),Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z5508 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3340,Z6276,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z6534,(R u65 Z29 65)⟩,⟨Z905,(R Z4588 u100 100),Z905,Z905⟩,⟨(R u29 Z1569 29),(R Z5156 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),(R Z5707 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3818,(R (R Z6787 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1024,(R (R Z4775 u72 72) u102 102),Z1024,Z1024⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5278 u102 102),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u120 Z2820 120),Z5962,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z472,Z4071,Z7121,Z472⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2222,(R (R Z5416 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6120,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z574,Z4327,(R (R Z7473 u16 16) u80 80),Z574⟩,⟨Z1425,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2362 109),(R Z5533 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3401,(R (R Z6313 u16 16) u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z61,Z3665,Z6580,Z61⟩,⟨Z933,(R Z4668 u126 126),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5192 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z5742,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z3855,Z6832,Z249⟩,⟨(R u93 Z1076 93),(R Z4801 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),Z5314,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6006,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z500,Z4134,(R (R Z7298 u16 16) u80 80),Z500⟩,⟨Z1311,(R Z4928 u102 102),Z1311,Z1311⟩,⟨Z2244,Z5442,Z2244,Z2244⟩,⟨Z3229,Z6170,Z3229,Z3229⟩⟩,⟨⟨Z605,(R Z4384 u100 100),Z7494,Z605⟩,⟨(R Z1463 u124 124),Z5060,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5571,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3454,(R (R Z6348 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z6656,(R u1 Z92 1)⟩,⟨Z980,(R (R Z4725 u60 60) u124 124),Z980,Z980⟩,⟨Z1785,Z5216,Z1785,Z1785⟩,⟨(R u120 Z2661 120),(R (R Z5797 u102 102) u112 112),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z300,Z3883,Z6873,Z300⟩,⟨(R Z1143 u88 88),(R (R (R Z4823 u60 60) u72 72) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,(R Z5338 u126 126),Z2159,Z2159⟩,⟨Z2964,(R (R Z6044 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z522,Z4188,(R (R Z7413 u16 16) u80 80),Z522⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5470 u60 60) u100 100) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨(R u120 Z3299 120),Z6216,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4458 u60 60) u124 124),Z7617,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5091,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z5606 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z6394,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,Z6496,(R u1 Z16 1)⟩,⟨(R Z776 u95 95),(R (R Z4544 u60 60) u124 124),Z7767,(R Z776 u95 95)⟩,⟨(R u93 Z1532 93),Z5127,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z158,Z3793,Z6750,Z158⟩,⟨(R u24 Z1002 24),(R Z4757 u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1880 45),Z5246,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z5860 u60 60) u124 124) u126 126),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z4038 u60 60) u72 72) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2197,(R Z5381 u100 100),Z2197,Z2197⟩,⟨Z3038,Z6092,Z3038,Z3038⟩⟩,⟨⟨Z557,(R (R Z4301 u60 60) u124 124),(R (R Z7451 u16 16) u80 80),Z557⟩,⟨(R Z1407 u95 95),Z4991,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2326 109),(R Z5516 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z6284,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z6546,(R u65 Z34 65)⟩,⟨Z920,(R (R Z4604 u102 102) u112 112),Z920,Z920⟩,⟨Z1645,(R Z5173 u112 112),Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3824,Z6793,(R (R Z192 u72 72) u100 100)⟩,⟨Z1031,(R Z4783 u72 72),Z1031,Z1031⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5295 u60 60) u124 124),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2829 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z480,(R Z4087 u102 102),(R (R Z7188 u16 16) u80 80),Z480⟩,⟨(R u29 Z1255 29),Z4907,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R Z5421 u100 100),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6134,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z581,(R Z4336 u102 102),(R (R Z7477 u16 16) u80 80),Z581⟩,⟨Z1440,(R Z5028 u102 102),Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3422,(R (R Z6322 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,Z6588,(R u65 Z65 65)⟩,⟨Z955,(R (R (R Z4698 u60 60) u112 112) u124 124),Z955,Z955⟩,⟨Z1731,Z5197,Z1731,Z1731⟩,⟨(R u113 Z2615 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z3866,Z6841,Z263⟩,⟨Z1091,(R Z4807 u72 72),Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R Z5318 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6014,Z2893,Z2893⟩⟩,⟨⟨Z504,Z4143,(R (R Z7305 u16 16) u80 80),Z504⟩,⟨Z1327,Z4936,Z1327,Z1327⟩,⟨Z2251,Z5448,Z2251,Z2251⟩,⟨Z3237,Z6178,Z3237,Z3237⟩⟩,⟨⟨(R Z612 u80 80),(R Z4388 u102 102),Z7515,(R Z612 u80 80)⟩,⟨(R u29 Z1471 29),Z5066,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R (R Z5578 u60 60) u112 112) u124 124),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3460,Z6362,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z6668,(R u1 Z102 1)⟩,⟨Z985,(R Z4732 u126 126),Z985,Z985⟩,⟨(R Z1791 u39 39),Z5221,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2688 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z314,(R Z3980 u72 72),(R (R Z6932 u16 16) u80 80),Z314⟩,⟨(R Z1147 u88 88),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2173,Z5352,Z2173,Z2173⟩,⟨(R Z2970 u60 60),Z6052,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z531,(R Z4220 u102 102),(R (R Z7420 u16 16) u80 80),Z531⟩,⟨Z1368,Z4965,Z1368,Z1368⟩,⟨(R u45 Z2303 45),(R Z5480 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R (R Z6233 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z694 u16 16),(R Z4476 u100 100),Z7690,(R Z694 u16 16)⟩,⟨Z1500,(R Z5100 u126 126),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R Z5615 u100 100) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,Z6410,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z6510,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4551,Z7794,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5138 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z5693 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z162,Z3799,Z6766,Z162⟩,⟨(R u24 Z1006 24),(R Z4767 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1931,(R Z5256 u126 126),Z1931,Z1931⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R (R Z5867 u60 60) u112 112) u124 124),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4044 u72 72) u126 126),(R (R Z7075 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R (R Z4875 u72 72) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2209,(R Z5403 u112 112),Z2209,Z2209⟩,⟨Z3045,Z6102,Z3045,Z3045⟩⟩,⟨⟨Z562,Z4309,(R (R Z7458 u16 16) u80 80),Z562⟩,⟨(R Z1412 u95 95),(R (R Z4999 u60 60) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2331 45),(R Z5522 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,(R (R Z6296 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z6554,(R u1 Z38 1)⟩,⟨Z924,(R (R Z4616 u102 102) u126 126),Z924,Z924⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),(R Z5178 u112 112),(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2587 49),(R Z5719 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,Z6803,(R u1 Z200 1)⟩,⟨(R Z1038 u88 88),(R (R Z4789 u72 72) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5301 u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),Z5980,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z489,(R (R Z4109 u60 60) u124 124),(R (R Z7196 u16 16) u80 80),Z489⟩,⟨(R u93 Z1286 93),(R Z4916 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,(R (R Z5428 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3176,Z6146,Z3176,Z3176⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4359 u60 60) u124 124),(R (R Z7482 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1445,(R (R Z5044 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2398 45),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3430,(R (R Z6330 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,Z6600,(R u65 Z69 65)⟩,⟨Z960,(R (R Z4703 u112 112) u126 126),Z960,Z960⟩,⟨Z1737,(R (R Z5205 u60 60) u124 124),Z1737,Z1737⟩,⟨Z2628,(R (R Z5760 u100 100) u102 102),Z2628,Z2628⟩⟩,⟨⟨Z270,Z3875,Z6850,Z270⟩,⟨(R u24 Z1107 24),(R Z4812 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2144,(R Z5325 u126 126),Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z6022,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,(R Z4170 u112 112),(R (R Z7400 u16 16) u80 80),Z508⟩,⟨Z1344,Z4946,Z1344,Z1344⟩,⟨Z2260,Z5453,Z2260,Z2260⟩,⟨(R Z3260 u95 95),Z6194,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4416 u126 126),Z7547,(R Z616 u80 80)⟩,⟨(R u29 Z1483 29),Z5073,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),(R (R Z5585 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,Z6374,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z6680,(R u65 Z115 65)⟩,⟨(R u24 Z990 24),(R Z4738 u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1820,(R Z5226 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R (R (R Z5809 u102 102) u112 112) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,(R Z3992 u72 72),(R (R Z6937 u16 16) u80 80),Z340⟩,⟨(R u24 Z1152 24),(R (R Z4844 u72 72) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2177,Z5362,Z2177,Z2177⟩,⟨(R (R Z2994 u124 124) u126 126),Z6064,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z541,(R (R Z4243 u60 60) u124 124),(R (R Z7435 u16 16) u80 80),Z541⟩,⟨Z1380,Z4972,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z5494 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,Z6252,Z3326,Z3326⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4503 u60 60) u124 124),Z7714,(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),Z5104,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R Z5633 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,Z6424,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z6520,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4578 u60 60) u100 100) u124 124),Z7831,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5147,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z166,Z3811,(R (R Z6782 u16 16) u80 80),Z166⟩,⟨Z1017,(R Z4771 u72 72),Z1017,Z1017⟩,⟨(R Z1947 u40 40),(R Z5266 u126 126),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2813 u39 39),Z5954,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z459,Z4058,(R (R Z7079 u16 16) u80 80),Z459⟩,⟨(R u24 Z1212 24),(R Z4888 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2217,(R (R (R Z5409 u60 60) u112 112) u124 124),Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R (R Z6112 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z567,Z4316,(R (R Z7469 u16 16) u80 80),Z567⟩,⟨Z1418,(R (R Z5009 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2336 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3384,(R (R Z6308 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z6564,(R u1 Z42 1)⟩,⟨Z929,(R (R Z4662 u60 60) u124 124),Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z5724 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3850,Z6811,(R u65 Z227 65)⟩,⟨Z1042,(R (R (R Z4796 u60 60) u72 72) u124 124),Z1042,Z1042⟩,⟨Z2083,(R (R (R Z5310 u60 60) u124 124) u126 126),Z2083,Z2083⟩,⟨(R u120 Z2871 120),Z5992,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z496,Z4123,(R (R Z7201 u16 16) u80 80),Z496⟩,⟨(R u93 Z1299 93),Z4922,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z5436,Z2240,Z2240⟩,⟨Z3183,Z6156,Z3183,Z3183⟩⟩,⟨⟨Z595,(R Z4364 u126 126),(R (R Z7486 u16 16) u80 80),Z595⟩,⟨Z1453,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5557 u102 102) u126 126),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3437,(R (R Z6340 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z6640,Z88⟩,⟨Z970,(R Z4708 u112 112),Z970,Z970⟩,⟨(R (R Z1761 u100 100) u102 102),Z5210,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2651 u56 56),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3879,Z6865,(R (R Z295 u72 72) u102 102)⟩,⟨Z1120,(R (R Z4817 u72 72) u102 102),Z1120,Z1120⟩,⟨Z2153,(R Z5331 u102 102),Z2153,Z2153⟩,⟨Z2946,Z6034,Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4179 u60 60) u124 124),(R (R Z7408 u16 16) u80 80),Z512⟩,⟨Z1353,Z4952,Z1353,Z1353⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5462 u126 126),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3267,Z6206,Z3267,Z3267⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4435 u102 102),Z7581,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z5087,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2500 49),(R Z5598 u100 100),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3491,Z6384,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z6704,(R u65 Z125 65)⟩,⟨(R u24 Z994 24),(R Z4744 u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1827,(R (R Z5232 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2743,(R (R Z5816 u102 102) u126 126),Z2743,Z2743⟩⟩,⟨⟨(R u103 Z344 103),(R Z4003 u72 72),(R (R Z6942 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1164,(R (R Z4849 u72 72) u100 100),Z1164,Z1164⟩,⟨Z2183,(R (R Z5370 u60 60) u124 124),Z2183,Z2183⟩,⟨(R (R Z2998 u124 124) u126 126),Z6076,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z545,Z4252,(R (R Z7440 u16 16) u80 80),Z545⟩,⟨Z1389,Z4978,Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z6260,Z3331,Z3331⟩⟩,⟨⟨Z724,(R Z4517 u102 102),Z7731,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,Z6432,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z6444,(R u1 Z8 1)⟩,⟨(R (R Z771 u80 80) u95 95),(R Z4536 u112 112),Z7748,(R (R Z771 u80 80) u95 95)⟩,⟨(R u93 Z1528 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3771,Z6735,(R u65 Z130 65)⟩,⟨Z999,(R Z4753 u72 72),Z999,Z999⟩,⟨Z1838,(R Z5238 u102 102),Z1838,Z1838⟩,⟨(R Z2757 u56 56),(R Z5852 u126 126),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4031 u72 72) u112 112),Z6991,(R u24 Z356 24)⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z4858 u72 72),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2188,(R (R Z5377 u100 100) u112 112),Z2188,Z2188⟩,⟨(R Z3021 u60 60),Z6086,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z551,(R Z4293 u112 112),(R (R Z7446 u16 16) u80 80),Z551⟩,⟨Z1401,(R (R Z4988 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z5509,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,Z6278,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6536,(R u65 Z30 65)⟩,⟨Z906,(R Z4595 u102 102),Z906,Z906⟩,⟨Z1606,(R (R Z5160 u102 102) u112 112),Z1606,Z1606⟩,⟨Z2574,(R (R Z5708 u100 100) u102 102),Z2574,Z2574⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3820,(R (R Z6790 u16 16) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1025,(R Z4777 u72 72),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z5964,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z475,Z4073,Z7127,Z475⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R (R Z4902 u60 60) u72 72) u124 124),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2223,Z5418,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6128,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z575,Z4328,(R (R Z7474 u16 16) u80 80),Z575⟩,⟨Z1427,(R Z5022 u102 102),Z1427,Z1427⟩,⟨(R (R (R Z2381 u102 102) u112 112) u126 126),Z5535,(R (R (R Z2381 u102 102) u112 112) u126 126),(R (R (R Z2381 u102 102) u112 112) u126 126)⟩,⟨Z3403,(R (R Z6314 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z6582,(R u65 Z62 65)⟩,⟨Z934,(R Z4676 u112 112),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5193,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3856,Z6833,Z256⟩,⟨(R u93 Z1077 93),(R Z4802 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),Z5315,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6008,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z501,Z4136,(R (R Z7300 u16 16) u80 80),Z501⟩,⟨Z1321,(R Z4932 u112 112),Z1321,Z1321⟩,⟨Z2246,Z5443,Z2246,Z2246⟩,⟨Z3232,Z6172,Z3232,Z3232⟩⟩,⟨⟨Z606,(R Z4385 u102 102),Z7495,Z606⟩,⟨(R Z1464 u124 124),Z5061,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2458 u16 16),(R Z5572 u112 112),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3455,Z6350,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z6658,(R u1 Z99 1)⟩,⟨Z981,(R (R Z4726 u60 60) u124 124),Z981,Z981⟩,⟨(R Z1787 u39 39),(R Z5217 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2667 120),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z302,Z3885,(R (R Z6886 u16 16) u80 80),Z302⟩,⟨(R Z1144 u88 88),(R (R Z4824 u72 72) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2165,Z5339,Z2165,Z2165⟩,⟨Z2965,Z6046,Z2965,Z2965⟩⟩,⟨⟨Z524,Z4196,(R (R Z7416 u16 16) u80 80),Z524⟩,⟨Z1358,(R Z4961 u112 112),Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R (R Z5471 u100 100) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),Z6218,(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4459 u60 60) u124 124),Z7620,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5093 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z5607,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,Z6396,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z6498,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4545 u126 126),Z7776,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5133 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R Z5675 u102 102) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z159,Z3794,Z6751,Z159⟩,⟨Z1003,(R (R Z4758 u72 72) u100 100),Z1003,Z1003⟩,⟨(R Z1894 u39 39),(R Z5248 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2787,(R (R Z5861 u60 60) u124 124),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4039 u60 60) u72 72) u124 124),(R (R Z7071 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1200 u95 95),(R (R Z4869 u72 72) u102 102),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2198,(R Z5384 u102 102),Z2198,Z2198⟩,⟨Z3042,Z6094,Z3042,Z3042⟩⟩,⟨⟨Z559,(R (R Z4302 u60 60) u124 124),(R (R Z7452 u16 16) u80 80),Z559⟩,⟨(R Z1408 u95 95),(R Z4993 u102 102),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z6288,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z6548,Z35⟩,⟨Z921,(R (R (R Z4611 u60 60) u102 102) u124 124),Z921,Z921⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z5175 u60 60) u124 124),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2578 49),(R (R Z5715 u100 100) u126 126),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3825,Z6795,(R (R Z193 u72 72) u100 100)⟩,⟨Z1035,(R Z4784 u72 72),Z1035,Z1035⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5297,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2830 103),Z5974,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z483,Z4095,(R (R Z7191 u16 16) u80 80),Z483⟩,⟨(R u29 Z1267 29),Z4908,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2230,(R Z5422 u102 102),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6136,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z585,(R Z4351 u112 112),(R (R Z7478 u16 16) u80 80),Z585⟩,⟨Z1441,(R Z5037 u112 112),Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R Z5540 u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3425,(R (R Z6324 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z6592,(R u65 Z66 65)⟩,⟨Z957,(R (R (R Z4699 u60 60) u112 112) u124 124),Z957,Z957⟩,⟨Z1733,(R Z5198 u100 100),Z1733,Z1733⟩,⟨(R u113 Z2616 113),(R Z5752 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z265,Z3868,Z6842,Z265⟩,⟨Z1095,(R (R Z4808 u72 72) u112 112),Z1095,Z1095⟩,⟨(R u109 Z2128 109),Z5321,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6016,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R Z4152 u100 100),(R (R Z7306 u16 16) u80 80),Z505⟩,⟨Z1328,Z4938,Z1328,Z1328⟩,⟨Z2253,(R Z5449 u112 112),Z2253,Z2253⟩,⟨Z3242,Z6182,Z3242,Z3242⟩⟩,⟨⟨(R Z613 u80 80),Z4393,Z7516,(R Z613 u80 80)⟩,⟨(R u29 Z1472 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),(R (R Z5579 u112 112) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,Z6364,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,Z6672,(R u1 Z103 1)⟩,⟨Z986,(R Z4733 u72 72),Z986,Z986⟩,⟨(R u103 Z1808 103),Z5222,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2693 49),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z317,(R Z3988 u72 72),(R (R Z6933 u16 16) u80 80),Z317⟩,⟨Z1148,(R (R Z4836 u72 72) u126 126),Z1148,Z1148⟩,⟨Z2174,(R Z5353 u100 100),Z2174,Z2174⟩,⟨Z2982,Z6058,Z2982,Z2982⟩⟩,⟨⟨Z533,Z4227,(R (R Z7421 u16 16) u80 80),Z533⟩,⟨Z1369,Z4966,Z1369,Z1369⟩,⟨(R u45 Z2308 45),(R (R Z5491 u60 60) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3320,(R (R Z6236 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u16 16),Z4487,Z7696,(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5101,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z5616 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,Z6412,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z6512,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4552,Z7823,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5143 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),(R (R Z5695 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z163,Z3800,Z6770,Z163⟩,⟨(R u24 Z1007 24),(R Z4768 u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1934,(R Z5259 u102 102),Z1934,Z1934⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z5872 u60 60) u124 124) u126 126),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4047 u72 72),(R (R Z7076 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R (R Z4884 u72 72) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2210,(R (R Z5405 u60 60) u124 124),Z2210,Z2210⟩,⟨(R Z3046 u124 124),Z6106,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z563,Z4313,(R (R Z7459 u16 16) u80 80),Z563⟩,⟨Z1413,(R Z5000 u126 126),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z5525,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,(R (R Z6298 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z6556,(R u1 Z39 1)⟩,⟨Z925,(R Z4619 u102 102),Z925,Z925⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R Z5180 u60 60) u124 124),(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u49 Z2588 49),(R (R Z5720 u102 102) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3845,Z6805,(R u1 Z207 1)⟩,⟨Z1039,(R (R Z4790 u72 72) u102 102),Z1039,Z1039⟩,⟨(R u103 Z2021 103),Z5302,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2867 120),Z5986,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z491,(R (R Z4111 u60 60) u124 124),(R (R Z7197 u16 16) u80 80),Z491⟩,⟨(R u93 Z1287 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,(R Z5429 u126 126),Z2237,Z2237⟩,⟨Z3180,Z6148,Z3180,Z3180⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4360 u60 60) u124 124),(R (R Z7483 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1447,Z5046,Z1447,Z1447⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5550 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3432,(R (R Z6332 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z6630,(R u65 Z70 65)⟩,⟨Z967,(R (R Z4704 u112 112) u126 126),Z967,Z967⟩,⟨Z1758,Z5207,Z1758,Z1758⟩,⟨Z2644,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2644,Z2644⟩⟩,⟨⟨Z281,Z3876,Z6855,Z281⟩,⟨(R u24 Z1108 24),(R Z4814 u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2150,Z5328,Z2150,Z2150⟩,⟨(R u113 Z2934 113),Z6024,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,(R Z4172 u112 112),(R (R Z7404 u16 16) u80 80),Z509⟩,⟨Z1347,(R Z4947 u112 112),Z1347,Z1347⟩,⟨(R Z2266 u60 60),(R Z5455 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3261 u95 95),Z6196,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z617 u80 80),Z4418,Z7548,(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5078 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z5586 u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,Z6376,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z6692,(R u65 Z116 65)⟩,⟨Z991,(R Z4739 u72 72),Z991,Z991⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨Z2731,(R (R Z5810 u102 102) u112 112),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),(R Z3994 u72 72),(R (R Z6939 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u24 Z1154 24),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,(R Z5363 u100 100),Z2178,Z2178⟩,⟨(R (R Z2995 u124 124) u126 126),Z6066,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z542,(R (R Z4244 u60 60) u124 124),(R (R Z7437 u16 16) u80 80),Z542⟩,⟨Z1381,Z4973,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z6254,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4504 u60 60) u124 124),Z7715,(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5108,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R Z5638 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,Z6426,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z6524,(R u65 Z26 65)⟩,⟨Z883,(R (R (R Z4579 u60 60) u100 100) u124 124),Z7841,Z883⟩,⟨(R u29 Z1566 29),(R Z5150 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z5701 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z167,Z3813,(R (R Z6783 u16 16) u80 80),Z167⟩,⟨Z1018,(R Z4772 u72 72),Z1018,Z1018⟩,⟨(R Z1948 u40 40),Z5267,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z5956,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z460,Z4060,(R (R Z7080 u16 16) u80 80),Z460⟩,⟨(R u24 Z1213 24),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2218,(R (R Z5410 u112 112) u126 126),Z2218,Z2218⟩,⟨(R Z3050 u124 124),Z6114,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z568,Z4318,(R (R Z7470 u16 16) u80 80),Z568⟩,⟨Z1419,(R Z5010 u126 126),Z1419,Z1419⟩,⟨(R u45 Z2337 45),(R Z5530 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3385,(R (R Z6309 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z6568,(R u1 Z43 1)⟩,⟨Z930,(R (R Z4663 u60 60) u124 124),Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5186 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z5735 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3852,Z6812,(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R (R Z4797 u72 72) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),(R (R Z5311 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z5994,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z497,Z4126,Z7275,Z497⟩,⟨Z1304,Z4923,Z1304,Z1304⟩,⟨Z2241,Z5437,Z2241,Z2241⟩,⟨Z3211,Z6160,Z3211,Z3211⟩⟩,⟨⟨Z599,Z4378,(R (R Z7487 u16 16) u80 80),Z599⟩,⟨Z1456,(R (R Z5055 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5558 u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3439,(R (R Z6342 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,Z6644,(R u1 Z89 1)⟩,⟨Z971,(R (R (R Z4722 u60 60) u124 124) u126 126),Z971,Z971⟩,⟨(R Z1762 u100 100),Z5211,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2652 u60 60),(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3880,Z6866,(R (R Z296 u72 72) u102 102)⟩,⟨Z1127,(R Z4819 u72 72),Z1127,Z1127⟩,⟨Z2156,Z5334,Z2156,Z2156⟩,⟨Z2952,Z6036,Z2952,Z2952⟩⟩,⟨⟨Z515,(R (R Z4180 u60 60) u124 124),(R (R Z7409 u16 16) u80 80),Z515⟩,⟨Z1354,Z4953,Z1354,Z1354⟩,⟨(R (R Z2291 u112 112) u124 124),Z5463,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3268,Z6208,Z3268,Z3268⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4451 u112 112),Z7582,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),Z5088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2502 49),(R Z5599 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3493,Z6386,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z6712,(R u65 Z126 65)⟩,⟨(R u24 Z995 24),(R (R (R Z4748 u60 60) u72 72) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1828,(R Z5233 u126 126),Z1828,Z1828⟩,⟨Z2751,(R (R Z5840 u60 60) u124 124),Z2751,Z2751⟩⟩,⟨⟨(R u103 Z345 103),(R Z4006 u72 72),(R (R Z6943 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1167,(R (R Z4850 u72 72) u102 102),Z1167,Z1167⟩,⟨Z2184,(R Z5371 u126 126),Z2184,Z2184⟩,⟨Z2999,Z6078,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4254,(R (R Z7441 u16 16) u80 80),Z546⟩,⟨Z1390,Z4980,Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z5502 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z6268,Z3333,Z3333⟩⟩,⟨⟨(R Z745 u16 16),(R Z4519 u102 102),Z7732,(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5113 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,(R (R Z5651 u60 60) u124 124),Z2522,Z2522⟩,⟨Z3553,Z6434,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z6448,(R u1 Z11 1)⟩,⟨(R (R Z773 u80 80) u95 95),(R (R Z4542 u60 60) u124 124),Z7750,(R (R Z773 u80 80) u95 95)⟩,⟨(R u93 Z1529 93),(R Z5125 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),(R Z5661 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z141,Z3773,Z6742,Z141⟩,⟨(R u24 Z1000 24),(R Z4754 u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1840 u40 40),(R (R Z5244 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2764 120),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4032 u72 72) u112 112),(R (R Z7038 u16 16) u80 80),(R u24 Z359 24)⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z4861 u72 72) u100 100),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2189,(R (R (R Z5379 u60 60) u100 100) u124 124),Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z6088,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z555,(R Z4294 u112 112),(R (R Z7447 u16 16) u80 80),Z555⟩,⟨Z1402,(R Z4989 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z5510,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,Z6280,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z6542,(R u65 Z31 65)⟩,⟨Z907,(R (R Z4602 u102 102) u112 112),Z907,Z907⟩,⟨(R u24 Z1624 24),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2575,(R Z5710 u100 100),Z2575,Z2575⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3821,(R (R Z6791 u16 16) u80 80),(R (R Z190 u72 72) u100 100)⟩,⟨Z1029,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1029,Z1029⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5283 u102 102) u126 126),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u120 Z2822 120),Z5968,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z476,Z4075,Z7157,Z476⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z4903 u72 72) u126 126),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2224,Z5419,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6130,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z579,(R Z4333 u102 102),(R (R Z7475 u16 16) u80 80),Z579⟩,⟨Z1430,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1430,Z1430⟩,⟨Z2382,Z5536,Z2382,Z2382⟩,⟨Z3412,(R (R Z6316 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z6584,(R u65 Z63 65)⟩,⟨Z936,(R (R Z4683 u60 60) u124 124),Z936,Z936⟩,⟨Z1712,Z5194,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z5746 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,Z3857,Z6838,Z261⟩,⟨(R u93 Z1082 93),(R (R Z4803 u72 72) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),Z5316,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6010,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z502,Z4137,(R (R Z7301 u16 16) u80 80),Z502⟩,⟨Z1322,(R (R Z4934 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2247,(R Z5444 u100 100),Z2247,Z2247⟩,⟨Z3234,(R (R Z6173 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z607,(R Z4386 u102 102),Z7498,Z607⟩,⟨(R Z1465 u124 124),Z5062,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z5574 u60 60) u124 124),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3456,Z6352,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z6660,(R u1 Z100 1)⟩,⟨Z983,(R (R Z4727 u60 60) u124 124),Z983,Z983⟩,⟨(R Z1788 u39 39),(R (R Z5219 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z5800 u102 102) u126 126),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z305,(R Z3975 u72 72),(R (R Z6902 u16 16) u80 80),Z305⟩,⟨(R Z1145 u88 88),(R Z4825 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2166,(R Z5342 u100 100),Z2166,Z2166⟩,⟨(R Z2967 u60 60),Z6048,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z525,Z4203,(R (R Z7417 u16 16) u80 80),Z525⟩,⟨Z1359,(R (R Z4963 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R Z5475 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,Z6224,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4460 u60 60) u124 124),Z7622,Z671⟩,⟨(R u93 Z1498 93),Z5096,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z5610 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,Z6398,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,Z6500,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4547 u126 126),Z7777,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),(R (R Z5135 u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2531 49),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z160,Z3795,Z6753,Z160⟩,⟨Z1004,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5253 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,(R Z5862 u126 126),Z2802,Z2802⟩⟩,⟨⟨Z429,(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R Z7072 u16 16) u80 80),Z429⟩,⟨(R u24 Z1202 24),(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2199,(R (R Z5385 u102 102) u112 112),Z2199,Z2199⟩,⟨Z3043,Z6096,Z3043,Z3043⟩⟩,⟨⟨Z560,(R (R Z4304 u60 60) u124 124),(R (R Z7454 u16 16) u80 80),Z560⟩,⟨(R Z1409 u95 95),Z4996,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2329,(R Z5519 u126 126),Z2329,Z2329⟩,⟨Z3361,Z6292,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z6550,(R u1 Z36 1)⟩,⟨Z922,(R (R (R Z4612 u60 60) u102 102) u124 124),Z922,Z922⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5176 u126 126),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u49 Z2579 49),(R Z5716 u100 100),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3830,Z6799,Z194⟩,⟨(R Z1036 u88 88),(R Z4785 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5298 u112 112),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2831,Z5976,Z2831,Z2831⟩⟩,⟨⟨Z486,(R Z4102 u112 112),(R (R Z7192 u16 16) u80 80),Z486⟩,⟨Z1278,Z4910,Z1278,Z1278⟩,⟨Z2231,Z5424,Z2231,Z2231⟩,⟨Z3169,Z6142,Z3169,Z3169⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4357 u60 60) u124 124),(R (R Z7480 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1442,(R (R Z5039 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2394 45),Z5541,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3427,(R (R Z6326 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,Z6594,(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z4700 u60 60) u112 112) u124 124),Z958,Z958⟩,⟨Z1735,Z5202,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3873,Z6847,Z267⟩,⟨(R u24 Z1096 24),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2133,(R Z5322 u112 112),Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,(R Z4153 u102 102),Z7323,Z506⟩,⟨Z1330,(R Z4942 u100 100),Z1330,Z1330⟩,⟨Z2255,(R (R Z5451 u60 60) u124 124),Z2255,Z2255⟩,⟨Z3258,Z6184,Z3258,Z3258⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4410 u60 60) u124 124),Z7521,(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5071 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),(R Z5580 u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3463,Z6366,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z6674,(R u1 Z104 1)⟩,⟨Z988,(R Z4734 u72 72),Z988,Z988⟩,⟨(R u103 Z1809 103),Z5223,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2705,(R (R Z5805 u102 102) u126 126),Z2705,Z2705⟩⟩,⟨⟨Z321,(R Z3989 u72 72),(R (R Z6935 u16 16) u80 80),Z321⟩,⟨(R u24 Z1149 24),(R Z4837 u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2175,(R Z5358 u112 112),Z2175,Z2175⟩,⟨Z2992,Z6060,Z2992,Z2992⟩⟩,⟨⟨Z536,(R Z4235 u112 112),(R (R Z7422 u16 16) u80 80),Z536⟩,⟨Z1370,Z4968,Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z5492 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3323,Z6238,Z3323,Z3323⟩⟩,⟨⟨Z715,(R Z4494 u112 112),Z7704,Z715⟩,⟨(R u29 Z1502 29),Z5102,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,Z6414,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z6516,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4563 u100 100),Z7826,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z5696 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z164,Z3808,(R (R Z6779 u16 16) u80 80),Z164⟩,⟨(R u24 Z1008 24),(R Z4769 u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,(R Z5263 u112 112),Z1943,Z1943⟩,⟨(R (R Z2811 u39 39) u56 56),Z5874,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4052,(R (R Z7077 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u24 Z1207 24),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2211,(R Z5406 u126 126),Z2211,Z2211⟩,⟨(R Z3047 u124 124),Z6108,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z564,Z4314,(R (R Z7460 u16 16) u80 80),Z564⟩,⟨Z1414,(R Z5003 u102 102),Z1414,Z1414⟩,⟨(R u45 Z2333 45),Z5526,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,(R (R Z6300 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z6560,(R u1 Z40 1)⟩,⟨Z926,(R Z4655 u112 112),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5181 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z218,Z3847,Z6807,Z218⟩,⟨(R Z1040 u88 88),(R Z4793 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2022 103),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2868 120),Z5988,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z492,(R (R Z4112 u60 60) u124 124),(R (R Z7199 u16 16) u80 80),Z492⟩,⟨(R u93 Z1292 93),(R Z4919 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z5431,Z2238,Z2238⟩,⟨Z3181,Z6150,Z3181,Z3181⟩⟩,⟨⟨Z593,(R Z4361 u126 126),(R (R Z7484 u16 16) u80 80),Z593⟩,⟨Z1450,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2420 109),(R Z5552 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3433,(R (R Z6334 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z6632,(R u65 Z71 65)⟩,⟨Z968,(R Z4706 u112 112),Z968,Z968⟩,⟨(R (R Z1759 u100 100) u102 102),Z5208,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5773 u100 100),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z290,Z3877,Z6863,Z290⟩,⟨(R u24 Z1111 24),(R Z4815 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2151,Z5329,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z6028,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z510,(R (R Z4177 u60 60) u124 124),(R (R Z7405 u16 16) u80 80),Z510⟩,⟨Z1348,(R (R Z4949 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2272,(R Z5459 u112 112),Z2272,Z2272⟩,⟨(R Z3263 u95 95),Z6198,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4427,Z7554,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5083 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),(R (R Z5595 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,Z6378,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z6696,(R u65 Z117 65)⟩,⟨Z992,(R Z4740 u72 72),Z992,Z992⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨Z2734,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),(R Z3999 u72 72),(R (R Z6940 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u24 Z1155 24),(R (R Z4847 u72 72) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2180,(R Z5364 u102 102),Z2180,Z2180⟩,⟨(R Z2996 u124 124),Z6068,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z543,(R Z4247 u126 126),(R (R Z7438 u16 16) u80 80),Z543⟩,⟨Z1383,(R (R Z4976 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R Z5497 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z6256,Z3328,Z3328⟩⟩,⟨⟨(R Z721 u80 80),(R Z4515 u100 100),Z7722,(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5109,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),(R (R Z5640 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z6428,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z6528,(R u65 Z27 65)⟩,⟨Z903,(R (R (R Z4580 u60 60) u100 100) u124 124),Z7849,Z903⟩,⟨(R u29 Z1567 29),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z175,Z3816,(R (R Z6784 u16 16) u80 80),Z175⟩,⟨Z1019,(R Z4773 u72 72),Z1019,Z1019⟩,⟨Z1949,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1949,Z1949⟩,⟨(R u120 Z2817 120),Z5958,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z465,Z4062,(R (R Z7081 u16 16) u80 80),Z465⟩,⟨(R u24 Z1215 24),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2219,(R Z5411 u112 112),Z2219,Z2219⟩,⟨Z3051,Z6116,Z3051,Z3051⟩⟩,⟨⟨Z569,Z4319,(R (R Z7471 u16 16) u80 80),Z569⟩,⟨Z1421,Z5011,Z1421,Z1421⟩,⟨(R u45 Z2338 45),Z5531,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,(R (R Z6310 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,Z6576,(R u1 Z44 1)⟩,⟨Z931,(R (R Z4664 u60 60) u124 124),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z5736 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3853,Z6815,Z244⟩,⟨Z1065,(R Z4799 u72 72),Z1065,Z1065⟩,⟨(R u45 Z2095 45),(R Z5312 u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z5996,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z498,Z4130,(R (R Z7296 u16 16) u80 80),Z498⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨Z2242,(R (R Z5440 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3216,Z6164,Z3216,Z3216⟩⟩,⟨⟨Z600,Z4380,(R (R Z7488 u16 16) u80 80),Z600⟩,⟨(R Z1461 u124 124),(R Z5056 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2424 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,(R (R Z6344 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,Z6648,(R u1 Z90 1)⟩,⟨Z972,(R (R (R Z4723 u60 60) u124 124) u126 126),Z972,Z972⟩,⟨(R Z1763 u102 102),(R Z5212 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z5787 u60 60) u100 100) u124 124),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3881,Z6868,(R (R Z297 u72 72) u102 102)⟩,⟨Z1140,(R Z4820 u72 72),Z1140,Z1140⟩,⟨Z2157,(R Z5335 u112 112),Z2157,Z2157⟩,⟨Z2953,Z6038,Z2953,Z2953⟩⟩,⟨⟨Z518,(R Z4183 u126 126),(R (R Z7410 u16 16) u80 80),Z518⟩,⟨Z1355,Z4955,Z1355,Z1355⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5464 u100 100) u102 102),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3274,Z6210,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4452 u112 112),Z7587,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5089,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z5603 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z6388,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R (R Z6716 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z996 24),(R (R Z4749 u72 72) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1832,Z5234,Z1832,Z1832⟩,⟨Z2754,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),(R Z4007 u72 72),(R (R Z6944 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1186,(R (R Z4854 u72 72) u112 112),Z1186,Z1186⟩,⟨Z2185,Z5372,Z2185,Z2185⟩,⟨Z3011,Z6080,Z3011,Z3011⟩⟩,⟨⟨Z547,Z4256,(R (R Z7442 u16 16) u80 80),Z547⟩,⟨Z1394,(R Z4981 u100 100),Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,Z6270,Z3337,Z3337⟩⟩,⟨⟨(R Z746 u16 16),Z4527,Z7734,(R Z746 u16 16)⟩,⟨(R u29 Z1510 29),Z5114,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),(R Z5654 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,Z6436,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37456 ok37456)
