import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843))) (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1908873) (lf 9297861658262689251352) (lf 1908873) (lf 1908873)) (node (lf 48933703852103) (lf 8265105225299742343240) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461640) (lf 114358739402766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480971) (lf 1080947480969109528) (lf 10671480971) (lf 10671480971)) (node (lf 1974465) (lf 6641602571436743295004) (lf 1974465) (lf 1974465)) (node (lf 12396716473473078722576) (lf 1130522263658627092) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443662547) (lf 17181376568) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830433718279) (lf 900827139535339566) (lf 47830433718279) (lf 47830433718279)) (node (lf 4362543159) (lf 8265006123018195828766) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1130537657895387172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 7969885260326791331908) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 855771350710796430) (lf 9297861653864642740240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 17180983304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 94568200896536) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 1269883) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980484331) (lf 114359142055956) (lf 16980484331) (lf 16980484331))) (node (node (lf 79724190736521) (lf 900827138327379996) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 8855247889082935050268) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 16845668388) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986896951) (lf 17181491270) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782161559) (lf 1008913530995081268) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 131951999451166) (lf 12953526425) (lf 12953526425)) (node (lf 119311441666201) (lf 1130534360702631992) (lf 119311441666201) (lf 119311441666201)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 7895990169053459496976) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 9298122882434240004148) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218125) (lf 9297978751853001097240) (lf 15906218125) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 1130522262853320712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194343) (lf 91270471270436) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 963859941058854942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8855401011470265925660) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449541) (lf 16846028880) (lf 16443449541) (lf 16443449541)) (node (lf 7852597305) (lf 134155988795496) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301641) (lf 963875879145439267) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 137453853360282) (lf 1130533262130511942) (lf 137453853360282) (lf 137453853360282)) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 12282355879) (lf 8265042144118633463824) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 9298239977124063477814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204107) (lf 711652308504789016) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953444525) (lf 9298167903037351002136) (lf 12953444525) (lf 12953444525)) (node (lf 14966988943) (lf 936833944040112140) (lf 14966988943) (lf 14966988943)) (node (lf 16175194349) (lf 118758396592166) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147925139) (lf 900827139401121836) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 94568603549726) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 16509747227) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 1153029267886997542) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101715094446217) (lf 13423108168) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1130534363923857512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 123158724870216) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 10939990040) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 9297933718055750565916) (lf 1466419) (lf 1466419)) (node (lf 1712273) (lf 1130537656821645332) (lf 1712273) (lf 1712273)) (node (lf 9224480056519836713138) (lf 127556503011396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371463) (lf 1080959579020197934) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 7084369478396991160372) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 7969822176946659196936) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 7895990173451506008088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 1130484879457419272) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 135249863294996) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940489) (lf 1134996726765027356) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 8264961085922410414108) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 12349300792) (lf 1728595) (lf 1728595)) (node (lf 135805928259766) (lf 130855843250256) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 1008925627905540248) (lf 1130512371275055172) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 9002983999846767853648) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 7084360451406527102992) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 138550545711156) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1153049057083326472) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 819734300642795536) (lf 11610988683) (lf 11610988683)) (node (lf 25841409253391) (lf 8265006119719660945432) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513093) (lf 1130537656016338952) (lf 15906513093) (lf 15906513093)) (node (lf 16040911023) (lf 114360215797796) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 1134993975838007326) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134154915823812) (lf 16846094424) (lf 134154915823812) (lf 134154915823812)) (node (lf 1693418338862694456) (lf 134156257230956) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945329673) (lf 1135012667535654947) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 140750777180230) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 9298167898639304491024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 130851279847436) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750411) (lf 810731500307120152) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (node (lf 130856783577286) (lf 16845488142) (lf 130856783577286) (lf 130856783577286)) (node (lf 16175194321) (lf 134151559610406) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 8855220868584682405918) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 2097179) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224653501) (lf 1153030368606601272) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972861642219094152) (lf 1135024762163740707) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 9298167914032467279916) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 140754334580840) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 103364630364300) (lf 7084234350616960499728) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228243487) (lf 7896107279136445759534) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 9297870665461944008728) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 123159664394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712109) (lf 1153011674090078222) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9346855575561) (lf 711654507528044572) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717937171) (lf 7084333436405832597532) (lf 7717937171) (lf 7717937171)) (node (lf 16175079633) (lf 1130494776001740822) (lf 16175079633) (lf 16175079633)) (node (lf 7852564533) (lf 17181474884) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421443301523) (lf 13087653934) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 8265105202209998159902) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 1130537658029604902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 1153049061109858372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 6420241635954756255760) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 8855301945472603127860) (lf 17248559295) (lf 17248559295)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856010252) (lf 95667712540696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 1130493675550572552) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 114359276273686) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 774708756708950046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 8265006121918684200988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 127557845188696) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 864791188510081078) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 9297942734051098345516) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 1130533261996294212) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 1153055660864077932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 98965710602256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259480481796) (lf 7896107283534492270646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 78074720927756) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537279629) (lf 1135014318145765392) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 7896107267041817853976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15839396036) (lf 1130484879725854732) (lf 15839396036) (lf 15839396036)) (node (lf 62129856946257) (lf 130852890460196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004465157) (lf 10603749406) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154915709076) (lf 15838961772) (lf 134154915709076) (lf 134154915709076)) (node (lf 1024123) (lf 135255903092846) (lf 1024123) (lf 1024123))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 8855301941074556616748) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1130531063778312272) (lf 15101321431) (lf 15101321431)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 1908903) (lf 138548129792016) (lf 1908903) (lf 1908903)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 864774695634100248) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174669969) (lf 6715326497336932417564) (lf 16174669969) (lf 16174669969)) (node (lf 130856783495310) (lf 1130531059349127182) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419314385) (lf 108863999754296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537312389) (lf 11543085091) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 1130494776941264932) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 9076734934150581715000) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 972878684850651272) (lf 1080987066810892384) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 7896017207143898185774) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490641) (lf 1130538762775740532) (lf 141302345490641) (lf 141302345490641)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 83572547584016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 8855401021365870575662) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315))) (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 7379472332187444281368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9298240000213807661152) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429788193594314408036) (lf 1153040261392826382) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282388627) (lf 9297942725255005323292) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 1130531059885998102) (lf 14027399313) (lf 14027399313)) (node (lf 16980549861) (lf 129755660517446) (lf 16980549861) (lf 16980549861))) (node (node (lf 100615985504407) (lf 900818892459933748) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 8855446048566051340318) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1130517868027969592) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 9298059832039456702516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 7969885227341442498568) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (node (lf 11611185293) (lf 9297969744653746339864) (lf 11611185293) (lf 11611185293)) (node (lf 128107668971721) (lf 1130512367248523272) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856929839) (lf 135249997512726) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 8265042150715703230492) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564352149) (lf 13288824902) (lf 14564352149) (lf 14564352149)) (node (lf 7986815065) (lf 135254426697816) (lf 7986815065) (lf 7986815065))) (node (node (lf 1253401) (lf 1080963977066709046) (lf 1253401) (lf 1253401)) (node (lf 1007667) (lf 7896017206044386557996) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 140754334285892) (lf 1827027) (lf 1827027)) (lf 3408145))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 8855301925681393827856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1876165) (lf 117659958689846) (lf 1876165) (lf 1876165)) (node (lf 7986798663) (lf 91268860657676) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988677) (lf 13087408144) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 8855401009271242670104) (lf 16040583343) (lf 16040583343)) (node (lf 129756332327052) (lf 1130494775330652172) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657386792662171728) (lf 101166210285606) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 99516071190675) (lf 810742494416699427) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 7084324430306089467934) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 15972917358) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 17181884534) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1130531064315183192) (lf 14967038111) (lf 14967038111)) (lf 3490077))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 1908901) (lf 7084252369413516525592) (lf 1908901) (lf 1908901)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 91268994875406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 900827138058944536) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953428113) (lf 8855148809891132719132) (lf 12953428113) (lf 12953428113)) (node (lf 62127843385361) (lf 1130494775867523092) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818464107210014928) (lf 129754720993336) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 8855256897381701435422) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 1130512369127571492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224555201) (lf 1153052358839484472) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 78074452492296) (lf 140752589668568) (lf 140752589668568)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 10478020865789331144716) (lf 16107044931) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 100067235512366) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 6124994647185017716744) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 85772107743256) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 8855401035659521736776) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 118756785979406) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 1080953530968047640) (lf 11745222795) (lf 11745222795)) (node (lf 1974417) (lf 6715389547731715719196) (lf 1974417) (lf 1974417)) (node (lf 1712329) (lf 1130531059751780372) (lf 1712329) (lf 1712329)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 963865988708352046) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 8855301933377975222302) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 1157563658807279808) (lf 8560181070686570725444) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 999886538786652302) (lf 85771570872336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 9298239972726016966702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 1153011673687425032) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 6641611576436974796824) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877768) (lf 138004682096667) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726061) (lf 118757188632596) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956877) (lf 963859940924637212) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 9297969746852769595420) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 11141341222) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 118761215164496) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1080962877555081268) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 138549069316126) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272265) (lf 1130537659237564472) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8855220860888101011472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1153035862943596552) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940491) (lf 711647910458277904) (lf 9731940491) (lf 9731940491)) (node (lf 130303739076749) (lf 100065759117336) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 1130531058946473992) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192058031) (lf 101166076067876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 1008895937332641822) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9298122869240100470812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564237461) (lf 14496235547) (lf 14564237461) (lf 14564237461)) (node (lf 7852466233) (lf 135255500439656) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346057) (lf 963875879145463872) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130534361642156102) (lf 8389402717) (lf 8389402717)) (lf 3227925))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 9298059812248247402512) (lf 12282290311) (lf 12282290311)) (node (lf 12027736550504384708614) (lf 131953610063926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 118756651761676) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204103) (lf 774708756306296856) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745468561) (lf 123155503644696) (lf 11745468561) (lf 11745468561)) (node (lf 16040730767) (lf 1130531059214909452) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363561) (lf 127554489745446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 86321931657349) (lf 963864884028997667) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 7084333437505344225310) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 16510050422) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 1153030367398641702) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119307280490633) (lf 13422362691) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389140541) (lf 9298122878036193493036) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 1130537662458789992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1138821) (lf 1138821)) (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 8855301942174068244526) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3457387) (lf 84122371432583) (lf 84122371432583)) (node (lf 7181017131) (lf 7379409281792660979736) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 131954818023496) (lf 57729259986953) (lf 57729259986953)) (node (lf 1126030764565946538) (lf 134149948997646) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745353871) (lf 10201096216) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 94568469331996) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 1130538756333289492) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 130855037943876) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 11677319203) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 8855337962174994251806) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 1130522264866586662) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 1153035866970128452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 8855148803294062952464) (lf 1335331) (lf 1335331)) (node (lf 175926223028280) (lf 7379517383576880857140) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 8264925054926368129048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 17181081620) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697043081) (lf 10940022812) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 9297978754052024352796) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761491) (lf 12349038648) (lf 1761491) (lf 1761491)) (node (lf 135805928128694) (lf 134154378182736) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (node (lf 499739) (lf 7895990184446622285868) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1130517868833275972) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 1153049061915164752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 8264952072126085890064) (lf 12148056197) (lf 12148056197)) (node (lf 1459221259681833026) (lf 8265006136212335362102) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1892455) (lf 1153052355618258952) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 900809545336029200) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 8855301930079440338968) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027366541) (lf 1130538755527983112) (lf 14027366541) (lf 14027366541)) (node (lf 1080995317913796782) (lf 118758262374436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15944596496389) (lf 1135014319085289502) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002857884217955877012) (lf 123155772080156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118761350267028) (lf 15570526312) (lf 118761350267028) (lf 118761350267028)) (node (lf 1693418338057388088) (lf 135255768875116) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846101) (lf 1135012670153392192) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 7379562415175108132908) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 140754334302278) (lf 6510338135) (lf 6510338135)) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 1368229) (lf 123154966773776) (lf 1368229) (lf 1368229)) (node (lf 127008023060679) (lf 8855337980866691924032) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 134149814779916) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 878300893584719896) (lf 25840603750407) (lf 25840603750407)) (node (lf 1974447) (lf 6346391615862070296604) (lf 1974447) (lf 1974447)) (node (lf 122059750949006) (lf 1130493675953225742) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177961) (lf 135251071254566) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268876933) (lf 1080958479508570156) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 9297942726354516951070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 2097307) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664527037) (lf 8560226100085774745656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972878684850667668) (lf 14362632278) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1130537662727225452) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 7379382255796850196496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 8855337970971087274030) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547))) (node (node (lf 10268778629) (lf 3342703) (lf 10268778629) (lf 10268778629)) (node (lf 15772000427) (lf 86871619387416) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 9298239994716249522262) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 7969741115451901263886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 774708756574732316) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 7895990175650529263644) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1130504671606538262) (lf 15101206673) (lf 15101206673)) (node (lf 13724936101522781798452) (lf 114362497499206) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 100615582834835) (lf 819754099167117364) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 8855401012569777553438) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 1130538757541249062) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 1153052359644790852) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 12953559225) (lf 9298023803242437673012) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 6715425574329711493144) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013061) (lf 1130494775062216712) (lf 119311039013061) (lf 119311039013061)) (node (lf 16980484269) (lf 118757322850326) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 783715955963707422) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 13154345028) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 129756868477016) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026202252887867526) (lf 900819991971561526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 761883) (lf 1130537660042870852) (lf 761883) (lf 761883)) (lf 3162383))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 9297978747454954586128) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 8265042165009354391606) (lf 1646789) (lf 1646789)) (node (lf 7047274535) (lf 81373255860236) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021453) (lf 9663963152) (lf 11611021453) (lf 11611021453)) (node (lf 11745452175) (lf 8855337958876459368472) (lf 11745452175) (lf 11745452175)) (node (lf 13960249484) (lf 10403020812) (lf 13960249484) (lf 13960249484)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836929063844724740) (lf 13087522846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 1007731) (lf 17181818990) (lf 1007731) (lf 1007731))) (node (node (lf 10330573028832560988168) (lf 13087801408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056371) (lf 9298023798844391161900) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 1130537660848177232) (lf 1843423) (lf 1843423)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 15637880999) (lf 5829873772398985314328) (lf 15637880999) (lf 15637880999)) (node (lf 15503777927) (lf 9298122889031309770816) (lf 15503777927) (lf 15503777927)) (node (lf 7584161895) (lf 82472901722126) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731956875) (lf 864780748853870616) (lf 9731956875) (lf 9731956875)) (node (lf 1581229) (lf 7084261378811794538524) (lf 1581229) (lf 1581229)) (node (lf 1712209) (lf 9932333076) (lf 1712209) (lf 1712209)) (node (lf 17248952553) (lf 114361557975096) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147990677) (lf 11544059948) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1130504672546062372) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703804) (lf 9076770962947600744504) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269787) (lf 1135030262339436640) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441489) (lf 140754334679156) (lf 141302345441489) (lf 141302345441489)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 6346382602065745772560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 130851011411976) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 131956428636256) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429734148749317144620) (lf 1153051256509267982) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1225023080250851340) (lf 819740898585133084) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308953267) (lf 95667980976156) (lf 16308953267) (lf 16308953267)) (node (lf 16175079633) (lf 1130537656955863062) (lf 16175079633) (lf 16175079633)) (node (lf 16980549813) (lf 130855172161606) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 9298167906335885885470) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 1130522266074546232) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 8560226107782356140102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 6715398548333900709904) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013001) (lf 936833943771676680) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503521126143666995246) (lf 17181098006) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 864777994370547742) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 9298059818845317169180) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443400389) (lf 13288562758) (lf 16443400389) (lf 16443400389)) (node (lf 7986815033) (lf 17181638744) (lf 7986815033) (lf 7986815033))) (node (node (lf 13745439023113) (lf 12215148598) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 8264952087519248678956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 9298023783451228373008) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613957) (lf 8855446061760190873654) (lf 1613957) (lf 1613957)) (node (lf 7986798631) (lf 101164465455116) (lf 7986798631) (lf 7986798631))) (node (node (lf 11611119757) (lf 734172511369134104) (lf 11611119757) (lf 11611119757)) (node (lf 16040452239) (lf 9298122867041077215256) (lf 16040452239) (lf 16040452239)) (node (lf 14966988999) (lf 1130504670935449612) (lf 14966988999) (lf 14966988999)) (node (lf 1657386792662138960) (lf 107763280150566) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10268876947) (lf 810742501865848876) (lf 10268876947) (lf 10268876947)) (node (lf 65425170161703) (lf 7895981169550786134046) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 16846274670) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1153022670682914852) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 1130537661385048152) (lf 1826975) (lf 1826975)) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637880997) (lf 7379400274593406222360) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964805) (lf 9298239982621621616704) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145189) (lf 101164599672846) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671497359) (lf 963853888912908312) (lf 10671497359) (lf 10671497359)) (node (lf 16174817453) (lf 9297870667660967264284) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192721) (lf 1130504671472320532) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 130854232637496) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830433718291) (lf 819750800632234030) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813337) (lf 9297978755151535980574) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1130522264732368932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419248833) (lf 1153055657374416952) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 1152999579059339272) (lf 140752589668560) (lf 140752589668560)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 10478164980977407000588) (lf 16107724912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143286557491204) (lf 3228009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279761125512) (lf 6346391613663047041048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 9298122893429356281928) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 127552879132686) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911367) (lf 1134996726496591896) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817425) (lf 7895981168451274506268) (lf 16174817425) (lf 16174817425)) (node (lf 1843409) (lf 1130533258775068692) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 114362363281476) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 9298023791147809767454) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 1130504672680280102) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303352131776) (lf 1153030369411907652) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 6420178585559972954128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 7305658325498614562824) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 7084333434206809341976) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 698134917183275016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175177957) (lf 127553281785876) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412517) (lf 98966515908636) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178546321) (lf 16845684774) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986667575) (lf 127557308317776) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1135006073083625524) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 15101272217) (lf 1130538758749208632) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1153055658313941062) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 9297942718657935556624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8560262102494514708488) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 7379562404179991855128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 1130533257969762312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194287) (lf 107763145932836) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 1080953531370700830) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 117658213859356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449493) (lf 14496784472) (lf 16443449493) (lf 16443449493)) (node (lf 7047159865) (lf 17181769832) (lf 7047159865) (lf 7047159865))) (node (node (lf 48932092846103) (lf 1008911880586788928) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130537660177088582) (lf 6510321693) (lf 6510321693)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 138550679928886) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 127552744914956) (lf 16577847527) (lf 16577847527))) (node (node (lf 25839664226311) (lf 878296495538143256) (lf 25839664226311) (lf 25839664226311)) (node (lf 16174669997) (lf 9298239960631389061144) (lf 16174669997) (lf 16174669997)) (node (lf 14966907023) (lf 1130538755796418572) (lf 14966907023) (lf 14966907023)) (node (lf 16175194345) (lf 129753513033766) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339658901) (lf 1008900880973791267) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505339063) (lf 7895990176750040891422) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 16509788278) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 1153029269094957112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119309428007049) (lf 13423370312) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1130538761970434152) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 86321998758028) (lf 6420151563962208682000) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228309039) (lf 9298023799943902789678) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131))) (node (node (lf 10268778631) (lf 3244397) (lf 10268778631) (lf 10268778631)) (node (lf 7181033515) (lf 7895918115857467949080) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 138551887888456) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 135249460641806) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 13087473688) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 6641611578635998052380) (lf 3557187603) (lf 3557187603)) (node (lf 16174948553) (lf 140747421474836) (lf 16174948553) (lf 16174948553)) (node (lf 7852679221) (lf 134153572876356) (lf 7852679221) (lf 7852679221))) (node (node (lf 84022336846697872777953286) (lf 11678277678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511056563710617616408) (lf 9298059819944828796958) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5973401625) (lf 1130531060959739942) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 9297870661063897497616) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 100067638165556) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 8855220865286147522584) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013063) (lf 10402988040) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177901) (lf 101165136543766) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 10469531676) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 16845832248) (lf 1990867) (lf 1990867)) (node (lf 1112522164304265398) (lf 135253889826896) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6715326495144419672198) (lf 864791188308672547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1007677) (lf 8264925065921484406828) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1130522266879852612) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 1153049062452035672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 8855247882485865283600) (lf 15369412773) (lf 15369412773)) (node (lf 11953940559313576148996) (lf 9298023804341949300790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1153055654153191432) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731940485) (lf 900827137522073616) (lf 9731940485) (lf 9731940485)) (node (lf 11142112669538808283150) (lf 9298023787849274884120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906513037) (lf 140747891343368) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 127554355527716) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 9298239962830412316700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154915823764) (lf 15570264168) (lf 134154915823764) (lf 134154915823764)) (node (lf 1693417238545760312) (lf 17181802604) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846089) (lf 1135012667535679552) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 972891879123910736) (lf 6510338079) (lf 6510338079)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 1515687) (lf 9298239956233342550032) (lf 1515687) (lf 1515687)) (node (lf 118210990497927) (lf 109964048269376) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 135249326424076) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 819738698689306648) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953444497) (lf 6420178592157042720796) (lf 12953444497) (lf 12953444497)) (node (lf 130855843971214) (lf 1130512367651176462) (lf 130855843971214) (lf 130855843971214)) (node (lf 17248952557) (lf 17181229094) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147957909) (lf 1135001672419213347) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 2097275) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975724) (lf 8707800052675719594040) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179345) (lf 1130537662861443182) (lf 123710025179345) (lf 123710025179345)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 7895891089861657165840) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 109962840309806) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 118756383326216) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452171) (lf 6420241640352802766872) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 131955757547606) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662957) (lf 9076626824669780443150) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 44531361898505) (lf 783715955829489692) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 8264925057125391384604) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1130511268676403222) (lf 15101206729) (lf 15101206729)) (node (lf 16980549875) (lf 118760544075846) (lf 16980549875) (lf 16980549875))) (node (node (lf 118207768879251) (lf 864790095440904244) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 9298122870339612098590) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 1130511270958104632) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 1153055658179723332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 105565196386356) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1153029265873731592) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 3473789) (lf 24740152582155) (lf 24740152582155)) (node (lf 15906218155) (lf 7084360455804573614104) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906181) (lf 1130504670667014152) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368016167084) (lf 127553416003606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 810737553727979550) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 105563585773596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352197) (lf 16845930564) (lf 14564352197) (lf 14564352197)) (node (lf 7986913369) (lf 130856380121176) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026205551489900678) (lf 963870381587324982) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007679) (lf 7084360466799689891884) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 1130538759554515012) (lf 1007711) (lf 1007711)) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 100065222246416) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495621) (lf 109963377180726) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 7231790286609372577804) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 10939924496) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 109961363914776) (lf 11745419407) (lf 11745419407)) (node (lf 15839395980) (lf 16845471756) (lf 15839395980) (lf 15839395980)) (node (lf 62129722695761) (lf 135250937036836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182836931262867980292) (lf 783720896249823267) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424767508519) (lf 6641602572536254922782) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 15972810779) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007723) (lf 135256305746036) (lf 1007723) (lf 1007723))) (node (node (lf 10330573028832560971784) (lf 963880282359513160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056363) (lf 105564659515436) (lf 2056363) (lf 2056363)) (node (lf 15101321375) (lf 1130538760359821392) (lf 15101321375) (lf 15101321375)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 1515685) (lf 6346382606463792283672) (lf 1515685) (lf 1515685)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 1153003977508569102) (lf 7584161865) (lf 7584161865))) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417361) (lf 7895918118056491204636) (lf 1417361) (lf 1417361)) (node (lf 62128917192777) (lf 16845537300) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 118759604551736) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 98966650126366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130511269615927332) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224686305) (lf 8781713129760258621496) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 237595) (lf 15033172003) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 9297969756748374245422) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909264) (lf 140754334695542) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 6420169578360718196752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 8855446057362144362542) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 134149546344456) (lf 1990851) (lf 1990851))) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 138553498501216) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177963) (lf 101165002326036) (lf 16175177963) (lf 16175177963))) (node (node (lf 1225023080250851336) (lf 864780749122306076) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206673) (lf 1130538756467507222) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513980596) (lf 134153707094086) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834823) (lf 963869282075697204) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 123155906297886) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509769) (lf 1130531062167699512) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 1153035867104346182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 7084333429808762830864) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1153030365385375752) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888517) (lf 131952334995523) (lf 24740957888517) (lf 24740957888517)) (node (lf 12684992653) (lf 7084369463003828371480) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769540) (lf 1130517864806744072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194347) (lf 7305658333195195957270) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 900809546275553310) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 109961632350236) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 16845946950) (lf 14161584277) (lf 14161584277)) (node (lf 7986683961) (lf 129757942218856) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759301653) (lf 12214362166) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 8855247897879028072492) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130522267014070342) (lf 1826971) (lf 1826971)) (lf 3490065))) (node (node (node (lf 4764852231) (lf 3490135) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 105562780467216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 878287699444989976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 117657945423896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 882790748511567884) (lf 16040730823) (lf 16040730823)) (node (lf 1657386792527921232) (lf 108862791794726) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 8264916051025648255006) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 16375832692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 1153029267752779812) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 1135017068199903304) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1130538760896692312) (lf 1843297) (lf 1843297)) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515657) (lf 7895909108658213191704) (lf 1515657) (lf 1515657)) (node (lf 57729259987013) (lf 131954281152576) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 107761669537806) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 11745239183) (lf 11745239183)) (node (lf 16174653585) (lf 86871887822876) (lf 16174653585) (lf 16174653585)) (node (lf 1513271053890756680) (lf 1130512368053829652) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219))) (node (node (lf 30238650343447) (lf 864786796906020910) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1130533259848810532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304157569248) (lf 1153056756886061112) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269907) (lf 1135039058432458864) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 8264961095818015064110) (lf 16980091061) (lf 16980091061)) (node (lf 140752589619408) (lf 81372987424776) (lf 140752589619408) (lf 140752589619408)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 7896071250339426730030) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7969669054559328321544) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143287027277830) (lf 3309929) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 6420178589958019465240) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 117661166649416) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 10200834072) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475363537040) (lf 8264916049926136627228) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1974481) (lf 1130534358286712852) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 118760409858116) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 1080959575597105187) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130511269750145062) (lf 6510288983) (lf 6510288983)) (node (lf 1157563658807279808) (lf 7969930296323065118788) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 6641539514444890226704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 1153012773199069192) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 7379481339386699038744) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 698136016694919176) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 134150351650836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026940559) (lf 1080971123422527516) (lf 14026940559) (lf 14026940559)) (node (lf 64324987412501) (lf 7084369465202851627036) (lf 64324987412501) (lf 64324987412501)) (node (lf 132506252353681) (lf 12348489755) (lf 132506252353681) (lf 132506252353681)) (node (lf 135805928259798) (lf 129756331606096) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 14564270233) (lf 140754334187576) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 8560262142076933308496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 95667175669776) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 131953475846196) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1153040260990173192) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 878300893047848976) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 1486246156182241290) (lf 1130534357481406472) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16040943791) (lf 108862657576996) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029715) (lf 1080950779504255006) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 8855446047466539712540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443285653) (lf 14496522328) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338862825528) (lf 130857722298476) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 9297978762848117375020) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130538759688732742) (lf 8389369885) (lf 8389369885)) (lf 3162391))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 117657408552976) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 7896107289032050409536) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581231) (lf 131951596797976) (lf 1581231) (lf 1581231)) (node (lf 16040648847) (lf 10403037198) (lf 16040648847) (lf 16040648847)) (node (lf 17248952559) (lf 130853024677926) (lf 17248952559) (lf 17248952559))) (node (node (lf 10537345173) (lf 1008900885470511148) (lf 10537345173) (lf 10537345173)) (node (lf 135802505322647) (lf 8264925058224903012382) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 16846340214) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 9076689898154307928120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828746454143238280) (lf 1080981569252753494) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 140753058881640) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 1335429) (lf 1335429)) (node (lf 103364630364308) (lf 6641512492847125954576) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 107761266884616) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3309933) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 8855148807692109463576) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 9298167937122211463254) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 17181032462) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 734173611149213724) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 6715398554930970476572) (lf 7717953587) (lf 7717953587)) (node (lf 14027399313) (lf 16845553686) (lf 14027399313) (lf 14027399313)) (node (lf 8389566517) (lf 135253084520516) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 11677491246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 1130534359494672422) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 1153040265016705092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 86871082516496) (lf 319523) (lf 319523)) (node (lf 12953575609) (lf 8265006135112823734324) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 7674728314962298044424) (lf 7315693605) (lf 7315693605))) (node (node (lf 765696608578928779) (lf 3391869) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11068532865973856059404) (lf 9297942723055982067736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 16845438984) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980484325) (lf 108861718052886) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940553) (lf 13087506460) (lf 14026940553) (lf 14026940553)) (node (lf 64324987297813) (lf 7896071240443822080028) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 13153894427) (lf 1728659) (lf 1728659)) (node (lf 135805122822326) (lf 17181573200) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7895918115861830975622) (lf 864791194952532022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 8855220876281263800364) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1130531062973005892) (lf 761931) (lf 761931)) (node (lf 3178765) (lf 1153051262549065832) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 9297969740255699828752) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940559313576148996) (lf 105565330604086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1153056753664835592) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293082253) (lf 1008913528579162128) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852390) (lf 105563317338136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906414733) (lf 698136016963354636) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29138736029701) (lf 10940039198) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 134154513055892) (lf 16846225512) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 134156391448686) (lf 2056315) (lf 2056315))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1130522267685158992) (lf 6376054815) (lf 6376054815)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 1368201) (lf 131951059927056) (lf 1368201) (lf 1368201)) (node (lf 15503909063) (lf 8265105220901695832128) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 17181016076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448974183116652550) (lf 819744752580083736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174817455) (lf 6641539521041959993372) (lf 16174817455) (lf 16174817455)) (node (lf 130856783577230) (lf 936833944174329870) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177937) (lf 107764488110136) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339626117) (lf 1135001675037114412) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7896017198347805163550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 2097403) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975676) (lf 8781587028970692018232) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972878684850667656) (lf 14362894422) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107741) (lf 138550008840236) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490649) (lf 1130538762373087342) (lf 141302345490649) (lf 141302345490649)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 9297843639466133225488) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 8265105211006091182126) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 127552476479496) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 15772016811) (lf 7084324427007554584600) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1153022669206519822) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 810737553593761820) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 8855220867485170778140) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 1130512368188047382) (lf 16174948553) (lf 16174948553)) (node (lf 16443662517) (lf 127556637229126) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301511) (lf 878307492533633076) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 117658348077086) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 1130512370469748792) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 1153056757691367492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 8265042163909842763828) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 7674737322161552801800) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3506557) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125901) (lf 7379508360984463310872) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 1130511267736879112) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7896107269240841109532) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449555) (lf 13288128539) (lf 16443449555) (lf 16443449555)) (node (lf 7986913337) (lf 134154915053656) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551422750854) (lf 1008906383028650038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 7379508371979579588652) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 140750642700356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 7379562399781945344016) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 8265105215404137693238) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246853) (lf 9664225296) (lf 10537246853) (lf 10537246853)) (node (lf 12819226767) (lf 8265105198911463276568) (lf 12819226767) (lf 12819226767)) (node (lf 15839297676) (lf 738675560435449868) (lf 15839297676) (lf 15839297676)) (node (lf 1657386792662171752) (lf 17181212708) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 6715389548831227346974) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 15973179502) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 17181868148) (lf 2072827) (lf 2072827))) (node (node (lf 84122774184073) (lf 963880277192015939) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 140751448268880) (lf 1827031) (lf 1827031)) (lf 3473693))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 6715317487938654404632) (lf 1351817) (lf 1351817)) (node (lf 1646665) (lf 9298167925027583557696) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 90169483231246) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956871) (lf 900803493190197272) (lf 9731956871) (lf 9731956871)) (node (lf 1974445) (lf 8264852999531353325596) (lf 1974445) (lf 1974445)) (node (lf 53331750363153) (lf 1130493676355878932) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952529) (lf 127555697705016) (lf 17248952529) (lf 17248952529))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 8264961087021922041886) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224686273) (lf 1153051259327840312) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 98967723868206) (lf 16980123837) (lf 16980123837)) (node (lf 123709958062288) (lf 76974940848136) (lf 123709958062288) (lf 123709958062288)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 122606218043535) (lf 6715317483540607893520) (lf 122606218043535) (lf 122606218043535)) (node (lf 864796144030826654) (lf 9298167915131978907694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819))) (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964965) (lf 9297933715856727310360) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 138554572243056) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 107762072190996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023080250834952) (lf 900809546141335580) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 11007123492) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 135253218738246) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 1008905283517022260) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 9298239963929923944478) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 1130533261190987832) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 7379481334988652527632) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 7969930263337716285448) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652990688889487364) (lf 878285499884830736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906349229) (lf 8264961083723387158552) (lf 15906349229) (lf 15906349229)) (node (lf 7969930299079227113608) (lf 972862740790706184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090799) (lf 9076626829067826954262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 8265105201110486532124) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443400341) (lf 13959913552) (lf 16443400341) (lf 16443400341)) (node (lf 7852597337) (lf 130857453863016) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945346069) (lf 900825489529700416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (lf 3522833))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 7896107262643771342864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 123157516910646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 108861046964236) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 734173610880778264) (lf 1171471) (lf 1171471)) (node (lf 1433773) (lf 8855446045267516456984) (lf 1433773) (lf 1433773)) (node (lf 14027382927) (lf 1130512367516958732) (lf 14027382927) (lf 14027382927)) (node (lf 141303419363565) (lf 114360350015526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537312403) (lf 864785697394393132) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 9297933719155262193694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 16846323828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050675347516) (lf 1153022670817132582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119309428007063) (lf 1135017070347386952) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800657) (lf 1130533264412213352) (lf 53332555800657) (lf 53332555800657)) (lf 3408159))) (node (node (node (lf 9739988966106397196292) (lf 3342691) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908921) (lf 8855139800492854706200) (lf 1908921) (lf 1908921)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 108861181181966) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938911371) (lf 1008913529116033048) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581201) (lf 6420241642551826022428) (lf 1581201) (lf 1581201)) (node (lf 1513271052884049936) (lf 1130517865612050452) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 900815593925050414) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 1130534359360454692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304157569216) (lf 7674737355146901635140) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 8855256906177794457646) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 7969660047360073564168) (lf 843877) (lf 843877)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p32079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ca86bc43b21a541ee3e987de907341ec41c50d5805e15f2869c02f089d4346117865d04bd433e1a785530e59224e3d68659904e211c84642bd887a19642aa846085670af415983d88c2f21a43fe456b8c2e1b2a2b2c56b0aca170235dc7ff0d061b3c41388930d7515fe83188808afb10ec318844e831f15f42dc857e800b014c0c78005010943061ae90c0a19b19642ad8460866f010c00d80ab066e0f62865c0850f5721a43d543738cd201a423a437186e20f1c1b95055845a4152860c22f218143260d981b1001a03ec05050c78ff21ede44f87b6a18b15bc23a50c3801206ba860c65300be097a448c22f026606f41a9825f031e1fec3e4c8910f910d36289905682eb092c0ba8349869a0efc1a450bf8bae11942bb50bd8ba217da85dc1670a9942e628890b78ba617ea85ac515215930ce85a8c3307da2ed285ac3e307ba0f7c5df41b5836a3a740e48ef4836b071c0e68ea2836306d400a81b0a1673d5c76b832f1d5542c620585cd1ce542be09b8176a15b168c2fb50ab916a201644d8804a1530a2416850a78c920942852c53d0b81428e05480dca1431bfc38e43c38dfe191438e422787860ef42ea8226a13f0404012436386ca0d8c1ec509d8c9205cc1284f6f88320daa7b6c137035d181e30286070d953dae7b58f6f0d9e3db2444c82711111e2e3c58880848708b401982a70485426e0b98346a13302a408650978bae1702397c7570f011cae39586110e5d41a618583bb20d222b27fbc1fb1fee1702452c15f085508962ed82249033229440c50958e4a2b0a849c547085540a620e9028842307e410850918baa17da19bc33702ed0a4611c8291004941ce02b907290830d5412f478b8f16210484547098a5a1c22847c0170c41423632e908b887a117a844c2d90d95421e21e806308c1421638987ef113b224444e508386260f62840cfd30f4941fe2e984eaa0fb020c3f5c7eb20f722ac3d350799fa6220283bc5350b8141d68318850a0e710f422f808320e3210445487a4a0df12742418cb8a0db368c1948d088e0b18843ac87050b8141ae1dd882920d322ec40e48af881210923cdc8af0f3621b42f250679166228e3a4879d8f3a228a832c3e30ebd113621d844c9cab00cc01d8e54a0c722a44205061845a090a3afc7510ebd417e03380a08a6f14dc2e0505d8ea20fa43af47018eb21c0282dc43b0c52123c22650598f621fb282bc5d30bed1c0638085c0a0ab0ca431580370489414e38d876e9faf106c7eb4e739ce61792828c45309a5413e0fb840f02fa086a822c4092089413638c87150c413b761f185c30b963abe2f38e7388521f36439887510611e3e0fd82248f1b15841b4c85b0fc10b56003878f0f1909a645287cc809f014c02a805700a2013c7398e7f1d5e3b7416a82711e2e09a43358f1f0e7609b4778426984e23c5c11b826d04d23bc41b4873b1e3d410631582429ce7045c029805120823ac426f8e72a083045c02a8051009e41047408edf05aa09c4813826d1e4a0da4779873b1e59410602a8051009e4104336903504da137c1388e839d0a3a0c3a28e7aa06b111481a504b8ada11d2824c53b0b810c6e18d83d8a08f0c4c1b6504587c610a2821c1370365206e448881aa083137c73c503f888608d40268024a07b14ac2e044db89b615cc2e0483d90d220f281dc8ab0fd540e637f872ca06f0c7c1d150358ade12b423a503382720f623f9c56d0e591e663cc87f2815f07fc057502f8a0a134a3d1c7e70bce1e8c43b47dda05e1f72818c3ff041d40be45d886aa05b05c40af802482d7056c0b58024a057407c2f350298bb607ec0858226a04f08dc3368268a04b1acc5ee47b1913e1ec280ec1f9203920ee0a9883b0f8b22443e2488d913e22323b8c7570ee1408e455883890af22ec42b50218fa621b2401c8b11005407e7e5886c90bb21d442e485b8f3a216a80bc1f9202d40761fa8210a03720f443487f0a03320e44558882a02f100c10850158e1e0fa43b050138d0e1ad2808c6610d01403e807873f0e823bd2807cef70e863cc2806cefd1e6e1d147a0500b9f7a22da804c6650e5122660ba845b0aa11e7e3cf88989fd70fac7f550079f963ff61f38ffca00b0dd41e782dca007035c1085001847208ec1ec47f58fea22a441b4fff8eae100435987729fb71d447ed47358e6a1ccc7984ffd8ea2171c38787609fbb101c7ee4ffb8f3e1eec08d4ff990561f4e45887d28f7b3f8421247a18f421ef27fbc13f04493fd61998ff39056204e45888129fe3111c2e04897912e1b727f7c1430e1615327f6c697055d3fae2e386970ec53fa6189828f07f20f627f3c1f50b8e081a7f2c14303a13f8e3a883870e1e10943af8fe19f9620aa7efc3fb02ca10aa7eec30b06bd3f6e2e387609fb305b40f84fd783f606641124fd58fd23f4e45487f490671e8c41948798f1621e4301480d91362032404c8bb10113f4609b80249f9f07ec1134fcd8a56153244bc8971f9722c44574fc983ee102c214821d1f8f20a47e2c8bb0fb91f9643a87e49f8707e406d83ff04213f062048fbf87c207d421480bb106208247dec7a10fb13eee0fa80bb04123ee608d8fb78fa622c43dc442d8806083e0fc8167041d10ae0fc820e874b10b41d2842a9f6b07d42e283e1040d3ece0fb85cd0816086a2f5c09f03e117a62f585ab0bd1) (ReplayFast.packedGroup 6 0x15c75e507180aa122432e808520e211828bec1d71ed93f460358fd0a2ef197412e51278c5600b43d387a520763f4c4348245227e0f94144881e809f02140278086903f194c02a913f103e097a405c80b05a1207e185840d05a2203440f51058d9a449a874c02f039a43a42be48b1805643bc41c91048f8f207440082ae8c0300ac8bb418d8f4a1f1c7e987a7045e455c1a981330c020964458818ca2f711dc22651798fd609128a0c635228145de24a844c8e071c0c18e51759056109a8b9c02f010943ce014805121e52226014864d022e1b4c44480828ac7159c2b185c0a297452c1225171859644fa454c8a901b945be0dd808489c314d427085c08aff19342bf516d805e41ca8b4c32b22d145ae31c8680a2d318cc12251678caa00a408b9072a2cb0c4c1b74137826e1e3a8b1c65700aa0454165808322c3420412e515f810a43dc3d3515d8f121ebc05f515b83ba417a8acc44d203219da01cc039065209128abc05f06a6097a8aac16d1f99454e0ca8140a12f14ac84b4799907e1e641225151807618d487b514fa24a1fa2893d1270ced45362978140a227197c889514b8fde1f140a9501ba0c2406c2265149a0760df41225147a07609128a2c5db0f1d450e1fd842aa28300ec226513f8ca6097240bc7a70f4a40ec7e9824520c2097412f83e506460a242068793102e0d7a89ec5dd0f09448602a90eea21304dc8848f6ca21b4434890418d826606f40c650e187b20ade15b86898d1202aa429c5e5109621b2428c4ff10a62144811906321c144ee1898342a2730a5c31051378b7213ba89ac5bd09d544ce33590e2815702ac14c4ad98b26161c56c5131882e3f72897c82d074944b63e98fb4a2570f04108436186c206ca866c05f219944a62c98587142915fe84586d30afd449e4409125a0c64232891c6250daa19da0b0c1610281448601a905aa23f1bfc87e511da032112a3dbc7b701dd446e1fa842aa233105c11051178836088288ac3150281444e37186808f6f1edc3c846418c8213526bbcd771af21702802c419200944462ed8222a21f1e543fe50e1a1c21132886d019218d43de811844ca1bf174c2d44ad18b0e164c56850c99f8a086a863c6290ced41d633384748a0341d428046178c2e434284ec1371fd5414e2dc84eaa083030401250159f96218a807c5d51f9d403607790c704b93fb63e280069fd706bc0d9841b1fbb176c7e74fbb8cda11d245dc66308e922c607482d4866f07fc19b48ab80d64322454c2352139227e1f58fba8fff018c3ff489b8cca43da445c3ed1fd921fe807900c90fb018c455487580c6437a439c6e7211121a6116904090cf1d5c829420783ea081a10bc1f7042d08760fb821c8ecb1d443b24245845a0912104c1f50411080e0fa8202840b07d4102444b8876112a228c43b08a121961bc8fdc843707dc10d421983ee086212cc22f04b1118621e846084bb08bc12e425b845e096a431c7511fd520d63a890148ec31d443b04463887a118a3b1c7510ec51f9e41a87e68fb720d43ed47bf906a1efa426c8751099209e43a88728f9f21d43e74797904e1e5a3d6c8270f591e564348794908b21a4422468591361a12424c89b10911eee44d87ba909722c4425479391621e4a427c8bb109d205645d8814904b227c4124855913e2152411c8a910451e2645487888d0b222c342460390fe180a430c87d0c0516de43385b6909f21842db484d90ca16da425c8630b6d131e42784c6904b213426348239096131a1ddc8250775208641083ba903f208c1dd4793903e0eea003c793000d1e463c880068f131e2400347958f2a001a3cbc797000d42f62cb90bca1a3018c8684373888a0dca853c235214d1c263ac8708848718bc121508d80c6423272ac0371ca940d60399034828307f40a0429984720a62106c1f90419084e0fc821284a308d4128468b8eb61a2a3b7c7570edd1db63ab876c88eb111423a431d84760c72111c1fb044508a60fd8228844307ec11047738eae1dca7edc3ef1fb5439633490e4815b08e4056502780ea409a3ffc43d0cba43443ff8827108e42342c58462a2170644012510981e20092883c7690f054416249844ea20705dc00d80dca20312c4222856d06e53fa620c8fe88fb31f641dd8875104943fe41387fea1fb19943935079a0f219da3c5c6510f1515fe2bf8676a1f7176c27450f99ff2108a87bc56b0e4d43d611782cb04b9434e21d862921a5097e117825ea19b08bc32990cc815b1a24056445f887a0d3c86887ff104e117a879c1110105117e423845ea1e3194484550ef8056072404250ed82060092227c43b0c52113a444c7ad111219da875c8890f5943a641c8084895f01cc25750e78a721702272c4e50b81439622280730aea11d2448c05f11211ece45487b2903b22ec40e83ba85a7198c16950e38dfe1c9a870c5ff2115437e1a990d0a1bb078c01f80a08cb3018c32c90d0a18b018c86250db80c6022432cc6590ffd1f1e45487c6a19b0d4c12f50c5857a185c044504b80ae224e4498084811308bc04450438aa61caa112c225213112be3318445095e4312455c43d06ba433486886178c2e2112169c63b20850ad62228661095e412a056c2d3056a02b414c487b915621ec3014841845e0154044c65b1081021e04380010111410e254868083b3076482150d98cba)) (q (ReplayFast.packedGroup 6 0x3b5c78880310af94b1e1fc8173258b036c109433b8e160cf419d8fdb0ebe2d2c34b821301b62faa961c5c724114b062298550a57f218c2e3900b24114af65f592bb8d2e3d328b8cc791e020dfc62f831322e14abe1e782c4a517467c5a55283847a0ab2454c6bd0d821882361c5d709dd1afe232818e831b1afc361862080bf017c0c6404d809a22a2940c483250115f6319857ca4c3016c93052718dda49c2677c65319dd48e60fc9238a43707e490d525780aa495a92cc48924b14936019924c9163124c458457f890615fa7ddcfbb251549a63199282a483015c934520d8a5648328d3c5cf2481469620091a6a3130f9c8c4404f8052013a8b8c3f92349448624f912086c301548b8413d827a0d82568c58f15a11a163aa8684904b10fc41244c7887e131a411c43f10454a5e2e992aea4eb0fbc94b52658cca49d28bbc06322ed435624a90d4a2fb019c8be505d882e403a7f1c3e31fc5400e3de905c867307e480142298bb608a2161c643058504e619c81389f771114932461187ee184203ac0751f75429e02690a6a573105c91151d78baa475a95bc5c507ce164c2f29021246d4ad62158211015240b28cfc3ef0b8e1f4c7e58207233e3f6a959c3fd02da1c6c1a352b184c23dba957c50509dd4ab61ef84228453107408582288c83190426952ab8b9617142f252a987160e92953c1ab222d1e363c6821aa54b0874701811c9fdb028c0188feca547173c0bf821aa54316242f4529f8baa1dec2fd529d8bb64a6e07d8fcea533066420d836aa52f171c10452958a0a1352381c70309dd4a4e0379098a5231acc3b8528f8f460872946c50709a91c0e84c806f09d10b0e02282c304a104e609c8702a27f015489f528b895201d484b88baa51340ec1214c818b2a164c2c68c80a50f17cc3be5285899e3542941c32f04894a06031857ea4ff09d41a350f7807643da83cd07904b949f628184eaa4f7137416e4d459a62351423d8d38a03718d401d901a8afb15f41978798a4f313d469f5277807618d4830508f8032423a865c039038e432c3f840398c6a00e281bc1b9206d49d634386df0d9540ae8158762a4e7407c3b152718ece49be21b877ea4db1c6c1a550ef907243ba8a5c633065e452a935cfd520c149a623f908aa4cf010c06e526583fa07fc11b8075004941f683e9060a4c707e40ff80dd008e1342886c6570da6123c88652618596195c8064cef8c4a19da670c6ed1ad5333e2e383ef0ec532ee7e38426911312743158888994f20144174ca5994e3294088811319753296652811519c1329e6538ccf022e33ba8b3c48522cd3fb67f68152a0e3070c2ab9070a4a34944698503f888a13a266ec1fd03fe110c020802499af07f40ff8cd7207e00a40178cdca4bf198c340525d8caa41ca82cd059017d491e92387f099af00b40148cd6a4570124915525b8f4e01fa92cc05724af07340425255890a41ca926d24d0485494e020803f0a95494669c847d1a95493e24b844ca49b1fc43d5804ea497113441c8082a4931734907488f911e491e41e8450a48b111427852438816109a920c17f0431219e1fe8866a47f05b41cf81ec8d3b1a743528620a47b111c2228578a4771d6c2e05239815217041e28210a46f17148c45235a02e010c8f35233834a06a401252318a2e1aa4917c45309a148b629585990a9548ae1a091f6a453106c2ec81ab0f1d489e2e58c74a44b106c0cc8220844717640cd8222a44717640cd878ea443106c0d38220a43f1aa426b521d8b8a482290dc4030eae1aa428387732433412426852178b8a482481085e4a42b171490490210bcd484e3ee85e88f7f1efc43b446b8cf211ac25e521181ae084a907c21d05631f742f242ad85620ea4156520d8b3647b2905c50709dd48261f580bb0411481e2e68b86a40b105c3c252039f12390423f8f9aa403100c3b751ff82ca0d228fec3df238547ee06891f2a3f3142426951f78c8e09428fac0b123e7059c10651f18d5213428f7c5110efd47b60b3854aa3d705948f351e981a2405a8f3c403085547962019017099a1dc28f1c0d10419478628d85a520ad477e2e18834828314cc0a051dd88e213aa8edc5050bed47662e991d78b4a17e28eac3f70ee1474e1fa820ea3a30fc41ce8438a39f43947dd836ca39b02c4154519f8286467a308c7790ee115ae308856aa39715148cb51c987e210e2407c7e5101d471e32386430ee54716068901ca3870a2415751c188061dc28ddc803102646ea8dfc47309d946f62e885faa3770abc1db8332a3731dd485c4861a30e20aa3cac2651edd1a9e3ca88608d3f1a9c34f8620a35310048d451b7848e0d0a8dac313068d46ce3928864a3633f843b151af8efe17f28d6c8190fc146ae2e985110bed033e1ff80cea3531dd48c851a7a02e0b043b851a5848e0d128d1c79f0db546862958578a33f1c2c1a3519d8b3e415a8cdc16d068d46662d2834ca32f174c2fc51958ba6464e28985faa3231aac3b845e1916e209c2f0518f8ef642e28c6c5d51fad389620e8e24a317161c2f45189829a081a8c3cfcb106946160b9842aa307060c1af5181864a20728bfc5b90a913af6185881c9c0b17447024e2581f2403a702c5970bf122ce459879d0e99033e06782109c071eec3f140619d7a381403180611c05381675e8e2500be381275ec05300aa) (ReplayFast.packedGroup 6 0x201499f53c586120c4c40e840d18954f0e1f881f5275a30849d583eb0512466c184831327624f0c40e875119394f0e05d83eb10024cfe0b6933ea6ef3f842144ac9a6ee2b2284cd0990012428a9e0cfe11fb54efe1f8877708714ef620b8fcea77713e408f4c5d862631729dcc6750db94ede2ed920aa76b22a490553b38cd21ca29d6c71b27594ec62068c5ea75f176c7eb45b58b6a317a9d6c70b27562d2c64e9323a6464b0a9d5cb9917d54ea699082a88ecb1f6c3b253a788222e725a4cbe901762d229d2c50709de1b04310869d0c8a134262dc5bf0a952e661798b9918b61aac9a348a3914620b23c6c5cf0f194e8e02a825e98b72e641fc8c5aa743065c888539fa02e0b043b95383847a4e0a3cac19d0f294e7620b8438a7371ddc4334b9997320bcc63c539987de3f9a9cbc46709d91a7e34f868b0c414e5623e8e36a7270c4c1b5539180fa16540e952f187de4bc23b2c8b90ec94e3e3c7806b1f9d4e3684f8220a7170c243c9538988ca4e1e2eb84e8a70b00f4050538382860d0a9c0c6610e514dfe005810ca6fb13e408e537b8efa10e29a8c5db0f1e4d447e753798d963d4a9bbc07d18d14bf61f792fca6eb0e0c5644b9988422e629b9c30906954dc60be835ea6df05e43c7536d80fa16540ea536b81b613529b4d0530af12e668b88b98a6cf2b7c33a8084a5e33f9c7ed814325e12e6616f8b98a6cb20ac822528b822a3cba5ccc2f70f0e2e6418f928b260309f47108ae3067601f4644528b8f0e0fe47808abf26020c4c204928b208a10a41f08b48a51720ac9458c9ca6c70f8c3b053618e5e35ba9afc8050fc54d7613582dca6b720a41d2535987c20f7c5835357a13e3f3a9aac54709a14d4e87c8202a6a3064484f534f81ce046a8dfc6c9004a43b48df534d874a10a41c083df17894d2e14b868aa5eb329c8fe45b59f8a039c97a85b504394d26157868d0ee147fe1c9831325652e668ff8b99193a4d1e3c288668497092c1a1534584960d229a0c3fd18b54cc638d92dea65f1c6c7ff51ff973247fa977c6a90ee147fe64e91cd87fa1aa462dc71b0ee52e661cf8b9883bf077c3c74b999732316c18983fb02ca0d0c11a91cd2562092c0ce819313f60094063821298b72e640b283fb26624d048e683e320524bb4214882b10063f2c64d8beb0d2e47fa5cccc5b06264cc49a091cd07c60984958929902f206845cc840b085220a44158fc50fa6086c2e7932e97332e645ae52c9a592326a5cccb99257e2bda62dd33126820f8c5f58c5b080e10a441587d325dd316e62d92bf16514d0e23284eca677176c362933aa6830bac8e6533f85524cf611e8348a65f4cbc59f533b8216482a99cc23b25ed4cc616f91cca63b402c93a51cd821e473498e8306a5fb3f2c3e98fe71fb6050c38592fca63b0fe499d8c21208a20ac7e587d307f20f8c5a585c7233e49d43b183cf01621a3499851cda63a4ce418983e318422fac822828910561f4c40192ef07f605948e65339a6720fe499dc16525894ce6610931d08120fe418983e308524a2c41552f583ee3f1440492f510394cde2eb920aa63b3f7c17b92e907c610a441587d3263a1d743c09304a5df2fac9618b4aa5074bbc08e510b832e442a8ffc75f04261c2c058928323fd4cd634b828905554cce0a1807703cd4cc612382c4a39b0d0c11e91cd04253fee7fd87e2a65f4b0c5ef531da63a2f1284fc107213d42ee2cd852b21754cb693a8507265702c426a532988220872993cfcb0ec543b608490eca5f7171c1f79323040d041608292faa42305bc908532581ce10449695323a0163f6a990c8050fad4c7e0b68342a63b4b0c594531b88a648b298cc15d02de009255fc38b07022afa98bc70b0e914c567fc8428a6273f1c214531188160e2c65d92a2a61f114c26c530d8e16426e1fd909aa6173f1c10e53098812102c5b3530782da0d22982c3811e014c0e0738216a6030e2c55552ff816249d297ec24706914bee07f8024a5f31e3c7fb81b28f9f1f3c41852f7862a009297ac2cd06ae085a979c3ed0b8e4b0c8058762a5e31c2c1a552ef8f4220c2931d26309a944e6800913907b14bb6205840716ed4ba620492e8a5d73fe41d252e9880e2ff2973c443088a12f2396c6090c0a1cb2957d2af06954b9644687eca5c70f6480082930c414b8679784cd04214b7e22985a70aa14b760b98212a5b714b42a452d98a06136296bc4070f794b561228fd504bd47b62d391eca5a7173c10e52d18a064142967c50309a94b3606f8fcea597039c0be821686770cec62252c9a57e2d2a95ec41b07b1461640291fc8677327463c87810676461441592c9257946163468c7907c64612964c377074946167e587630b8e461295ec3e3074a41142148381071630842058c5f15c609845ce831325310cee7d7833aa30b2d2c8b8c3fb23093ebe28b922e8afb062c2e7821a86770cec7d7870b0afa45c45718fb18b4e05b49604faf98f215f49638b4b1fb622e4419904505be30822bed2bd193512e641992a88677326c63c83e306ee0e9441587d31f960cec229857d1f5e2d2c0b98551097213427d7c4530b8e081c2688143097215422becc7907c60ddc1d2882b1f96326c229833b0fa611dc1c8857d17d61a5c95f8faf1f622d2c39981731e9648b4395457d98f20f8c12392c71696171c10482071fb6))) (q (q (ReplayFast.packedGroup 6 0x4e463c833705e60b9c05a424182860cca05ac68923821a34900870b04ae4d2462f80b50742405c0588beb188a30845ce93ab07ca0a2418581f71a561f1a05acc5f2692095c5f58c4513ea27e46108b9d15c64eac1f28289061607dc07392cb0b6a1f7c3f1880110221e4c40691c305560ccc3a98755059a02e405a8241028e0952344c403286104e619b933d18f2470490084030eae07e420b939d202e479c1ca813905ce0bcc344533d98f20bcc64e82e7066e50cc9a48c5f18424fdc1858beb0ea20fb464d8697051235a499e5433866e0fd4a18c413072a10e2a17c8030f260c94155542d8d2e0fb47e58321285716cc3b15367a0261a1c9b3533da67a1f1a190c28907da1d44401879306424cd2a14c5db03f2400419c8ff726ad509e1c292eb23115076295941ca84b0de465d45eb8b4e17aaa07c40107b1500e1f3940e9fcf500c7f35007803a005c086435f86f60d7a75ec40d1d790cde80382df066d508e1bc93e0a843171ca0d54178a0e1e12948c3e108514756355877723a9401ea0b8337200e100494882f70f09507e23284c2a81b10049485007a82e308412b940d1696311463c93b5193a0f84803541d8b361532a0dc38521f246229b2d40526c9505e1798336a80307ec3ab85db0b823fc47ff86b30a5e14ec26b80d901924f549c653678c0a1b2a9a6c5c727f10cde19b8beaa21f1aa43b64969887a443a388c40718bd0cde19b82eb12d21e145a5940126ce25a438887571ad6317c5ce8c79080e4d3441490971f8a15f4648536784ae31144b4810f066e0bac13080bb058e095c7378eed26ce3c049dac38718f14d9e13e827504fe0e647108ed71e8a440c0168055227e3aac3fe814d0f564d9a9d5c37d18bd25a617383368e2340a419bc33717d51c361fb876e866f30845a5833704ae506c622433786022d2c12b8c45066e3082301c70d0e22180a405c6630c410cde14480bb066e4e9ca0b87b90fbe2e7464d80e7264a202c08d8c910d6e13cc27c938919110cdea0083372756259c4b48757021e1aa40fd93b4a7931aa49e443379696308412b833718894ed62ed8507251a13442e0845b08b214b485193b490170a24a0b880a866f0cdca0dd40d18f20a24a0b882b07d6499aa0bc0bb0fa6505c2d89208a7570cdc9d55419877a3f3aa06c40918f10cde19b8beaa7631ddc977433796965004a0c8336a59b17249665349a762308219bc0bb07ee105c3ab810f27ee50341d0843726922aac0a68e6f066e3aaa9a4c0bb07ee0a249a447d98fb2080aa06c0bb04ae043ca0692b90e56317c5cc837d1dfd50661ca80bb04ae043c62293af281b2b8c0a6838928194d261f58ae3029a080c3eb88052691505e1f581f50fa6200c3c9820306470c8c15454159f8e15f2887c063221e45daa09cd6f282335ac84b5175a08a3f2441585ab264d401e8039174a75b4eb43ea5401993a2d2c12b94011889503e803882b24cf0e1c2134337866e499aa06ce5b1d3a440e0219102a80b0fbca02540b86324ac2a04c52f0a5a0c72a03c40b08514c3e28b930ea7f34fe47fe54058fa63f2c7f3832d1fb5500e1978fda8afb103c2be540197d64ffe3879322a7fb1f4c10351ad8316173c1af91ad04354fee31c871ca7f322dc7de9188a7ef095c62247658b8e0fbc3b29274a7eb3f743c253f38e82352a9f8c447088615229f5cc5f17331c94648425784ae2e641fe93eb27e21e143b7425785ce095a9f8c71b17314fbe1ef82aaa4ff49fc1a553ed8bb63fc29bac72b1ef94b2600f801101b92afe55f92c897332e6464e4abf957e4dd25ccd3eb17314b2655f8c4a97332e648b892c8a7d70bac12b53e98f023c029f3c6c524154f962d68560a7c70a5406380aea7c3101c2114fed87de3f9c7f69274a6d311949b452c9a5922faa9b4c5d726d1380e7018216a7bf114c2a553dd852a02ba9edc6430d694f6636386c90c414f5e295859908a615229eac1a7034600929e8c6ed09a9095e08793d517320c1c8e68256a6031aa49464257a7a2095c18f93d50f024c029eac39b04ad4bd697a93cea4230fec90853d38fa648229e8c39f04ad460e3929182849714cc2e0416f87f605bc12553578bb63fc49ab53cf87be10a29e6c71b21354f163f093ad84d207429d5c10f060d4ea620d836ca74b01cc0d953458a0e13bc35e93a4a57b0c4c95e4257a2e2095a99fc14323cd4cf6058901c8d131a241ec425784ae2d2a7eec6a90ee5095e0fa825707fa4eb461093ab07d602ec144933d27520c2418993b1103a16c490487d7100a470c346877298bb1d5c84b4b49a6420aba570c1692689095e5a58c9d0b8e095c6108fc127552b263b186a781620cee346928c84af07d49d68b99063e4cfc12b8c7718122f3c3a883ef01760a24961933d278a4ea41de833b01be039c7ee8b8086771f5c3dd811906762b2212bd33f15c1095612b82550d4d06b603581ac95c330841f881f5275a2e649e68be916922b841f5828927520c2499e8c5d17d20a2420683831a56207299ec3eb0fa22004101933d05514ea61f58345068e08f40a193a8a79b30841f881f5275a1d441f793ab01760a2496187d10fae2014154823d068a0c2418993b110394f2e14482a8a7534ea4101533d82864cf29e4c4d5278f13449e1c04721454cfe9d68b99278631dc6048bcf07da4b0c05d82890fae) (ReplayFast.packedGroup 6 0x410c23048918382122c027808519b200ac15c8cf9245653fa2bcc27700c209e42bc86651bca332c68e8dc7091643340e087fd0f56211602780850e8233940158df1057248ac685457984ee018413c83d3079a0dac337884506a632ac68c872b1a2e122c32585bb0b7e154c2bc84611086408c3a08d1b0a82434c68a48458c9609e413b85bb0b7e097c3fd87fd0f921eac422872b0aa615e46818dbf1a2e32e444881c119fa001424b85431b51340e13b84611952122c68c94f31122150c6814ca984ee330c655847d112232dc2a18ca8aa37332c6e3847f1b6954666598d8908fe361a43ecd851a26365c43e8da4aa2f54546608dbd08fe36b2a8ad515196e12246d4551588f6125465c53818eb24e02a7bd4f71b4a544e3a08df0a9ef1ceca7b55118e763662a87c73b1b2954363c18df59b4e1cec6fa550b89ba36aaa84d5090906123c6d455099b7611f46d555078e52364aa82c73b1b8d540e2fb872e915712c42b781dd115554063ad8759046a110c3248620a9ff1d046c854fd8ca2194c6c454fb8e8a1ce46d254f98a8253de3998da2a9eb37142a08dbca9e736fc6d7847f198553c631486271b6553661fb94d8a9df1b4434182a70d3541e63299078a9d313ec07394e8a9db102c2e68eaea9d70fb434b902aa9d317342e1928ea9cf0e049f04fa18baa105c3c74f8f9f1e38f47c284951f413e3ea738e4708fe3e3aa73c47b091238d2a72c0650141538e0168082a10f197484354e1a62a3ed2a6fc3bd077e439403a836aa9bb164c2f4500387ba1a5c80154db82fa103ca3254d98ef21dba7e6c5971f99535e1fc8247255d41ee9cc907b043553562859056a3370c4c1c9919aa9a70f8c34b91b1279d534636c879f10e1533e1c394c4a99b20cc9e754cb914e109aa64c5c51445531e2c785e8a7630fdc9d848a7a88e20c242ec85d114d1a2e350868aa98b525c8c554c38d5e1c643b954c187ba499aa5fc5cb0b0e1792a5ec3e7040d285650a84eca92320cc1d2539f88024e7a998c16d266149660169258a7bb0f84a48534987324d22570c39f15c14d2e1fa939ca4d300dc934523787ce48da99cc10327b9473e363934a902f00dc40b485188f22142884c06b221140ae2e1902a80e701cc8e7531987f64c6499c834a91bf25042c488dea1f30f8487c54bb8ade528aa5ccad50b0a2b72a5bc409080e300aa5ace31091e391254dc593153552ce1f68760a9630fac104549187d65242993c3e3264d43e687c82089483056452054af8b9a172c5cb548b8602522aa56c541068d513e073944ea957102c951407180e23db251dca3b14494ca60739328a953129c2d454a78b7613baa52c5d70af1528e0398474a943004c00480dc8fbb1f742f34a5f8b26163c56a4a158d8611d234fca151426162452f42938c420a4c34f549f87c23abaa40ce3129023912a4ec3eb040d526e1e383bd068952662f494978f9a0e9250ac5911429525622294938b7613a259dc5c30b8a2ceaa48c3ef17a54b761fd92dc82c314bc0b0548f80fa074a384c3170e11523624b8f86a91717743c086ed26814af60fd92bca9131aac9a05487888e187430987290aed52161f08208a8ff51fc7c6847f1f3d520ea3f8e31290311f471c547f8916125c7c04a158b0a2852a3ec1a1272551ee31c863d068951e67e393cea8ef0fec99c8347068a08d498c5475846a08dc14245eb873e05b42f54a418a5e29028a9c58f18cd32162c78c84819b03340124161862a0582520c31522a50ac629d84e4843317341588218947728ec2be8a408e131c5c38454739072495a971c3f925c551c63e98208a8df0f841f18587168551b67cc8fa7091638faa35c377084d51a61f083df07c62c22a33ce7b1de6044c72d4e61a8ce51a473081111c2551a608981151bed1f763ee821aa8cf3a0472881171bf151962e682b10435518e0b48159213d51862049376a6b73f149ad545f80d601b49c9545d81ce25f2a2dc5c326c5228e45183a4a8b30fec0fc92f7a0024bdc1ec54579fc20e92a2ac5cd109d4dae356850726d5514e385937787c64ddc9b1545181a20842a27c411249151361c08b56a897195c4485449881241149e78b5e9537161c54d520f8b9a102c9075447904e17a2941d283074915762e5855ca88b03ec111544381f64892a20c0d3287f142426a543d89de170429693d8a877106c94e543988162e72a1bc411254550d6826876ea86716340bf93c52545502e0a1842aa537176c20b929aa7ef02d453553b5816a0bfc53542418e16090281cc6470e391bfe37f871d0c0a40e2865c02f2195007e803801f0c414dfe032937f014106b600d81aca75703540b182128e0f0e8c780401b80360054086401fa11e007c08643758476008400b81af06e90c76383831ca35b103c8d653a1a0520c1a9b8c1f503ee2bda9b7c417074210e25fec16317f94d260c9940aa58b176c9b751c9873647228ddc3ff25890cde07392a4816b0cdc7e18337016a108412b8c45276a326c1ee83a510563f2c5f58255193a480438591c10d1a46ea12ac69704a94cf61ee8332a377405c8f380b1028646ea965c6971fc52ff606b820c90230f741ef8bba8eab06ac11442c185820c1a3a9cbf306f22ff2382c3e30ec51a2684f93a1004916d6334870485570a241f2879284ab1c3c3af413986160dec9b840b5a67a)) (q (ReplayFast.packedGroup 6 0x32e423e8cb68c871d5c3be4617a0de32f42458dba8b6b36fc6d784791ba115fe11789688af304bc09484d48ae31a0c367869a89c71d6433487f28967014c0e0887488c3357c3a08d2c800b09ac00243418ae20d0222fc7a706c3408c04343418eb219ac39342b98eb20ae215dc7592765001613a8004857319a42b68726810f18a40434249892e36aa043c49721ad01863ac87270e52154c1a78060800b001413c8d4e80c3185c843404f8ae21c9a026c75b0eb2111440540059a5a001413b804d00c232cc65b8277010e32e43a28cc10ade013c3ac8248810f194c13b847d0e76332c0438745218e1d046608579199215c488f8cc6810f11f4031878a80c3013469680050eb21d5c11a87450e761d04043864720720d0462d806105720aec24b90d7106e20fc7e987ad06c215c43958727069e192c33493a31b110d866c98d0b00aa071c43a42bb8eb60f5c2dd8db51b5211142da40618c5218946dc8db10dda018215cc48b00ae00140268d2d0e8a1cec3a080870eb21d5c81c8341057233e46c3802b038e457a15cc48b00ae194462d873b0576441415c42bb8ca237d42b8845f0e550ae662d87570efa165c15c834f0e56359a15cd0d10fee408c86b8d34810f1d643ab94f11bb637c46f98d910ae243f402a87271bda19a46e2857f1ba61bdc943404d9a5a013404382b905761d143a08dda8577151c15d87451b150aee15d848b00ae54041b08893091600ac2718d0119fe133c8628d051a16189433292811a0d0d8615d86430996138a15dc1cd038e340215ccd2d05721d042a08d908573021c02695011a5a0d843328541078a0f4c2a1927f214e0bdc15d82b90966138c32181b9038e11848b38cd08c87122c82544e3805200ac66844b38e8237b2230c48b0e82374c6848deb0966071c3678ad286c301340438d2d1122122c86d40879a5a021c2a082770e823322043c2770e8a3302026c649088609dc696875b07ae16ec11a804d197216d4027c73b19950136026804f1b8201843768dca809f0134696864908861d6c1eb85bb046a16d402780610dda37d2027c73b1e950136696864908861d6c1eb83c50b761d5c1e982350d1a01342da804f0a86150493f90a705ee0bcc15c92952a19013e2dd8649046a110c3ad83d70b6a1ceca7d8ddc809b34b423095010c9600146c480550e76371c3328dc309c622044438fd30f56097c1b0834f19da190c6de849f039a4484027808719fa337c08782b901520132321c5710e55138e677849f0e8253d2230d5010d9a01842308dc10d9e370c332950488c3540432484430eb60f5c2dd82350b6a199c39d8def0d9e3d2a1c6c029022e020a124c6690e4d001613b8759079a0f4c1b58279000a32d46c28d9d1a26015432982491b4a138c3218d95071a221c23087ab1b2e21d433481c30e6215b46cd438d8eb2431c366806120120e346cf44618ca6015444088871fa6418c3d590d108c2060c43a464384ee32d413c8d9d09c601543ad83d70b7608d422186490b6a365c3c595010cca36842dd823508861d6c1eb86490b6a365c13b8cb504f2367427187590eae196c6d18643048e40e232dc6530c4e4a0433b8d990d9e13246cf46438b7608d4221875b07ae19242da8d97245633ec01590710a82366a271c497091636546cb86692a01092613b8005196a361402a8d1304f236741e283d321821ff43d5824909c6127c24b8d9b1b2a150ca5690a689c71ccc6d1922b19f600ac8b7424984f200146ce8d851a2643047e988810ca609dc65a82bb0492367c24e9122849309e40028d9d1b0a344c86087f7204609dc65a82bb0572367c66d82491b2a138c24f94f91b35138e3128d851a2643047e988810e3e194c43e867719520e363678da0849300a4312924e800b09e413b875b0eb208d4002871f108a32ac6c68d1900aa21040e087f70ffa1eac3378daf087600bc042807f29e612442228dd1071a0c7c3fd86430492138c31046438cb608bc8fb82511bc6188c32186fb1bbe21ec34184dd1bc11fee0228ce30222137c678438d90821fec40d83550eae0e342108de90dee1dfa337c2790e6e1cf46f185411bb1138e13c8d8d00aa0ae4671802900fe044408b8cf11ba2137c271866e99571cec00240618eb61d5c0304ca98cce5404a85484584f209dc39d8cc28af31d6c3ab86cd0d9e3314030c2bb27b5001613c83d3079a0dac13b8759000a01849d98cca80c311143ad875907ae16ec11a80611b1a34446c98053038219a42da95010e62191c6c3856d1b2221d46c585790f4d018602a80610cd2379468e90cd03821ff43d588751b6a211424f8ddd11231504a894875892e45ca030c055088a1d6c3ac82352a02188432380612a261cc42b687590b7616fc394857a80c301843ac8d191bca36bc6f181c10e6200bc042856d0f4e37642bcd02321a901863ac80611bca36bc39884950ada3762030c759093e125c6da87f31b59001613c83d3079a0dac13b87590af25404002951b2a3253cca8b873129fa154c03087c98916125c6d4406184ee32a465c400580c21d640028729199500163e4800511211f263ac87291a3900161a981c1000a21d48668dbe800b1d643fd87fd0f921eac00280850aa600bc3988db491231d64a83457984ee018413c83d3079a0dac32585791b1a32cc6888d891b26122c44887a520c6) (q (ReplayFast.packedGroup 6 0x36167e2932891fb164c2c388fc9a8b45c438e4d1da4021bb43b94d1b8802464268cc0d109a5345e06892dc9a2b3f849214d1388061c72685c0d10425341e201821293230fc44c84d058886111c38d854e99ff1e1405a4cdf86160df439291ac99b7026c0f84cc38eae2b4e0fc8ff093ff3fe4103499186260e3c1a3496986260e3c209836a924311147908d0908fa3d1247fd0210bd1233e6b78d6b1fe11f7679b8ef506563b2a318c44323e1008e01188ff0a42233c31885fc804723fc37887dd0bfa1dd401148ff919e184c30594d50d01233e37889e5088a110c28584bc9077254c07389908047008c4ef47dd8a161ef64f286f18de2233c240883b0fba34243de47dd8de2233c243883b0fba11dc309860b0886341c78448cf888620ec2228f0290771bc423d8493091a11146848f168fbb1bc422284431e4211ec78847bd888a110c3de8f8309323dfa3dec48709023e22378c6f105023cc43de847d08863c1a3dec4451e291bc622184450fba20ec23b86130c161a0422184450fba1ef441d86f11f1d20eea3f8489093e12547c147dd8f7a1f7447f86f11076233a47fc443088a3e3a41dc445088620ec23d84871c651ef64b487bc919f111422194808fbb182c30984770fba110c22294830d0239123eec60b0c2611dc22288cf08f61f72467c443088a11dc309860b1c5a38c424386811c6520ee71684931c751f7624986811c751ef622284430f7a38c471c84791c7d1ef622284430f7a12142488f808f7b11142218f8708fe3e622f7c5cd081e1f72228c9ff09f6234201ac41d1f9d008e0088023006a141422885ee8ecb168c367c50520ad17be30c8613088a111c2e985c10d9e524a228d0b90bde004401180350a0a114466d8445088612f4318c6e30ad117be01189e48ad3174c81f44518a0a11142dd8d6f0dce13a2095c5d30b8100d60fc89210a2a16f48564023888a110c0114011888a110c3b280110047008c09580351a8a34e423c8cb88257111469e847d08f234246a74035806a008c223812b08a217bc2e04451888a341468487ac8257111c2f885c0806b008c2228f211a0211ec65c8f3a80472b4c22284431a6a3c447818d310902336c78340118eca11dc222844319fe342401a8f031e0a3c2424584871c1e3c1c01185e910da3f2c7ed801103ca1d047774011803200443de4023806a110c2228f030eca33fc6848f090916383c7828023025e233a011c03508861114781876519fe342478484871e0e122c70782010eba0c7c0118e9f029a04ac47f81e51ddd008e011801103c605da095c31f0c161874221832d0e3a3c3201ac76519fe342423b80190ad211fc23d847d1e4a3cc470b8cdf1dee00d4058812b24ea43743e987db1d4a21b445c85e91fb60cb446740358eca15a423e8cff1a1211dc792847b1e6211fc70b8cdf1dee00640088e65006a18c486e915b01423a9475a81b90266114443685e9119e0c7c6614451a80a20ec22846318eca33fc684856908fa11fc70b812f1e4911467e58fdb0c62114266fc0190022337a2b4c76519fe342423b8445003200447898f17092e124c7088f150ad23bc466fc1e50f7b04bc05045698eca111467f8d091e2e124c78a8d3d088649443de85370e763c7c2b48cde8f7b1d942228cff1a121ef478b4d0988ee184c30584451a123c4c6838f209a13342423f8d0b05023882688cfd522d1342e23b86130c161bcc3404d0988ee184c30584431e223c14683c6f10d01341624684791e2933fe3b28d031a021bcc67f4d03888a110c6818f0309063c22681c479091e3c5a67fccff0ec9340622284431e2211e47904cff88ee33e6309860b0d0125a64b48445088633e267ec497272933e667c8e2d090238ba67cc48d08f638da4b4c49512d1330e3ae860b0c3a1c7422184470a9e135c0a1868d19864e62678c31307f246da676c39328f933962e485e699c708c4119879299b31044a744cb9995234fc6a08cdb1e5d1d964f287650b4632e23b2c9fb19b2279467185e90b06140c3b24ce393ca110c43687d31f9649d466780b10d1a4b62569cce315a6110c2f88d351a623fc2671c4431e09337e309861d0e4d336666c89e499b717bc7f84cd9997233642d189fa99b332e42e38cdb10da336266dc4f308861f4c7e59275199e02c434684d899b3160c2cc89a1998a1792467c8cf04ae2682668d23d088a521c0d58952998b172c4f74cc3a016333a65cc443088e4fc42a58cab8e16050c97d4ca98be635ac2f985ed1ade3fc262dc0b118a34c746674ad388863c423b2c443088e152426884d30e161a34058876492d31114221849b09123dfa449c51725cd224687d801e90731274314802f089a20e4422487d822201fa422c051022a1274041481b80a6206a41fc057005a41f241bc62b0ced206e01681c10109202e2ea85f88ff70fb434b85c30ec51fce1fa92b48f9318fc3b390a08f5b1eb47988f2309063c523dec7411e391eb63d68f25090e3c4a3d6c49909023c5a2aac5bb0b7e15dc6598ccb197233041aa855518a11e2e1f787bd199d1cce2dd950285733324399873f19960ae4660475b8eae1bdc937473180aa41e237dcdd30e661cfc6ea82b91b9d1b3e365869b85b613aa02ec05d21e119be82d90190ca21b54863465b8cc20182325c6f70eae4a1a324c5f30eae1bc43be46478f92) (ReplayFast.packedGroup 6 0x171498a82088c3b0e146de460b8a56165c2a44451a14a134a223c4fb1d5d11163ab877e819b004406180cc88870044065904080470034861401988165192008c019088a00444a9840b195227ec0118443088e47b42d3860b125d0066654801913ca1bc43c0878508a234242838d0288a313cc318401188a2004430e8a0a88a31144497461d83f61d5c9f6460b888a0f84221844729c2050c2a5456987c2539a2a7c0f9244911468b880230c1618741078d130a9d111600c89d2804711144fd8023197211144fd84510ad1111622285dd13022432222c019088a274a292c4fb29311116292890d14160e2c2e194970889229e27d88a68a4b149447a887710664aa448648f58bd213cc27d8631140923ae2e18dbe91b31e14a06444588a2111447545258a4a2362475c5e50bd2172427984e891cb13ec2f448cfa25a21b2463c3dd070a109a428c5d9006914962928ca913f515a627985688a4f1dfc8ca45258a4e177429280190f0a1bc2292c52513c9149e29289e50a4e1bc668089208a4f149429386f10b520064463872f10a1231e228844509e64e1a428c4450886342492890968a4f114429385688a4b02742228443119e3c447908e210a4a23940878477118d14960178057021e1b3429288511e5d233e46788e511ea23ac00c89fb29161e1247ac019021e11142218eef1de23834780802f00ae1e14366852510a23bca475c8eb00320e2c1c4899691d7006447a838711d5231e00c8451088a110c3c28f531e223c844638e2091cb1144291856891bb16ec2fd48cf84fe370a463c02f24b9077e0ef939c918b162490946478826191a460c38f208d22fe2c98dd880330bcc00c46139dd63d441658e8c843305f42f74019803224bc65489fb043213cc309801911f222fc46085c5119e21b43e9923711ba231c46283eb040e050c68248dd995227ec2e288cf10da1f4c9048976917f114422288e511ba22fc2e29209113e1f4c06f886d19ca13c2460c019118123e62848218919f184c10c84f3195227ec2f385e90b9217342c18cd111f923363e9886d29b9191e1c79164827b04f41ec4019843200642798646803308642818219203a02c48e281f900323fc4309893f0de2233446788f8927f086480e84cd07ea10ac2a28773127d252e03e811e927f32a4468c3010ef9233e27985db127d224e9e9886c907739a476882a71e8d195672f8ec7054e3c62324c0bb1cdd184e8e986128c8f2484323461385fe0b9c10c84f3195227ec30992b911b233144bb892f13de18662c392168c27186430988d88bc320d42c385e08c2724bc4bb883b113d155e2f087fa8433111422188cf0432155c04d85a7097d155e2218dc7119e155c10cc97708a2111422184d10d1a13b406f90fb119e4e243098ca913f628149d886490b0608644a585c307da49cc4d0421993de24340bf85830432170c5054613995227ec30984fb0caa346446c465593b6233c6e78451088a110c32a88d1097d195665489fb08a211142c184e9271243ec27685c901be224c30cc5c5125d184e22886190c26182c222861d0caa0b9c4efc89109d9195608788cf08ee114422284431e0a3c4c7948655013a45b470949818b2627ea49fc93f130232a4a6e89fa919f233c4f2498190e20b9c3dd934f1301233e4678cf91a05276e22184d2919f0c1446748d1824213b2467cdcf00322b4c2e4844309a21a3468c89e50de2160c9d88ca913f6233c27b8d091a05233e46288d107da170c3cd8762912717944358fc51bc6243200cc451088a0064a4946498dd6224a00cc0190de2191e28189e4803316ec6f480190c92233a00ccdeb1bd21d5c22181270032276c26b86472591276e30c860b12c31bbc35a4647a03a13346a940199bd2140c6f58de9024e110c34684d725920f1400c864721ba10aa323c4431bd21d5c222864712c2277c34b850713b537ae2dd8451248937a622894949bcb120c24e8e2c9bc7254c8d389ee9953008c65484510ad1378620d878e9bbf15141a1454f8886111c0b3854e9bb323fc91b445188a2110c6ec86e109a137662838450806b03e401a4d19888634626e9c40b279d330e90089278a8a479a34dc4090851114650286130c321b2c493844508a2174c34d44519986249c22885830d6e110c4fd84fb09a21a346e8d4d10bd1330e30986190d96249c2288583088a110c46c80fd09d6134c2eb85d30162034406989fb13de25dc49792ab07d61714a38886c924f141449346478c8e53ca493c9270c26186417386ca924f13cc281878512422792460ca0b002224ba3decffb0439155e223844323d9114630c86130d9640a422887bd0c32182c22284431f86140c25f84d109a61ad40688cc323ce175c8be88d9004627ec2228a0513de13ec7898f230aae3ac2228c6f113ca008c22284430a0612fc04e84431b9e114435984d088a327ec3be8f2f08a2004449384fb1181373e2218dc7a592134a6e1c4450886143c2604dc188164a426dfc3e31ce536f6a558fc7248536ee0bf8eba9a07340c22284431e0a3c4c23e8f249b7317141f094ec9b63170c1f194ec9243110c4908f10924f00444934daf8b8636b61f190b09b57122c7174da9a402479c6d0c5451e75367e3e684269b3b461c4364d99a88e22da6cbc6a92381365681092369b1b0e3c21c4d87829a074219bc411066d))))) (q (q (q (ReplayFast.packedGroup 6 0x328e7d0897720b930ae2e6932895a70f8c8d884288a77530c3ab81fb0bb6170429684ef09d62b4c343853b0ee52b4e27784eb0d0e134255bc4172851156e23294a48947156c2514a0b8d1a4d023e7c1430fa64e620eac1d50f9e109a502cfc51f6527ee1ee942093df175480780110f1d279620589dda78a086a4edc38b07c636f24e9c7d31f964e647f78760936700b402a926b04bd025604a808f0049268682990be932f348468f862905163b124c0c02f0922015492549778152010c00849539f9e0ef4108493fa5d64822497c5d5080610ac1089235201e1e3c054801091eb05341c292eb04051a1e343866706dd22ae7968e8d022a387a454c3e3280d22163e888ad0fe51fae2e390f90fd61e2a43dc45501ae134a3f9d275199e1fae058868d25291d6e0c9819d019900460088fd08e9f0044a3b473d80224c6239bc01125c50a4e00882928e670044a31472180224bda34ec01128b11a4e00894348d130044a1e466f80224f52336c0110d11196e008910a8c9700449ec462780224d12310c0111151185e008938c8c0300449a845b5802243b22b6c011213d155600891be820b00440824501802244e2271c01125690636008818c88c30044919416b802205aa222c0110d391096008902c87ab0044884429180220a421e9c01120990dbe0088620804b0044012435b8ca60154016835b04be0dbc1c1808486df18ac8a487a686b70154315802d0fee1ff481d87ab048a0e24042432d8dea1a0215ec055224e0ae202ec4830a02017215dc77d01690a2e03484ab212e11d2124c11520e501868778600809b35bc124804d057a0cb4030864b0ce200142dd83cd07a60a2c15d90e529760db433384ef11560a1215dc28b079a0f4c1b584e3057615041ad8dd5091e36d21adc35b091e54421adc5412a1d0aee14583cd07a60dac27194f685170f4c30b86710b6a150402083cd0eae0aec1b594f706b60a2a15dc1dd05750d6e85e872a80c30cb415e804d0ce209246b78005050a0184145c7570efa0c043974061800a17cc6a08d251a4234b4315873b1ace440469e9281051601821a0c0110fe50cb6137824907aa0dbc6b7804d057a0d6c1968425068253da212c00507a60f141a181e71a1e2adc65781bb19e90d6e00283d3078a0d0c1ad87590eae192c38e85410c7e001469e8d21195e34d46a08d53005a19ba1eac249009a0af42a2846086df35bc124804d057a0d6c137864b0c2d0d6e1e980750ada0f3433694bb06de409c3ab82e705d61dfa027c04f1a410d5631286fa85bb18ac37d42bd809a09246a487451a5901366a782810099013e696832b1abd01366a78d6f049201340278cc1196a1bcc0028759078a0f343ab83d304e20af466493fb22d60d0c33086630a8e0db4a8a8554857b33043a18cb4809f32d447a82711992013c9c08737199501366a7824904e2013402788f52702357c6b387371a5901366a7824904e2001415e8d7b009a10941ad8d80809b00146b88d7307aa0f341e9849b092a12247648d751af2137c26e863b0c4e013467582dd1afe0db46c182cb06aa25ea1adc0051ae201546b985bb0b7e43a46ba863b06b635dc862865b1b050d6e0028d711ae60f341e98627009a0db46c1835513650af66a7824904e200b41ad8425057a189c34987211bba36942228d928e4300b415e86270d260f4c1e6836d000a0f141a287211b36362c195835518551c8639e8d2c8d27368c6ed8d911be2495c84088408c4f0f341e990e506d64e0227ec9d90d2e277215ecd491a5a00b415e8dc51b1211168b487eb24ad0af6016805724b21e9c3d2903b20c645a415e8d910cb637c2212cd4f1ade1bcc124916b0cc234b46a4873d1acd0d6e1ad8d49091234f21adcd4f1ade1bcc1698d49092a34d2196c00506b635cc6c0832d19ed0d6e836832b065e33ea15dc06701420c0c17f877e85730154a71428b8cca356a124cd6f0eb635bc00282b9049218ac312862724e235f2124c4fd1ade09b412482b9110a349402a834f000a0a2c1ad88831102221c81d90630f5610dc15d84251b050aee02a800505761cac2a990871af210960168245206e02121adc6530eae0d6a145c2b91ade09b41248d250ca61d5c145888306b71ccc33b428b884a0d6c15c826d1a4a194c117828b10f5109612489e286b71c84442428b9ade09b42228249110a34941ac835b06ee1d3c3ab8c8d086e31b41f18425105220ac7e5828b17ba0b7c17b8c1519160a3435c8ca310390a2e145869328562072442c4fd057209246b7826d088a00143ab88851afe363c21b865300aa097c7e9877f11021b3441b488589fa0ae41248d6f000a1d5c326892f00aa097c4428fd31d92220421b86d319de1dfc3768d7c925f09b469248858c9a097c7e988810eae20dc399c6cd24dd13f613e82b9049235bc1368445197a32cc66386d3000a32c43298837110a215465e84370e5e177427e46fb8596016c83c42b984fe353a124c27f1a9e35bc12484370e65092613e82b90a82092424e848f196d09261248cbc8573185c15c849d0df52486155882a888b10dc37384448c4f001431586271b0116d6a8485b4921b1b7c9b348fda23a19da47cd0c721ee220a027c759079a0f4c1b6836b0cc2013a47ac0050eb20f143ab83d31bbe4fea378c66d297504ee09d8ff7077a10aa318c40b07c2) (ReplayFast.packedGroup 6 0x37dc24a947321ad17c611b815504760db4306861f0be21d5c6a245f183f218340078239002e08ec00e869d07b2100c85042db821e003c00e80b91cd603746af83751aba0b6c20190011fba341216dc01d001e055400b810f017239ac06e874f1abe0dd477e82db0be210648038e8b0caa0e1ca2e89388cab24d407389788be30b6c00e800f002e1d3c6af8375046a3b4c77e8d5d046e08e411d836b07b205e41058ea70652256c4ca89a5126a102c9e79377105216ac86442db803a003c00b874f1abe0dd411a8ed31dfa357411b82390476106c94c83d904163a9c19489950716239a0aac10f0c1a08dc30f834f07220e540aa85f10e3a3ba416d827f04fa3d0470e865300aa097c7e98881205208dc7748653046a3b4c31583070d9a141c33b849d1e550b6e306861f072217c438e8155069e02e41ca83990caa1eb439a82c7046e3ba430d860d04fe09f417582db1e82387435a8f4f0ca644fc35d8f488e6b0b1c11b8ee91d16016c13e82591c3a1fdc81187348f5b043c8038e8b04fa0c1c70e81150a0e3caa39ac1151e5609fc2658f41010e3c322f8c10f001e00741a780b907220e541cc865501ba07e43ab91e70806400420c87c9122e425c39a853f123e1dc43d685c10be2505a3d6c0170c2a11d413f87ad13c1247e08786a9060d1cd6087800f003a1cd406e4917a3ce151439a47c9821e003c00e80dd0f921cd248ac7850ee11f26087800f003a03748f385450a0609fc229827d09891cd6201810f1fba0c1a0aac10f001e00741a780b907220e541cc865501ba07e430d86150e1605543ab840324023f74800841b08321e1480383638d964a5a0aac39107321f24385810f001e00741a780b9072a195406e81f904020ddc11c86fb132a26941d2882d106209a441381550286082c9b6899908a624541b185a30b32267c481899a86c7352413f83630e6a3ce248ac5830b1a1524295899a82ab1c2c087800f002e08d448a899900fa1654a4780a11c1237f401b926902661fbc3e28154922b114c91685511336168c4cf89038b8652fa37dc70f140d195637d90170ca91ff64ad870f12dd1956306861f0e3a39ac3e487fd0caa01ec13e8df68ffb08dc72c82351cae0cbc729827f04fa39946fb86530e7e015403e825f1cc61fdc2a191511cb91f26473870f12091bee11b8e59046a395c007802102ee394c01b8655065e39ac13f827d1cca37dc329805504be1fdc3fe90230f56021c8908e5d0a82398a32ac2371cb208d472b827f04fa39946fb862b0ca6015496a44fd92b6238c0a6891286eb07e467d40b986ea043c32a8215200e25cc05d80b90162003c00b84fd1cf6519c08880e71c1a24542818d01014113f61ba865512e60e540878215200e02c411a827d060e398437786f709fa04447104655929e07ec2ed8973017602c437d8973017602c4495861b0c1a083410883c5214a134c4b084d686eb25cc05d80b90162185411b861f083240a41738655121e07e410883c523e6425c39383748df7405c4954655939e0f7c49581f904220f148f99097121236f44f544fd9cee0a9c74342dd85ba0db21aac23b046e0db411c823528620f643e4804e85bb185430f8726817325cc1bb823704760d3c68182dd06da0dac48b80b906aa02c49874355821e003c00b80a109fa0a9c70c811706aa3c9a27ec2351c12045c76483558dea51d205cc23519f202e405d80b1021e003c11c801704760d541ec86fb123e028487286551a120a9c704890300fa13f2481c9030d2e2412684c3770c2a08dc11a8ecf1dca43443fb903b22d23d248b5947499f3347c1538d50923f02c496749179a060ddc16e8917123e043c0078017014232be27980b120a1247e681837705ba08ec48b81170176186c3068239195e32b41ec86fb19f21ad248bc377122e342448f8cf98dd651d248fc0bb0162186c30683550d6a405c37d8cf9200201f469f8503123d342605d861b0c1a08e411d8e13195e32b41ec86fb12c1245e05d810f0c36183400780170142245c1aa86b50df640042818d3e922f1bbc3768f2e8df70ff420183f7122e33e41c2891c86ab186c30682350eae348435a82a71aa50b7608783bd08261064687811302220c1c11b800f002e08d436682dd1d823824764828101421bbc3748ecd08ee3b3c1aa8ed085bb0a9c11b800f002e08d416e80a11a120a1216ec6cd046e11dc33f82dd1dca3cf4793862b0df61ba47a342dd8d9a1bbc3708edf1e4a0b747944d0f883610648038413046e003c00b82351cee39e41538e87060e343c37786e128ea3a147408e89014218ac88692811cfa12ac73f4d0f8826106480383070dd63a1a684ccaf195a386480086eb0826341620c83069a0747d405d892a9a0308dc11d820d0422075c1de836a99f7104c1fa900099c333849314cf991b602ec471435f86160d7a67bc71b22a933d6130904694c3095c5304ceb8bae119493e4439a75a4e6209ec4170baa4e3c7d0905d03f61d5c1fb86110ef210e4056813c997732ec10d4ce59dfe3bd439c8ef699a317548c94ccb88164c4c994468b883a403a14bc2970d1533262c284f70bd1331e0bf858928c9331607d9110998313dca6e4cbd814238323dfc7bf023932e62c485e4996f174c28285fa99470fd41088ca3085532d62ed8cb39f9e4e3c2714cb18b124aaa654c5ab0439)) (q (ReplayFast.packedGroup 6 0x175c4f3460b89e613ba2cfcc2b01ce3fea1b6cf471e521b5479f4355a05e174c83b86ce865f0fbc2e194e1065e4dda1a4c3ef085220ac3e99275016220c441385c326ee1c2c569868d29c2050c2e592ab065a160c2a8834908a627621a4c447259e232a196c585255506ae1b6859706aa0db4495832d140e167c30581ab069224a44b94349846a26ec1f0840727c20d2441e41ab83561f261c5838111dd06ae11b8235120a0ef49c981ab12dd167e1aa836d0c1a003c010861f0b3e281c1968943125515ee3e49242865b24ac1b68a0712fe23cc2e8852b0af606ae203832d035626ea4bfc37707c2109c3e4c83d10561c2c3e448f386aa0db4306800f0042187c2cf86150c3e0e44394460b86aa0db4306800f0042187c2cfc71d02ee3f321aac36d0b3e0d54295816d11e6152a1aac60d0c3e1c742cf85d10c160d542fb47c98fa61f224b7c5c707c210a41a4937692c31024a69494387f2241249ec375105524d6a2b8862923f0e4467a47cf8b4a1b3a1a4c70b10561f3c1a44905847608d4473c34519560d0a1b6c92b123e187c30a8727140e241411b823b046a0ddc1c5838706da242447389a8920b171c11c8235125225cc49a87d31f9649d4667883501621a3448289a8926b0f8411b823b1056490c213894f080a46341b68909269a0e444d449298b8e0f8449f88d5125220ac9218427129e1024712898c9253171c11a87d31f964e647ed883502861c2c4d483910691247e30f86150e4e24ac1f0823b046a281c4f589bb122e171c20387250ad243e43c5883d10561c2c38787d313524e640a1834b07f225cc1538ed4922f0e044dd480b8b4a202c8f79090920b0fe416248f386aa4672473c3bd263d238e2e183e3070e345441a48df8b86516c46dd01f297d22468bf85f6907b4f0421347498b1a1c943a447f38b9a164c3eec5c30bc91f269cc81431f990ad62c682b48f5b02ec101474f8b864dda39ac0e7131902e605c8993135e0e14477404f8b46013a37dc52321591b9624791588cab27cc34b89668be3105c1fb90008b7f08dc00b8021047606bc9d481b285b73b5c780832905b51406a03890e89b7136c278444d92521a5c48943758fa63f2c3f943558992132c94a433f8e160cca196c40b129d0b6e19592fa856b173c0bf89e48417003c00e940d01b905561f3941a817302e41bd837911e502e6473837f1329013e28a85fc8073043c0078017003a02e40aa80390e16013c105874f01ba396c14087411cc9082e4d480390e160ad49eb810f046a02e40aa803905b6013c15a870b04150b760fc875708064002105c09f002e008410582dd042a06bc196420b803a003c28180dd013e186c30a860d046e005c010861f047612dc25884d104161aec8f383bd0d6a0dac17586e111223faa105c01d001e140c06e84b709a212c40fc831f04160cb48be841b205243ec1aa86e1060d0cb630a82370c3e1c9c1b842dd801e007406e81f9046a1f7436792c10416114c2a485bf2002106c22642db9cae0cac72d42b5821e005c0aa82370476013c00780a1253200e415a915b03420b6c20c82dc85b708d438587dd021e401c19682db01ce24f44a085850d9e250a16dc97f130616143678984856b013c087800f002e028411a8155007208dc11d9299021e3dbc803832d06d6104c05c800f003a1bec16d80e7056a24e2196ce7b065639da16dc00f003a25f415ac387085a037472d404f80721c2c0aa810f046e08ec11a804f06d63dbc209841b293617c480386550df626a2027c235046e055414280390172005c1a7804f1cae396472d8df70c660cac01682450fd21fc47e987ab21a2210472f8e6d056a4394731847724ad013e0878155007208d411b82850e16186c306800f002e007406e874f05b619fc19686b50ffa013c4d189a50d2e3be46a98f4d0e860dd43c385a31e65013e11a8237001e007406e82850cfe0cb4385833f0be2013c1ba433f8e1e07e430a860d0c3e08ec11a841905ce272c1c38d2d1d861404197820b1d390cb60fc875708060dd4682900085b708d411b8285021e1854306801704761a0419682eb0dca0b6c1b6841b200e285216dc10f0c361854306861f21ca277a01cc15501720d3c16d80390826106c20c833e8d77003c00e842b01b9113646f8942867f043c80383bd067e15142a386bb08ee17c41408307089a145c39a84bc889b08dc22647358d9a151c087860d001e187c00e8e8300b61cd473280dd22e247c438e47358c2a08d4329825f1fa6220433b8837132d17c611b82350be11aee08786150c1a08dc007861f046a007435d82850caa0cb438e8e6122e2037235dc00f002e0074050820f01ba396c39a8e628cab043c30a860d046e003c11a801d050a0c1c19686eb0de639848e080dc8be30a1433f8306889b3b6477087451dc50cfe08790070c1a003c30f823b046a00741a1871d23ce037472b8e5b1ca2394c194865480730b6c0aa80b9021e08dc007823b046a00741a7836d06d617c406e8e571cb2396c19f85450a82394c72e8e550c6a00e43f487f11fa620f4868844d1cbe11dc872433f8172043c007801d05b617c406e8cd3047233540aa823b046e0dac1ec8e5b1cb208d472b8e63067e394c19481cb0d7607c439ac7450502399235dc8e711b6238c38d932312090cfe19f8547215e39740eb803b0c6a) (ReplayFast.packedGroup 6 0x4bc0928e89014608d4768803311ea0c441d48d591aaa02e43ae8405061a08ac3b38f4f05ae0a8c40e87ff0dfa0c9484242d780660d5a115c235107625ac140836c825b3d4c11a8ed10a0223d405c83bd0c2a0b5c096850105ea182c05890170456257c25a83eb123908ae05890170a0223d411a8ed105ea0b5c18683a91ab23554202822a85af08d4768802d1ea60c4428080b91d12048c73480a50a023a24091901705ae0ea440482f51ab23554305840505a225f4115c22b11de2072052c29d014a0d5e82c9060845708d4768802d11ea3d4c18883a91012140417a8405077a0edc1d38429105e1e7c1158e8905a20b5c091898912ae39a415387ff0dae1fa47e9913e845708d47688f530a0202e430a822b025b39a40968f29005a0c4434a89810ee63d1c78583571e7e0db424e884521d633ba1abd16b05a611dc86c8f1a8457037c03b8f53046a3b441888501016204c4279822a862318bc31983591e8d0c3614e82c905d2255a115c0a3046a3b44016805b1ea61d7430a822b0ffe1fa43f787f106ae22743d58f3f0db643cc45e84770f1245ac18683110e263d3a3ffc243048a3d1c19283598ece3d3a1abc65300b61fa43f88fd30f56097c879835906ae11dc2458f511d6e439478d44b5875220242808f5305ea35646aa82351da2182c20283bd138e257c25a87671e9e18cc4878efb05d209fc13e897d1e7e386c144802d103a0c943ff8f290a3219d44df47ff846a3b4412282e904fe09f43f8897d1e7e386c3d5884505a11a5609484cf1c36260478544b58a020bd4305895f138e0ea46ac8d55046a3b4447a80b9080a0ef430a8f4710761a5414f812d02522074794836d1c3626043b98f0b22d609fc25a82d31df63cd478d83510ffd0ea628082f5046a23d430580b9080a0ef430a8801105222541d489050852271c4af89130d1a1a5441d812d02523ca41b68e1b0ee626048b584531e15244e6ac8d55046a3b447a980b91e8e1b5c15786d90ece02c401984f31e9e243c77d827d1c3604c402a849d01be449c041490f847608d41bb832b068a2652482c60b0a0224144af83eb28a22472482c50128a223ba1d4c829075210a44af828905d225f247ac61b0c2a08dc77688731dcd23be1ef83e11225232e31a89808c170bfc28045f1881650942be450191aa02e605c85f1139d02e605c88f4840b0de4185933c8173081405c82d9a3ce100c3548fdd0a0e4d52105c5db243502e6102820b01724692105c9730072232c10282dd080a100c2f8810f279e20a47e280b90416140416b82d909f6182c4778944817317c405c878491df15f44dc48cb840a0b742f880b9021e10749028501a34a0c1a102c9052052081448288f511961d5c4778925121e13ec2e689270a023f24414883101be3f144138fb30bd205e42c189290b0e248a494c2370472175c84b91a1079649ec69f42c5847208d41624927840a0f7c48982df120923be10288f511de18c44a748ef840a23d411c8235016202ec477811387c2102c2e68db90852044c985420591ea17c44658239046a247449c89c70b9a13ec90a895f0802081405882c4840b17c447a85cd1196271c27d891d242a257c20085c50bce21b43e9823b046a082410283e7028649b44ca49198b9a30ac27d87a291df23bc4984905821e17c44658905281a0c1a482c0b90be2232c3c248f5817227da465c10f2602003c00e82f701b917c69d885f08417405c08792e1041517c617385f1129e17c4465898d021e401c07384311d1d232e2f8810f200e0fdc3ab861b0c2a08dc80086cb131a20f66918ce70596355a39ac3e129c1082e8e0820a8e530f7422346bfa916095a2fac9190176257220fc4031a390d962e28fc0817302e4201883d119602e416e890506ca107420c87c9080a0e94414882d1f8a09a420f890889b7167435f441f8c3e185439489bb129e05f42be821713d6037c9c889e10b3a142c1b3c46513410d961b280b909b626321b2c8cb0842241447a870b01720b7430d86150d96107c484838b14020e94416879d124e174c38f836506ce1d1c45185831d5a070c2fa84f325061cd44a745f58ce217d43b38f6b0daa1b4c7ba49279196108448280b905ba1014484838b083e08dc493837102f20e944148fc5129e4c0c4c649278172174c47a89270172232c1bb898d074a20bc3dd90170bee02c4279811b01ce253a47ac8cb084202e408788f4922f1674a6a4905885a02e247ad39f060d232e4658779139d232e05c9201139e472c88d44fd8812263205cc92b0f9e32dc3bc88cb047208d447a88ef0042003c0bb8039074602e472d8e9d017613f247ac3fd047608d494a86cf205e1d9c2a1834a91e70f8447a48ef88020b122f8c1fb0eae17c2465c10f001e007406e87398d663ffc36785050a82134226dc2c7021e1d5c30d8615046a0b7420182110836105c8f380b1107a1b2c39c8ed114020c1c14d939f234a424c26d8f0b09f2406a41ec77525dd1ce620182110162479c16e8417083610142e9875714021ce48f392010a8a17e239cc9cf09b61b4497a8fc312e5136e30f86150e521e1430d82c70d9608dc00b8739139e245c1d288310f42046c06f82cb09b644440ec8ed889b717540fd80df0596444426d8ede8e7318543068f511e52142c2f986811e6a1ce479f42c58d660b12305c4fb0c16))) (q (q (ReplayFast.packedGroup 6 0x17c03587a70103408c04041ada11a3c7a040c02b12fd01ae1388eeb00aa00ac787805f21963aa4017925710363ce475c84af1e3e09c4775914f22d215147aa405f84e23bac02a802b1e1e00bc23b847f092a124478f8f391e5a198c25784df0dea3ae48b583531eaa45a43f48fd304b213743094037a2a2210a015c0371e86072401580371e86150c02f8ed504f63ce477f85470e863d5202fc02b006e3d0c2a18f391ac6359c02f8f1f095214f40408eb90386139403540818cc6425ca51406b805a01ac2708f2c80d700ac02580371e86359c02f8f1f1f763bac02a85471eaa00b42a18f39093602143d3903b22d2129a02fc06b1dd600ac01b8f430a863ce41398eff00be25aa035c02b0a863ce4244802d1ac6359c838865d1d7201ac79684cb099239b47a590a50c5e090c153924d0fd226cc41f81b91fa60d3c087811122ee3a34163821f035901ae016802b0a863ce4838865d1d720924746806b03ad017e319802d24b20cac8bc40378056151c7aa80370e7e3ce201bc543005700ac01b8eff00be26647a1406da2b652ec09786671e5a1b4c7a8403780be3d0c152807f04ea3b54036827d1c3e00ac1298e6d0102015475492690fd21fc43d5838d1e5a00dc1ad425384ea3b5402f8f4300da09f470f80550c563aa41298f5524d21fa43f8903b1fa61eac441825d057219dc163810f0d9a3d6421b82c11e961b542658f2c84a71504015406d84ea3b5403681f184fa387a036c05f1e86094c02a848b093a3c7c79684dd03e21fa47e9806d04b907c614f802a810315047aa403789923d2c01b82a7099639b201bc05f1e863aa401b825310d21fa47e9825d09ba01b626f8612805707c477f808100be3d0c0f88eff054a3ce40368e1f1d5200ac6b08d650c5610bc77580552242205c3d387a502f240ec7e981e9048a097c18f834f074610dc7ac442f83e209b477f42a58ca601fa0f8c05f12ba3d0a040c2751da901fe1368eea80db3ce402f89431e85017e0e48ea900da02040f88f2d1d1a0454015805104fe09e41388eff1daa3bac152832900fe1e9c02f903b1d72091425785ff1e3e0926242824883e3132c13f8e6d1dfe00c41408e1f054a09e42708ed4810302040e4c2811c3d020679c806d1d1a3aa403b80510056072413f82791dfe07c476a832909c23cb4455849b010210bc3d38f1f207612a41228a130c5e263409844e19d1a01442658e6d10fa1e9c81d824309923d2a217c05101021e94831908d0dd501b6270806d1dd610bc39844e189c21cc613c8ed489c33aa427086eb84e23baa270c4e11e3e137c0eb8f2c89c30a0470f80371ac6359c0eb8f2d0dd6412c24484e11e711bae0e384a784fe3bfa217c2811c3e00b4035806f1d723c7c8388f390a8615047548f55037604cc8a541d783ae3d0c1408e1f04fe3bfc2178477090a126c78f8f391176139c2a1856f0aa63d44754944b1d7110be0eb8f430502387c13f8eff054a00b402a80850f4e40ec8b48f55085e151c754442f83ae3d0c13f8eff0502387c0168055054a02143d287a720760ca4122862f1e961bac169835ba24a3c7a152c1cd038e3ce42a18ea8853f150475492691ea9075e4448e6d099e3d2c36a829f1c3e075c24c8f3904fa15043a08efe83af019409180470ca618ac33b8883110240ec7e991251e3e12ac050827d1dfe41548ab81d6853f22247368123099e3d2c36a86530c56037c6b08d631ace359402a802d093a0d6c67787311dfe220c4408887058e40ec7e987ab10d2091412f8085054a0a7c185840d10421e4c40f881910564a041af84231e3e05e40e1818300de089479c842f094e158c633488981be35846b2899b1c3e015424e8117057b222415e49a192863ce24cdc27d1dfe1d1479c89998a821d063a08f5483af3aa40eb8eb8932f139c746498d899e3d2a4c1c4dd1e59260626e8f5092ff4504787496b8a8e3d52372c64d0da6123c8638883204618a43729141005e3b5413b8e1e92bb1d1479c49458536406a4a1c27d0e8a3bfa497c9771d5124a629685c0924f170c387906710692496268845b0e2522ce1c4870f11660952491c4030ee5244e317824325ca53ba487c3ed28ae1d8a482c86d196123d691b902119612316337822891830f8473948bd870e0a8a44ec3e3262506fe1f0882910563f143e98fb3037e081a312c59b19ed18761ee861c8ae318942b84895891e33f2162c401058920ee16e892e8fff104c46047ef87ca50ba393d38f25f11c4e0fd93568db7106ca0046c387ce3f9a34ac40925e90a4e310829284ab0f9412a45558706460a25ac6150aa90ede1f693348273103c09c43a98a12425c89a81ff03fa11c40668025074f116c269436d8a121b0a1aec8c529550d6629585990ab50d5e3ab834983f2425a188c5d727cd0c3620192e123810b5e27d94dc8547367c2f2422b8eae503a0dbd327105504b650081278d9a0b1c30d8615025a4de410a904510563f2c4148fc5046e3bb420482c7002e00741658e8f043a04342d581270e0a1b44797412d8d9a08dc7768d6b1ade102421082c70eba186c30a86cb1ea60b2c747894f01f60c1c7e19097035624ac4f5834913ed02e605c898d0c3e18543938f59046e3bb400b8021083a10640db8ebb06ba26ea05cc3cd0796425a019c61b0c2a42242808f5305ea04b470d81291cd2) (ReplayFast.packedGroup 6 0x1fe32a89f080db1024205893280c30c0c007405f874a3f8412a40399f8a2212010c5cd1995007e3879376803b13eca75400f803e0c04036807f00c200842e1801f11aa0bac17b897d12be00e414489af081a003c00e80b100be45c44ca405f881a0fb41448d6f1ad235ac2e18751046a0c2c1dd881d0f8e1f94456868d18561d8449c870b0bb6141c26890a5216500761f682351dae35a43a88e6f04220a9c1fd876320d22652007c95f001e007402f891c80ff007c17b88d5007201b411a802100c23b5c11b8eed003e1b34007801d00fe24ac06e8e6f0bea101c19789a9024e0ddc4b7407f803e0bac46a803900da08d401080611dae08dc7768d6f1ad235ac1f185c30ea21b3403f8085024e0ddc0d5897913261024144904506a241aa0d5c00f0472005c11d8235003a0fec3908345080a514a093c3a51e0220c413e827f104e38847a2802d0ca618ac122903b110620dc05cc4f7298d02168b8895a80ff007c17588d5007201b411a802100c23b5c2e1807f010321841d2407f86f20caca30897a804301b403087510042007c46a89c500fe259c12b8039133e26dc203837906164ab441582eb130a35a4155407f85ee007a036c0210a021e02010c501140e007c8d587cf1212165c010406b84d244ba010c7cf139e0f8c2c1806b13d623542ea85010356154c81484fd085220b413480210f1e0ef420d842b0f92050c0e881831375008600b802100da06ca035c7cf12121f3c007801700d6168c050406b8f9e23542c18501139e06ac035807f0102102c1f1838b03aa38340a19143237600e41d140818b2e250203fc0170042154c0d78e01030605fc49b806d9f8600e2035c07d129e0f8c98885a30b2e275200fca01003e01862808a0680bf0374324401f8a02007c3bf805f003e23540308cb7016a13ec4e782351dae35bc6b582371dda1854306861f047624ac09380b920020acc39b82bf1cde26a47a6824305b60cbc3f48377080e3f4c1d2825b105e194c32b91a280c33f0c02fc01f0a020c1c02f8061058e003c11c8017003a01ac34b806d017235bc34e406d8c1a187c38e87fd1ead01ae306861b0d6a3d32030c01f0a021dfa02fc01f060e140446a805f0356018202fc05f00c3257c95f891c80bf24ac95f896709f636e4030401f8a02007c1f983f507e210d4219860d0c361ad411a8f4d0d2e113416d895a803f140430d86150c1a017c00f82e700d64004365804d05e61ad44a785bb0f1e08dc00b8235259e140c35d938909d2134425584a9050a0e540ec406b803e07ec4a74061a05224c200fc2e7042a017c46a861b0c2a183430f801f00c2039c6738ce920010186030898509f61734a7582f312ad018630d861506c5017e30f860d0c36105c30a8415003e10c446a850105e61ad44a7805f2576255a02fc0e71d361a5c4b940578b862b4a029c1c50382385201bc13300b21e22015c05901461eda006c05f1e8600ac7878037092e387c03680531dfe00dc0158f0f00be3d0c2478f2d08fa3c7c03084931e72125c70f800d03ba078c75c8ea920aa1fa47e99157010100360298eff006e11dc0158f0f00be3d0c2478f2d08fa3c7c03084971c3e01a42498f3904de04bc77590dd01423aa400690550fd23f4c8ab8eb90ade137c7f5405380be3d0c0158f0f006e125c0f8403780563c3c02f8f43006e387c0178053035a1e9a029c05f005600dc029805709823cb47878e1f1e8601fc03586e51ea101fe02f8053005600dc02b84c1098a387c03f8eff1e1e3d0c2598eb90ade00bc79688451d1a02141c681b9038e39b42df892e80ff017c01580371e1e387c0178f4300fe220c0d6d023089d01fe01b8e1f00be00ac02b807f03ae3cb47878f43218e1b4c7a8845f00be014c015803700ae13047878e1f005e020c27388aa80af00dc70f802b1e1e017c7a1845f006e387c029805f1e8600ac7878057095a137c23284691e723a3402888b110ea3aa40dc81c3213a3ae202bc02b1e1e00dc70f805f1e863c7c02b90f106c2210a035c051132d00de0158f0f00be3d0c31480371e9601ac79686d511fa017c7a18653010101ae029805f00d63d0a01bc2771daa07247a8826f1dd600dc02f8f4300a6087c7aa873f1e7212c40d6421f8dc200ac787863f1eb21d9c4a29012839300ac78782771daa017c7a186290c9a23e402f8f4300a61b4c796806b89762682029c06b1c3e00ac787805f1e860d84029406180be3d0c326898080a71fdc3d3806b1c3e00ac787805f1e8618a40298f390e7e1d147aa8eff1eb20a9421b807f10ea01840dc8ea9067a09b41d18eeb069e097a03fc05500fd014e3d3802b1e1e01ac70f802f1eb207240dc808500aa014c02b8eeb1d721bc478f41d780be0a947a141c991061e9c0158f0f00be3d0c31481c90cee19443268f1f03ae3d420e4c7a700be3d0c6b18d670ce6072478f81d71ea21b4c79685f30ac616a20ebc02b1e1e01ac70f802f00be3d0c2738e8d108a260a0e4c84300563c3c03592411c3d01ae035808184de3baa035c06b00db09dc76a406b80be3d0c329806b1e3e0204441802b1e1e431c3fb827d12863bfc79c90cd1d7215bc0ee806d0b5200f48174037805600dc787406b80563c3c01d805f1e8618a413e8eff00d6210c423903b21fe09141be90d080d7017c7a1806321e1017e0e484a70e62)) (q (ReplayFast.packedGroup 6 0x18625d89ed0b16018449685511406146c3b285fb0eea013450485a5082a25440fd841b0f1e068c14f85c0889f110421e844e895b10ec21e84ac894f129c4f645518d9e12bc3b286cf0ada14142e98551009a12ec33a86cd087610f44f6842512a207ec2e0853509a23c2478186af24bd15b62cb86ce8aa31b34210877f196d01860308765009a1b34210806b83f2174c3678cb70efe439c8f3406180d601841c5838722e223a2035d1e11405018648584bb0aa21654501851b22e242f44d589ed0e1e10944a885d500c2235c451806b0e4a05e46f089bc80c31754a2891e3077a089c0b880610f1d154650185510eea28222b1c07d03a915466cb8a0886d30da410d429f8a0a1b3c14f85350d1a316c817406b80d6523a259c0f100da478a20ac90b096627b48de8775082a282229dd0970a5607fc0fe853b033e11c48d0453b8106009422d854a8a03116c01244ff831615f41b4c3690abd13f62b286ce89e307ec2e9822902164a5c15e86c9294615cc273c04d0b81138e701811c89c301f470a8f0709923c52265c72b001913260208069014112ee3b289e28967173c1b78369295512be2d2890a83c7055c0f144ad9a6634ec1698d4c89533ff41c39456894f26f4239c72b002d11863e992fe88bf48bc3468c5b20a1113e1a988590abd1136291844287530ea43b1444592a2092449644438baa42b221ac5d50bf510ce229922f00aa1abc96d825a885f07dc220843f0b6e1f9c10d44258b9e52ac2c687e110b60dba20ac3ef0ef62744205838b0af50fce06380d700d200921eac3e324850f4e10d840b13a10f2e4c889bc877707dc220843f0b9e1634425885906dd0ea6346922e871b026c098436f888210f40bf855e86c717648d0436187e2420a1adc593293106b60b081ac86ab0e448da42978806530c91a81f90eae170449481c9052e14bc019816b27c613c4239802486a710fc220884a86a3141483f4341a5be15442a6907508b214b4847433d87de40aa04ac4530b4e47b47d784d30a5e14b403f80c7012a19e4262432f8d4200ca192c38107060df455a42dd87c64b5c9b142db80de22ea162c245225602ba160c5d503e21e3a014c03b005100462ed812d02760f341e2878f002210aa09dc1f90276170215fc3f5156d0af628284ea85732e3c0bf8c868567298461b42b18ba6141427442a589f64852001c00319690a7e00189248527000c462428b80060ea213dc00312ed09ce001853a812b000c04a425d80061d6a12dc0030d0d096600189ee84a7000c65942498006328a122c0030885033600180cc8023000c008423b80060d0211cc0030e7908de0018292846b000c399421f80061a4a0f9c0030d1107c6001866e83c7000c33641d98006196a0ebc0030db50726001864a8367000c31341af800618820d6c0030c2d06ae0018600831b000c389416b800616d2096c0030ad9041600181048253000c27140dd80060632052c00319b9021600184608107000c0b5407f80061112036c0030849018600183d480ab000c1e9403380060dba012c003004900a68a086350f31005e392800c801f0f742f840038006018400785090c36185411b823505d23bb476b8f2f00523a3c00b803300da3d3200bc029001e018417485090c36185400b809d0d962852019cf2f021e04c471084cf11963c42014c003001e1424030807f1e5e35a46b682351dae08dc7768cb7021e037c09281231c4250fc73784d300aa00a4780827f1e8a127415e4029846e3bb47108055005208d476b80330ede3d5c1fe916906561fc44cf89a30f5613d404140339ad61d5c3b590010066459c1588f2080ff000c65b800f0a120374030810f0c36183411b823505ea0ba435a8eed1dae3cbc7a6807f010a1b5427a8f450502388405282b902461e9c9448e6e814b183430d86b51e9a3cbc11b8eed0c2a3a3c036c06d26f102164fe89c7025a2622036c6d105962622028c0d10bb603ec4a940038252182c094800f0a120214030810f0c36185411b8017046a01b409180a510e613b450a8477006606ac0018e091c1637e432b805b059609743fb87f9204621548a084ff035a383a001c477046e08d40018ec11cf200b402880830f4e1ea48118855228213fc76d81ad8da21b4c26784a91e79000e23b81ad1cee458c0019260835b11dc01682b91196458c3d48e7d10aa133c25484ff1d0e1b5474241ab846e08d47648e131d023b7c15c805b0cae0b2c8b040a5801e01b409181290eae14240428061021e186c30a8017014a40043b4922f142a0ba436540a58c2a005c89a80a508ea42f43c240a588ee08dc11a8d231a3e34fc65682b90f4e1ea48118855228213fc698928509521b546a5406d939e01b41e581290eae01841aa878480db003c1748129287e1d9c3b481ab0eae1d7404282dd200223bc0fd8cad00da005c66b81f3001e043c11a842919a6357468f8ca1105218cc052881d064a1bf484282448357034c162412980c203743bf41278a12034426a40dd85fe003a042c00f025204940978061021e186c30a8237010a16f42778d2319ce334c140805b0146352c32986cb058e4032042c0dd010a003c0948125025e01840d5812709a506ae30d861509da13ac43985bb0ba6441c80041278c2a0a2c255804c81bb15e40074085801e04a4030861b0c1a182c17c86b5287d) (q (ReplayFast.packedGroup 6 0x4f7a1dcc56f010a1714220843f06a628243a881f510a604bc4a8861f03f60eb684b804d06d3140c22f435386a6242c097895103f61d5c84b80850ade17140fa8441087e187c4f685e510a64adc435886d076a0eb41dc89ab102a1f4c103871b0aaa050c1e54353885e15ba097c12f0ade173404285c503ea110421f8a090ea20fbc2db884d06a61f6c45b886d04121d8c2f380b10d1a13cc26a412f8ade173404285c5025e0da42da85e5076a0eb4435886d28ca3f143e98207028610ec2cd890b2312413c0de89ab137a0eac38d899113a110ee042856f0b8a0da46a385b486d30da4097856f0b9a163c4f184ff010a219c4d583e70ade17140fa843b088210fc10387d10fa6213c41583b51b6e343493385470e1a27421b4c46d081604bc1b485830ade17342c9858f1216278c31289ab070e32ec2eb850088db04bc1b4856f0b9a163c236450182f211948d0446d8eae02142b785c513a2278c3bb8a0308da179c43687d3040e13fe0a1931a88db15bc21d84fb0a02235a1b4c56f010a0f9c2c9890b0c4a26aa097c0850ade171409783690b6a018421d843d1a8e34cca548d3a86d315bc2c9858711f504be2b785cd010a1714097836913860f84205846d084e43e41d588310162163c41389d70bce13cc828446d87020e1c4da91ff13390da6097856f0b9a161c27f80850b8a16d41da83ad297e21dc419813193a226f49338130825f15bc2e689ed0b0e13fc4de812f026347fc4d5412f8ade04bc236856f0b9a02142e285b5242e0ed44ba924901ce0b844c7412f810a0f9c2b785cd0b8a110421e89ed0b0e52fc2da886b10da0ed47e288570fa60da410e855d297a082406f871f028602c446b8179072e0dc4098812f03cd04c621e8d3b026207ac25880748c431ab47d7461f8ade172c4f643698ade1734220843d06d1186e058868d287d185e2ed80fb0a1213ba30ac0b1260114ee2cd853a8c2711942819386810b018404289f8836f06dc463460d8a0648ba305cff304090216042892c8c0314ac67593df04f64142047c08f0bff405c2fac0c701ae00922f8c471294908ee229851909a50216042823b085e10b4504442f8b26242a042c23b085e164c042858f0b0e23dc98d88fa810b45c42e187510b06110421f88e90b1e161c41a88f711f622b404288e103ee51522dfc697121d10be11d91d313a2083c1ed81670b861d442c18441087e16fc0fb85cd081610bc4278179105251ac0f545bf841e0ef4236922312a111b62c389ec812b145c04a42c5a3c603445fe815705890d8e233807e810b1764295815f02e216f491c8085004a11b41b145bd8bb214ac0fc8fcf079a1702008c101002116e6068930087a715141e94357a12e141c3ac804d1f5e01fc2cc845308d5094e2cc90be847716e4496823b04a60d5c50445b9847627b2129c25313d90ece20382a284a715bc1d989510bb216e412989d08b7316e48b889aa8b73170c1c380808b6b110421f81f70b9a214a299c0df19d5057629981a502ba4452280d097051607fc0fe8d3101ee14022bcc0fd05150ece2e685b4847708ec496419d8326067412242c584220ef407a8221032e0b140ec40f581ea03c4012423b847615e42b785cb076628242dac1f7087e11042e1875110a50ece1d989490357083c5fe83bd03550ece8e9856f0b961d442e185b512760f8c1d945b583f2083c5fe91f3077a0f1406381d90f1e08842dc85b48767170c3a88441087e214c1d98e728b77105c0d544ff888210f427f4105883a04141104579885a08ee11d890a8ae70b5c20d822103460914162855085af03d4910423b85ae05fc11d89110306246c20d92c48757110421f85e50af221ac1d683ab109d08ee16b818302fe15bc2e5823b0b7616f44a8818302f228244de8573222d16f621d8441087e1d442e183e310a615e46978d43037a150c67945bb82f224ec4d8841b228916d6220843d087e214c2728d368ae7100c8f38573025115ee2e188db1069113e22785c08af3110421f82a307660ed4429423b87ea10ac0bf895102f2446411d857380de10ec21e8f030a863c521e9c5471e0d0b5e2b7892d05ae10f422085cb0abe216c43785e50b860f4c2b98949077627322b9c43d0882172c2af885b10de17a42b989d106df100c1b74573927647149d888c309f6251a227c52f02590f4e2b785cb087a11042af84b910bd0b5e21e84410b96157c42d886f10be1f9c0fb821b076a113c2e1892d07a628248e293b111ae0b5c501456f80c227e22a8c06d041912ce3c180b4888b100c212c41b0005105607a84b287770fd41b7c4170005094e1fa841704a5018603089d106de24b421d841520ae169448583bb14121de4a6c88670a8a15044d5814d1d3d0eee20a90570b4a242c3b289e30ada27b421d87510b8e0eec4a881fb0baa4a7c501804d2536235c27c85c10a6a3c1220ac4150f9e242a20ac4150eca144c4f1842511ad10562f98cb686df1544100876523a645c42b78779082a2824222890b13c626ac2c583890cea1c3c2e7836f10ba1d322b7d197198642dc88d85430a8a45c40fc843b0bda26ac504870f1b66439a2a8c56d13d9138e0a1899089c31de4a0644bb8d5a4a52257c40d02fa039c2714425887610f40dc859509c110563bd8a02853f1de42fc40618ada129c36789ed00c217544a88425095d) (ReplayFast.packedGroup 6 0x1bf47e18b450952310a381c3ff27551bf611c80110bb63f7c7eb8b45073e091ca5b896e8adf0f8c02b84290d1a2d1441587d3265900862b78c1900422e4a2b7c7fb0ade2d6a36ac8630da742ac445466d87424d2a11cc23905ce31d22aec4f9277108e611c830118e914861d48b36857f13dc90a423994ce31d415f82388207040c5a042bf882e0044533877d23a235bc15f8b4505e62f9495f93230e1e30fa21ac5cd0f4630aa11cc55d1921040e5898cd915e9018602690768023325c56e8a67008e10d40308be5044e4f3c41587d325862d1400185d3008e299c008843500c22f9411393cf10563f2c4148fc503f2148464a93e70d8a037c11c868d0e0a32a40814239856207e42829295245e035c02686d309c9040e1588103021207e428290651fc61c2c5b7921104721b4c00284e48a43174c11393cf105e1eec21086cd0efe465c2d1804d0b8214d481780b10dea321a21fc521215910d616f80108857101c62c435382164a5a18dc7590635089e2058b9680c340a4008c047000610fc39e8c1b002201845f28b450512299c82288291012174c204851b044e1c0c35b82d101ce2e5a113c289208a20ac20483e3251a4b743468ad30d2616ac6658b6e8023102428d904500c220a441788090f760044582822720a248bc058868d0d29089e58282890baa07ec28d8a67009a2cdc494807d044e037c94b84eb06a606ba113c5d503f60b4408c86b701624a5c336902e8023146c21a813b10f600443739296827717540fd804d0daa04ec215820d0bea041c113443f808e000c39e936b0dfa16d421f8b448e7b000c282804708421cee3bf90b680c324f4822403780c200da015c06100551cde0308fec8c070184301473380c21e42003c061000d1cc603087968e4301843c446f180c221e216ac06105a91b961f180e722e916d6205840916c9011e56e86e518ea000c0238b450de2146c3bd82fb009a299c2e9919717ca4bcc346926320ee1342023cb450b6a011a389c6750e9516d664a8a67257e16d2023c003168a011c53383750f721bc45cb8c1b192a321c073870d80fa4df2023d05d0baa141436787130162314434684d1008e1c3485147138d9e17540fd902f20ee42d4026470da16a17540fd804d0b82113c29a80d9205d1bf628d85d503f61ab494684d1245e036422c804d089e24a40d792968deb01f49dd46f18a2a117a375cfb924e91b9663a80030db7446c0fc8765009a1b562e990e70d9d1b4e89b852f02d51a1e78885f31e0d12be03e84f9095d13fe1fd80a88007299c27f80030d0e1b4c99d84b28da71a1c56b800318de299c12b8c3d070a323c1f18c170812108c41587d30da62cfc2e391888da71a1c647800314ce305c27f84b30bb631bc1f18ad70812095c61e8385084620ac0fd936b17be0a2428386930d1a4a3491784d101ae013422c85c11252113c0d791368d273f2c3a887050d26419235ac3e30812108c415875129a61a5c14490030d2716cc3f7468795ba325c27f86870d260d6c99d8a6709ee13cc35a882b1f96170c38286bb8d1a48bc64346b5a08a306a349ca670d261a7627d8c948d270d6c34346898812306a1afc40d06bd1a1e0018c748cf3036c968466f90da21dca0294908cdb116c227465588120552325cb990019000e27f8003191e0eec56b8a67167e171c12b93f91879000e64b84ff14ce000c56e464989e6117a001c4170caa000c3258be5168a325427d94dd0c9221b43e98fcb24ea4e647ed8ccf0cb702c40a1870b0d1a535a32ac3bb168a164c32a85e909e613dc22f8c868cab21b43e992c305f62f92324cb4518863654324464b968a4afc64a46498bd216441b48c8680070fd4001463f8b8a2d0a27fcc91192e170c53394af172e13fc20583e3088e325464b8a67172e13fc2e1840b15a636c434684f71f5e321a27fc4ff18e918ce1f185b68c4f044c31845b79836332c63a44ff9922299c27f8b9705de16dc64b455d972e157464b44ff89fe299a30fd22f171113fe56e8b97192e306c27f8c2a8b6f173464a801d0b6b0b845f2456f8b9a336400e8baa8abb306c66c8c948aab164ca6d44ff9f8a13fa280c5c31b3a1fca27fc86b0fe50b0632380710ffd02a6108842b0086106c16080a9201d09ee8f3827b202d12b606281e2894f3ffc359904909ad11b6227827288831c6c1fe8899025a09ca0efc3f9048e0c4c473413d8baa105c1fb8779027a077c14f443f87161faa21ec38b0b7d10ee28d929e86b70e2c1ad442f87160a8a1e5c6ab0bb61d5c0fd8fff0a0e48621dcc05901d204c63e98130876b20a443588ad084e0eae3ee874328b50d4e83a94a10c81057e3598fff01b646ec2a384d6826301841f785c727320824099803122b904be0af93de810b17749a34061825e07ec0308757010a27b42ec903c810b0ee4030808506a627441f0856f0b8a07d4220843f0b0e52fc42983ab10ee0ed41c58381106604c448543b980c21d5c09781fb212e187a030c35300c21e04504812f03f610f41dc9097009a11946e5412f825e25421a9c353025e254495c89ed0c3e02142b785c503ea110421e843f077228249d88587297e129c429886b072e12b442b8d2b0e7615721dcc9ed0c3e02142b785c503ea110421f87510b0e214a1a9c56f010a0d4c50483b90b06242c2c4859113da278c29593d71956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc0e941378eae48d409b91e690430b9c58d47b585aa1ed240fc47316f9206e3958017189d20663928b7c902f303c5c387fd8822331a3fcc4f50bd11af62e194d2837f0f842e285cd081606fc2f282a30d7a51923f8cfcb0ff51fae3f9901f0ff51f9e44985e8850b098414247e58832420a0e5c42f16bd07161ef8bee837f0f840e581bf24861f440e28a0483973ed41f081bf0396490a3e4cdd316011f1e1ef8aea8f8b4a6c50c47bf82f241ea3dbc4fb1b321fea3d5cc8d0b222ba23d4c50f26d11e9e2c98a928f4b164460a47598b1e164c54547498b26163c55346078c0e444a36fc3891b0d1af60de88ce8ad71af436f41e382c6078a0dfc5c5037d096e2b5825a808f1d74023436188260d823a1c75912511bf61ee87428993102c37e40118eba00421a0c237068112ae25584c88d57106448f4665881632ea32ec3830e91100620086ab0ee50d9e9a1865d0cca0d9a25cc5e5097221da3d1c40908162db23ccc40908162da23cbc40718c510be2e1842e8f27164c1c5840b0f23170c1f182a2885f0f8c2c9842e8dbf1b0436f47898e62211a36fc0550dbe248a003c7c5000d187e03e861e87930b2c76f42518b260e2ca6541a988124f3a0d2c3df115d02be94e8cc5079206940d48245015e1542022c25100920114683425b8c0e096a3b5c59114c915de33185768d97104c6c6464589ea191232ec465226a11942eb934320a61b2a129c52b04a5156e06a855a88c71974231431b88260c6a11bc2f3046d019e295925300ce02823b4d4db1805019e0338069234114ee2eb853a836b06d46fe8e0d039638523adc1fd20651b2e91d86ca8e8b4e24026455b8b42156a3a1c3e907ce2cca3a0c49f092638ba39fc593159d0a461488f448e7b05b498d47198b1e2992380c5dd0f0e504a37ec40716f91bd6415869a8de3101c0aa46bb8a82135a26cc5c30b8a2cca148c47d1e41036622d80d909b108de14882370a1a18062cc852b0c02156a358c7811ad513a628384e8846f1ac414886ab08021dcc38c87151a361bdc11b846f035e4e1a358c5dd009a1e04a0846a383f6425a148d13d2825092e0fe824a81930a4406480248d130e0416e46458b9a4a3a192c645064a1a2234ec5a10cfe027ca0f468987160e1c5594645864a2af41c48c288c671ac4351803285230a44012461f8f7e17a22dbd203112a36ac7bf45818ade2b0c1bc8aba8adf0dfc1c28c2c89e3425c968804c85230a4405744b389ca16021b2c8b9106622a20cac3dd284503560cf8194818b031406a422b863208aa0cac19500490d4e0ca815703d50c3603581030ef232441a0810300d606345338777168a0c3464a9029295e13ec90a8be4861b17145f292090fa20c345cb8417192a13ec44f92cd24290d06179806a861b3f146158c1a831b01ac8e9810300d64ec40818a67031a0c3405a91e5198617f2186c18d020648048f38a670a8a3cec1868ad8831b01ac173806b02061de480e80b1031a299c6488b971836325427d859e857b0444749418d82060dbc03541378bb604dc0c6406b82060d948dc806a85730e140a6935280d73254533836518ea01ac1a98103096613c411385d3168a2e5c5f283e11f7e370430f85ab105220ac4178fc91f8a1f4c3dd80df0436080c15e92970286199c363805505722b742d2834085731bd485a82b889e32d1405d8be48967089c28285d30eae3ffc359929509a202c406c80c90c8a1c54824871b03fa15bc214882b0fa612cc8e784b5006512ce5cb85b7168a16aca42435398ea299c081836500d612cc0fd85050ba61d5c5a28be51252187c1a984f103921abc917461f81760f840fa868918363efc9e786950b6220ac34687d32682080c1918c428967174c3ab81fb0a0a12ca035c36502061d5c03544b39ffe1acc90c442b8de222021b2c365192106ce38081b286cb10ac63a863306ca040c35484b325190d96319861f18ea10ac533933b18362d141b28be48c6710ac08186a90a0e1344081842b0d52248c318c54723cd187e215810318ea299c7e18b450c4e0f2c5cb44b381622d143188b968857299c2158cfe8647200c1ee840905120c8c15540d581aa0092215cc950d3a12cc0818a6718ea23645f284fb168a1714313889f1f7e2e5c06f9225085515be1f083dd16390c3627d830c895b479c0b184ad202d12ce2598a670ade187c34e8c9509f618cc5f290290d124f3c41587d3243a2d1234eca670d3a040c353c785061918ce1ad8a7d1b722a32097c52f025d11b620181f90eae11b230fc56f14ce040c5638bcd18e213ec9139215165e479c3c285931b42480209fc13f274916d6466921c8adf236408144b399fe299a11cd0af1d39044e1f382088207004464b40218d1a135a00fc381115d004600f80110b4a1b3c00fc01f084208e200fcc9104720f8c53385c3003e52bc1138eaf00ae13cc27b86ba803f40a453382390042305c0818b9104ae30f420483e3199616ac00f4103804208e40088a670966305c2048a6704ae30f42ed8fd718ae0de40d58b3f0b8e1e2c35390f8804308e41f1801114ce170c01081030b6a015c34694af1d5e18cc27984f70c3d040e34481ab0add008611c8a6707c61bf42da842910563f2c01083e30b6a10a4418882710561f4c02b868d1f86040c93a80b102262e4c47292cf0b1e2e2237ec3070472) (ReplayFast.packedGroup 6 0x294222ac5cb0ea50ffe351876d0682233c1ff820f08aa21dc4199045074a0e2c55c48cf8b9610242c3854f11d62c8a3b6c8cf03561a8c3b644558b96161c8c587dd09e6115455c476d884230cc55d876d0b8631223b6c69b1062209c66088291012102421094bf00d62f0461d8ceb0eda184a467c6a3164a17147e08bc0919b53242a78e7307be286a465c58700d523161fe948b25dd1a8e351842111871774458c3fd0e364fd443346a3a2e21a8a44cc78126e91a8e3518a7129921774210936107c610240fd84291062209ca5f8753a12e01aa351c6a31fbe22641a088b10812170c2e583e30ea522c62e584090b0e153c5a84899881251a42148831104e1a8c44c85c3116252fc08148b1881222643a7870b02da507244cc40928d210a441587478fa61a4a351d1710d450576908815d025a33ac02683488d4710243a385dd0d46000c2e5887396a210bc54147978bba2b442d48f3a8d47177421093610d451d1e3a383410b960f842e284090ea7161c739474787c217142ee840908523f0441588310fa6209ca42874700062a6c9554747816207ec27846c38b8a0f847e0869b177a20ac3e9861529091ad62e283e1088d1a4e5a88bef243a29c20e2c3e3038918ce27b8b3c8c3746ec1348fe48a9f17144604455998232c461c8b2325a248bc33c80b10d1a1a545df42a38b96101c1f185c306fe0a8a12ec25d02b6033202fc05f060a0cc43be93b480bf017c63c43b9a8821d0c319432788164114414882b1f8a08741dc821a80bf017c622432188160b162e394d280bf0cc402f8c9c85431a34a20405f86060c8402f80d305c6115202fc3210606017c174838505420b145558adf0a9e2a72150c2a1175a4d9458342a185420e14193854f88124114a16882a864f1d1c3a942a197ce307434981a880bf0c8418186b500a20e944158fcb0fa620a4150805f160e333c30d927485431d441ee8be7168e07d42e38ccf1fb649d49cc942705420c9c56f881d0a9e1e5a35ac051074a0cc434988990d6a24d458a469390563f2c3e988290ea20f745f38c1d168e102414481f51fb621cc9cc432186060bd4174832111621b0c34948b181a207e45ae91fb153a13c430e8bde8d874c24965469387ba4c24214882b17ce307414481270d1a1a4a190c3dd261210a441593710d8650145838b1506422d1a361d3090d860cc445846c3874a20ac7e588030fa60f745f38c1d168e0a2436182a89177333c93a868d265522c69658898915307ec28f80fb0bb61d0c90586e1035e116622c84d08e8322a4246c48d0e822182246c48d0932126c71948ab9c8251b42438e36915352d471f489997d22f3c2548b0686631ccc19847b5801205da076c05b0f6a03b243dc30b1111209633184ec8e67034c359943e83cf209439940998132079a0adc31902b645323f7c5d704960332198c30306611db635b887a86630bfc1988c788acb1144685429d880e0f7c211829d10550cc65f583310aca1fbc3b681b90eae107620e8579027d0a760fa829c8edb1fbc2b2833123d24d64210876d0ede0a4e07d85db0a120a4a3b6c76d10561f4c5a588990162115607d850908a92266101814d188911562ed943f052713bc12d84ea834f1c6c9eb40f981f24a9c2ed82290a1213bc0d381a309d6033483a933909a611541494893883603ec2ed82210a1213bc0d381a309d6033412d943e8fdf50ec2b2429d829a0c2c14e456585d20cc43ab94390a124f3c4148fc50aca50e45ce92a319211dbe1fe891485534fbc30d82a88e27162c389413f8bb604fa198c331173a1d1c57194450c971cac3258c5e8edb1c449e74747a8862b8a09fc1fb01f6088428485c1027e414a198c2e906610db6125836c86630cc4334c7570a1215962eb824b06da11c607980f7004a03341d3436d8bae14241b684eb04b611c44494331881632443a38c5f0aca2b8c8ff833086671f4ca5882030b620c8a198cc910816173c9e788291f8a086c0c3805902f23114210878501be2b8c1c38c2101d2142419889f5021e02641cc83711c5609ac0b4823f1eb50cc661084210f0a226c276866921c61dbc3b6868d0d2a02c4968839929bd0a7640987d3040e080c19883330b620a9c14e87ee901f203c8544893819a135215ac38b056911462eb80d103f21424228488b851206a465393ee91130e147fa88c6808b100c8e380448f53020c0f440f181e202640ac81e685ab022c01241a5902606920b4c2d524b505660ac816900490e36287838c8b4316843d44747a82a374a2acc74d0ab21d1a443c00702a508ce1188233103915962e7930b1ba50a7e2e887570aca0a7a442c24f004921f68c288b490f7037c85441a59056069243cc3ef13a521d6a1d8a9290e70c9c40e486988120de41858921034921867c48fa7092a3902115c28f083208aa42fc4c50cc612fa42ec1330e6d032e1bd80cb23111c1609485ad29b515ce39289268973170c38242458b2612e2094c40f0e4a1e32065c14d275901b616b857301e204a42a8806d077e032c12281f1229921662e58cb88397172c0e5484d8626213242ac409118d0d7e0c1872506bd213e1898391279921367e587d325e10a5614a87e490970e1429248478f46231a151c589054521161ef83dd17810f3e5b081a916d90f062e5858909710d1e1e783c1068d20fe3ce9316906b)) (q (ReplayFast.packedGroup 6 0x311c55d8bc1164a079e27d85b48297052c1b780d9060d052e06c8033029629446238bc118924afc592414b8066036407681e702962aea0f3c3bb1491052e0198c47178231240a2c5930f6d036601980ed028a03649d88c3481b3294455d81fb0bba2f046248b250b264bcc90b868d0b92172c06c8002828b03b401983bb186903962e5804d18761b042c285e910da1f4c62389a718922c943a885c327320cf43478abb03ea1b042f48a5110e21eec2e085290c3e1be40a58145016603940f388528df31b044a5461f8b221b0430f8a508d8313d427b8a4c8d7f13ec44f469d8fa63f2c45d444f83f6113a230c5c309f60cf42f3868d10da118426b453f8a7e1702169c1830e4a158211ac5031de5008693a8ccf01620082053c4f529d500ce0198191014d08be2c39152814f00cc07685dd014e105c11791d082bb1c9452a40a7814e0c1c11b83f90682206c1899225072608d48db40a794ba0bdc0538bd5243a1f4c43687d70f7602ec2e294bf00d6066c0ae811f0bd201dc2c1923e82bb13cc27b869d18d9029e0ae80a6845f0c04117877c82bb0574117c5bb0e362b820aec41723a21774a45877c814f3f7c59a403381da029c019929b1a2e2cd2019c0a701da05741698417006604dc541403385a605741fe875703f64ec41b78a23169e164c27d94dd10e21e7c2ed871b2682530c3a1868d0d4200cc6e886dd0d6e19d41cd822f16790b4e461815d85a62b3c1698b350bba1e0439f815d18fe1afc63e85c3020621644368fcb0b8607ec2ed936b0a0e2f541f687630d1a116437c8faf276e0b6c27446bf94ba1edc9638bd4898f141c22c84e885a70b4c26385dd22e21afc51144c785a6131c27981fb22e2288c27b869f8bb61d0c22c8b3d06c713a41b1922e898f141c79742d38bba1df420b91c8814f029c169929b11850b4e07680a7115207ec2ee877d25361cfc63e80fb0bb6142414984eb245e13441e082d318da16a433a8fac888310349c540d98a0e425c22c928d09a24f0ca5340a781da03642ec84410bb6171405387570e36219c18692ab10da21c43e9879f098e0fac90e820714ba050c20b89910e4d131e2ed81fb0e860ff4a6193410d4200cc346871b1ffe1d5c5f68a3917aa13ec6e886dd0d6e19d45ee839b045f05d4281844f272d029e2ec84410b8a040c955886d0fa63f2c11780a715d21a7c55040a78b8a17642208103255621b43e98fcb045e1b0443887bb0b96176c0fa81fb0ea61d441f7927527321d843b180b10062050c0a2870b0d1a1a3c968804d0b8214a442980a71046131c3d780bf29ae25c45ee873101ca1c323a9d2ab10da1f4c7e5822f17de0bcc63f46c197da327c34fc3ef0cb749d49cc87610cb61d8a117c22f243a1fec53744418d3e1c6c4338fff061a2a6c2e584408d3f040c2c4858515d22b5428182ce8883176c0fd87570b8214bc2c1844109e6140c90a869e8bb307ec1e043ff89f623fc90e43c1a12e0ee602681ad8a06180206cc8c50b8a03b409f83b9020606b41f780d9255621b43e98fcb077b2b2493a41ad97de0bec63f40d98a0e16242c283ff0d5a141c2ed81fb08b2117c06c81ad24150ee64628103045e0fac28385c5059e4aac43687d31f962b24a5842cf8b12161422f8ad4845f172c5388ae90b12485a0d6c04d089d04fe2ed81fb026b141c84b84590e8903b6076813517ed03b60d68191026a06b40768051164903b60d6822f01da06b407d85090bb613bc3ab81fb08b209cc44983bd027d03b62ed80fb0a1213ac277866707c207ec1dc80ec845f0b3c0d64135835a04d40c8822e875b1cac0068c030e4a306a117cd17045e2c6a1c6c5930b0e2aa2117c22f0b8a2ac41e08c1a845f10842ee822f0f0a07ec1d683fd07190eb61d68c26845f07ec1d6822f184d11663608743035e01fc22c4135826a06b217ec5930b0e29f216bc58715a2117c56d40f1a44a0e4c0cc82d701e104d60c884210bba04d417e9346871b0a4c3b842fd826a08be1fe838c826b08bc09a8293288104d668b946901da04d4585422f85fa345ca3482cf045e10242148831104e2d445418b450b862162167c5d903f603ec675804d207908be204810f03f603ec11782ce8d8716443fc46a38a32117a2b4c6b30edd11561ef93ca871b3f740fd80fb0bb606ca0cbc1b31fb90646a2280fb0bb633140c881970a1213ac06684ef071a41d209ac40916a21af45a740ed8bb603ec204810f042a07ec28484ef0d6e0b3c2e28409051206a439a88291056202409a87d321525214051803101d90ffe22f8a9885a3013414542cf8b8a10a441588310fa6209ca4280b1154232c42788be4845f17142048215051206a439a8829105620243e99485006202dc09a80ed0d6e4eda076c2cf05a208bc076413583ea04d40a2881d0ea22ba20d6c3ff17ee06b41ff8a46835b06b422a84210bba1acc1e5876e88ab10844628306835b0ffc0d6834108aa4b1c58d44558b0e0fe4955886d10ee20cc2b48c271806091c42641ad835a2c6c7ef81ad163605746138ab10206170c1e041ad8b8a11545d98c271f7e4c8c20294b70e16066457081ac88ab17145d9893f07162ac21ffc3ff0d4629421ffc6a307fe11540af86a307fe108422a820b060d115620484550682172c2c3854f164911560fd8b250eae102421086c308aa1ad21ffc6a307fe) (ReplayFast.packedGroup 6 0x187c8b881e715ea2e4c5bf85c507c21024214882b0fa65214058824f172a534c02b82a116b5093e12785930b1e1c6c5468fb11711093e20484291062209c2f484f525a22e220f3c8c30e0105862eb850923b904fe1e0806a81cb005c5fb40d999b6026c0a187bf03dd03260a184f0803313ec09f401780320bfc00c82f300320c0400180170aca00645b685cd073a0fc42e181b923a603245d78aff12aa28c41f784fb0bce21ac4368fc50fa6467c1898ba5081e17bc045821c81931d7406480d90b1e0394076c58702050396072873d1825039600e94eb01da28fa06cc5c30bca485c43687f11485032658b801d14390066001856516da00640648583002e17341f1840b076a3f147d9816d02f20e7c0f540c98aca0f8c2e6840b076a3f147d9821d0b8607dc3a880170372179443687d319c6022c7ef8b1a8033005c00c858f01c9006600180170aca00645b685cd0b86179443687d31f963f7c58883ef0779006600180170aca2db42e685c303723f7c00c898718162c5c20583e3076a3f147d9821d01161f4c3ed882b10da22e41d583d48117016442e82068033000c00b85651fbe03645b685cd0b8600642c185870b1e079c1fc836f0816227410d821d02f2037c0b681610a9a0e4c89d81ed049e022c064454d8a9a2c4c3518c108a9b14ac0b6873d0a9a2fec385868886df2c441b48c0483cf170c072840b29a62eac39e8ba881cb0dbc39e8c048033043c17a85cd0b8617944368fcb0ff61f4c3ae80e515fe25541f1920f0032082402c80a3026103665b680d90cda19740f3466d98162c5c3138a4283cf17342e185e510d63f14436875d03ce0fe41a0866d0726466c97e870b11be2c42336c3410afa08dc5878a3b0c4e2fe20f3c5cd03ce039206ccb6d01b219762c3861f86820c1a06cc5c301b236b460540d98b9a170c2f2886d1f9605941fd875d01b20e4c8da870b28b63f0c07240d98b9a170c2f2886d1f961fec3ae8fc30b9a039406c8a308acb005c2b28c268c030c3443345658c4a47fc1d644f1873a086c0bc8098871b00c4443436f8b0e301a06cc52511ca0e0443b883301b1079e20585cd0a9e233445381e6834f062c09441458eae100c2b24017802e2fda076c4f30c01039660685c30f36302c3fd8ba681b303b45fc40178006005c07280d9156104fe0c585ee81b3164c9d880d9238a0fc458d85c516da1734a6d85e510da0dbc60140e58006005c55880d9238a2db409f82f901ca309a09fc7330b9a164c8e2871b027e26440a18b1b0b8a179443687d3293a2eca09fc593163617143b440e58fe621b42c985c329b60fc41c68313071e467c58b87eb15fd036655880e516da04fc17d859301b104fe0728b6d26d604fc3f9886d1f960514189838f0b862ecc98694b2828b04fc2c985c30ed104fe9d88c2681cb069c30f82f307e205142e684f10b2603942e187f329b621b41c68313071e467c09f8a1c81cb0394522461f834e4b1c0a285cd148e2ecc612801d184d13c65068aad152a007455744ed82fe164c382443d83f20f021c6cc01174a1fac5ff414596d62a1c5128b69028a2d4a0d3cb6d22e24cbc06c8749034e0e3206cc5cd01b1005e001801709da10f45588d170c3e2db221ed1cd087913b621e8b63154a147c8e68c0d0fe621b468b869d162110f62ee88c30f0e10f406984ed258e2ac4278861f8b9a102c0df842f163113c66b58b6b0b6a172c2788b648b6b170c12244ed887a0fe44618b63154a30342c985c30fe6536c4368bf906264b1c5888391233d10f64618d170b6a10f420584ed037e2bfc58b87eb163116d65b18aa518162e9c3f58c0c89db2ab455786bd152910f65b58a8716d22d4c2e1843c83cf374c57f40ed9ba62e9200bc00301da005c356823703ce3ebc3cb41e78bba000c07687812912005e2ee88c3002e45c40f384f30f023cec6b583c10b5219fc9688453245e3d1484c8f110dc213b47478839096238820f3c5e910da21dc3e9883303ce51a4214840b06b62a1a00bc5830e92005c28b806b08d7114c9eb846b0e2e01fc26841e7947a2e9c60692c3162103b618382370bba091c07687870f2e3b5c23b802908a63c42076d32f060d005e2a9838c8007005c0768003181e4ae4019d3af0759000e076801700064a6c6074003802e2fdc0198003002e079a09fc13f1631079e55885d9071a0bcc0f3436f86260e3c8cf8c2683cf291c2ec917103ce21b43e98b1b243a2eca0f3c5e909f62c5c6588c18827f2c5c3db8afe81cb308c5d881e71631000e001929b0065000e00b803300062a8c9d88bf50b860eec586813f17e214a442c4003956217749d885d9000645c417d85890b96036658d8a47242e2eca019c01701da303a00bc0172536039200bc36f046e03640198341275e1cac00b8c2c86df0dbc0198a508743171435f436f81b200cc07292b90b6a0dbc32e83f707424e7418685cb0cda00cc30f466d89f62ef430c8b208c3f187c592465d82062c9430f84fb188d0dbe06c85dd0cda0dbc3be461f8b9648545e045b58602039601980ed1869036601980ed01b229447e183410b6a311c55d84fb29ba21bc3ce80e51ffe1c2c32e81d71859039655d94dd10da1f4c59281fb189249d405892d10bb603922dacfc306822aec61a8b25276232c4624852990da052e283869c81b300cc06c814b14a2))) (q (q (ReplayFast.packedGroup 6 0xa60148279863e0ba403840298706219c6b580290b0e021e1e0810280530e0c4339171059a0c7c03882c728261e5c23b84531e22153413080291dda3b5c13b8279010d153608185210bde0ffa290c1b11b7610721c1c31f00e21774173838289db4ff443644e3890a3e7a20ec5530e56425400643bd9d56071c710438391621e02043cf451c42021c3fa913e86870fac2e2820685ab03e420e42cd863e40a403841738c5a1a0c4478698810b0b3c541407180e2021402b80e500060e0c1668305059a154c16a8a93077a21ac0b98345297d0b561c78413277d0b361c7841307e217749bd82d50aa60be416642d595260ef443583431506213c16a43bd9f8a4c9450c43458b86171454042d58b96154c1a282d523150d162f285e90b860d121c1c07100ae0394001917115262a0c2e28587082251941b0c18b15850d1657284fb142d0d0e2e585530b8a4aac2f382d595b213ec89441298afa062c7e2886b231652fc2d685df025109ae1f886ca80e3015c04280e5000601c2069cb790ff62d5a038c58907e2034c208817f0ffa16b43c6871f05aa104c189838f00e209ac3ff4173a58e05ca135c26b06850b5606991710ffa17142768b2c8533318427d8a5281a70a6417d80d3071e0c4c14c93b107e2154c0b9846b10b22e8c436919f15f90a661f885dd01a6104c1c78299265e4dea14cc0d3071e104c1f885530bba0b349bd4173871e0c4c1f881f925ba05cc84d80c72276001413583610ffe0a6430790e2859b0e3c189841307e21d5c9a0871b0d4226441a282c1113609ac4b48f6d0026517c14c883d06c1034e2a981b116fa060c1c180c99d7610dc756408580ae021406480031526034c4618ae881a7161c6d740c9959e0216042805701ca000c8e680c90812034c3fe92a30b863f1441481a922e20bdc29041cb8cb20b32069d1cd22e211ac42c887710660bdc8e680c9035210240e540c981921ff48b884d881932e142e1885910da45c40a58af2810b015c07280030192021406982d522e20ef420485cb0b0e36bc2a78a80877b10242e58a910b0e23aa16aca89159623c45668cd9142245c453c81310b0a1a8c56240d38b120b547e183bd0ffa06fca5585c31f8a2d3443592a111ca13cc27a8a211676034c82843bd8b12172c235885910ee20cc20490450a9e2bea16acfc309b21ff442c8b8515e621b41f787d31f96196a0f3c70b29ad032602b85cb01ca000c042917101920b542049469085220a44158fc50fa63f2c0f381f725a6086c0758187077a240453f873715c90ef62049469085220ac3e983bd0ea2170ca698ce3011629d21dec40928d210a4418882715020ede2e294be83cf079c54742d58b9629e45658a97159a029ca758649158903268b880c90b86171423584d91612104406cd479295503263fe885910da21dc7e5883328922e0c5ac87fb170901c60a184110b96154c3fe817f0b5a27743c683770e3e4594038904680af032416a805727620c1408140c980ae032417c83408193000c072805705aa2e5c271839d0822173428f855502060ef41db8be11682324c06485e50b0603642c78c82876f1554081810f0a3e0e7420885cd076e258c5828be30262160c06c858f17ad0ede2aa81030a3e0ef41ce84110b9a0fc42a680c9076e17942c18c8501363f622a6c5cd0a9915565f2851f082217342aa8b410b8a180406485e50b1e4cc46414555882217342aa85c51232299c06485e709ea4cc464345558a3e2d12271c00301ca015c16a84e3172d147e8e2818c876f0fac144841103ee1d4443188ad116a22dc40e88051f7a0c241db9383040d138e5f2851f0b8a138c1c78add0aaa3162271c3eb082217142e68add0b261794a3294db10da05e462c87d308260c4c1b58647040e19ac87184e28a3f173428f8103238a2d04582854d96860eac05380b125a22cda28fc601238a2d12278cb511616029c59e40c990da1f4c4358fc507d6032410342d585aa159428f42d580ae153416a43d180fe4a3216ac5dd09e20fc4433871b18ba0f446ae84371a520d1413c93f28123024416a45ef97422bf451792bf16c10dbe1b78af887ff2e7c5168b5f07fe2bea2b2d48b282515362eb82370a0e338409a451f8cd21774278c77d28250eae14486d30ff50cee1f785cd249251942f290210115015e278833b00ae03942a6806b0a3e230c68b8c9707562d1422f858f190d0eae20883aa8ab702c4968454d89e231d2290ca9f037e2c22287c5d7026a0f5c29d44f189e2015a19dc05701ca000c278806b16fe10242ee8d1715ea17141f0842910561f4c7e59485016222c45ca833b0ec513c68e685dd0bae1ac409a446b8b86171457d44578a2e11aa1eace730a9e1f1a1dec5c30c7d0ed61ef8b0a86df2bac3fd8afa83cf29cc54288631521015e0f38c9501ca187c8b8805703ce0dbc20885cd021e02141d5946f085220a44158fc50fa6200c7e5821d1f6603a407583b50b8a06fc39a9485026600c40a987c10f861c843d8822d13d20edc05f43b59686163c2e185090a410eae2e6854f1b5e2d0a1b7c10f18e22704597808518e61424098845f045d04c62e284110b9a519492485e500b203a44368fcb02610c9e190832686db14ac2eb84650a1e026c25f84570ab603cc275413190c604c2150c5d70eae0db2127c67509ea1b7202bc00301ca) (ReplayFast.packedGroup 6 0xc7c0028003011600a48ff80570aa6207a045c31f000a015c2c3808a81333f7c014408b80523f7c04585c50b8607245a8408b80523f7c18f800500ae172c2f28877106621b43e98017082251940c3886b249203ac0748099039200a40dc818b03522cd49ee808b293a52c44e4838c8317104418f802903722c2c9ee808b040e08244b6838c81330c7c00280570b0e0c7c01491d30392001402b801701320bfc2e194c9264a1d1c3ef4099863e00a41ce8005002e10440b6946502f2026418f800500ae005c208946502f200a41f891d30392154c0dc818b2336191c899896883171044a32818b289e294c10988c90675072618f800500ae086c2c381c884370c7c0148fdf051e4d0434691ff0e360ff40028017082207dc0b680570aa616c42e2823304360a240d483df111620a440e823d26e5086e0948b0283930c7c0148fdf051e47fc00280170822015c2e58553037249242f2946501d221ac436887703163f143e98833039206a45938343296202f410d41c980523f7c8ff81c916050a3e17f831f00524e6c8e991ff000a005c02b8587051e1714a6493251f8a21ac2f484fb169d0a3e20885cb28ca062c13cc5a1179109860d48ca708a9084e2089465289e062c50f41c9863e001402b801708221714a32818b179105be2c38344800b0ba400241658e160b5c5d1400582de00a40b6902904c205940028afc82cb09e4109842102ca01ac2e58261039200a40b790290b0e0a3c14c83150b8628b45bd809507022e3427b94c4862b161c2e5842f0bc90a66578846b080e0f52147c4470fba28b44728b9e84f3084c210816500d6172c13081c902de00a40b6902916be2bac2e183e3000a161ca2683b316ad059617582130392098421085dd0f0e00a41b0859b073e05bc8148165260a2bc2130c2eb0426108413c806b205207240b7826116c109e6014821308420a3a109c16f2052084c1768b86842705bc814821304f245c45794279805205bc81491d315f909862e585c50402161ca5f83ff242e21b480a8a2a8427084c0e481030b8a08040b79029049b09e4a5f42138aca00a4312816f20520b9c1094233964e04a4597421b843a086c02c813302a61f0439089ad03162702045cfc50ea207dc10e8233011505be174816e846f102ca66887682df0bac0e485cd005205b41308005049a08dc18a83df02de0634a5f85c30532062c1c0866485330a648c5431583920984014816d000a09340b7818d297e170c0948bc6846f00a48e9816f031a52fc2c385c3046e3132126c86b10ee20cc1268dd310d60934014826123a607242b4416f82de00a2126cfc5005205b4130800503921734126840b02de06342be8c63178e28cc2e1860082df0e7c2cd8164800b0fec1cf816f000a44ea130c029073e07242e685dd062a0c5c21093610a76040c1a3831308320984355836b0e3e05e47d987e10b0e52fc42d93e4862f0c540e485cd062d0d1ea5f85c30b8a04a459543178052177417384d926c217ac2f2853b045d0c560e4887710660c54205946908510c564368fcb039209341738520849b0b9c5ea41c98e3600a40b6839f02ea4acc9838347078e0c5c18a824d039116866318a55054a2cb20e4c1c902d64d72217c877106610ba223c86d10ee3f2c41993cf080e034c5bd421396b22e145148b83240e00720b7c39f07f60c4c9a481850f2a05bc01241ed838a28e42238bec82cb29040b283fb2422084c06385f501aa07b22b4c86d1f9614820f6c08d03d9148663e87fb18fd147e18992b088cb288c5a285a1167903be31385c5081617349e78735105220ac7e287d31f660874a588059026602f405b815301de1ecc3e0436188320d8222bc5d709d61194636442f89924f3a1b0c26119d90d162e685e510da07dc3a883ef19c60cea16bcfdb29662baa166c09517190a5629d88ca84f309e4436428f8bba4d8429d42798fa6187a11bc40f0316069c2d6946482b30c4c3ca8159030b07fc14a402980520c7c03882e3063e01c401485dd030a0b849b08fe91ad60b943c2418580520d0420e813580520c7c03882e500520fe418f8071051e0b342ee81350efa0b840c28279068208dc9b085211ad61f920c2c5dd063e01c41668029026a1df417083f9051e09e41a085cb26c235ac3f28b8717461324217413585c215a2014c185026a00a42ee85b522e20d14568851705ae0bf21a2c1850b0600a422b8a5e830b183c2ee80290b6a04d40c2831f22e20d145748acf120e2a0c205833a830b183c2ee80290b6a04d418f863f0c5a2ba42e185df030a51941b0851e8c7f18fc2e18ae88c7f0e3c18983f10b9a17944368fcb15d22a84a59919f0e16426c541462d8bba16d4316843d068918b62ee85b5063e10f40c2c5cd0bca21b43e985df28ca492402c862d030a2ba44838737150518b64768ac1067629da307c135059a2a4a2dad3b1116104d62c981350b9a16d43c99171026a17343078029063e01c45ea8b35242e0bc452e45b5a2e216d409a840b037e173430785dd116221ca2dac5dd0c1e22c463f4135859a183c31680290c7e1d742ee87810b6a35ac2e48135295d18fe1668b868c5b183c16685dd11622e8a30fcafd145e48245b0460f80520c7c17780708c030f8c22345df881e2b0a2aac4fb09ea298a1a1cb2706862f0a2a6c41d15b90e0e1f58b492961)) (q (ReplayFast.packedGroup 6 0x3cc07b84710106114c2d3852f0a9503be28393c880632cd4007c031001e173400380df081608747e28829252100c60828b61020a00c40078005043628ba018c0070062173406f840b043a3f1441480fd01de028ea6080a281df102c0d494c101c903360c9815a8063003c003810516c203f42e281050f464f3c41587d3290a02c411d804d0a7600c2007c00701be001400785cd081608747e288291ba653045804007819a2f5408280cd02a6481c28380ef000e08dc90b921509ee115c4654237800e033452e423188be295a0a9c0cd17aa03bc066800702a6173452e9217054a485427b8c6b19d6232a0a9c0ef019a04140038b8314524afc1528b850b961d5c0a940ef966a033606680ef0c4e04140028b610437189c2e2893f070e2dd2077c0ef019a001c10d840b07c21714214882b0fa6052ca42861514e1086e07780cd000e28e42e28a6f1ba620ac6dc87d309ea5214103c55b14c903be0828007145d033658580ef001e17340668007000a0f7c66582070b862c9458d8b5106221aa40358faf0c660a62103c00f000e03342e683df199603bc2058e7316360c4446540ef9616003c06685dd000e374c418882726c203ba0a9c53b00d503be5a7829511c903360038a22818731fc636824d18e9028e0028bc080b3238c5ed40078606001a018d4af172e2db45c785850435001e0188059000e17740518783282631d404dcc7f0d46026a051c7570a76161c63a409b8b0a31b2018c0070062016463e85c50b9a17945ea88710f3e21b43e985c5296202c4968943f0d1a093c6364059800e2cd2018c105170e001e00380310b06161c64a836d0b0e0b4464a4031814600c400380ef02a6160c02c809b0a320d9c5f2409b97ba13d46dc40598b0616145ee809b08a6146425f92d108d2030c066852f00b1054e0038031014603bc2e28dd310561f4ca4280b11b7213d42799051026701342c3853b190d03be5858dd310563f2c3fd8587168a0a845a840a3800e028c2c38583192a163c1b68c8a81470b1c01880070372177405180ef02661e0ca09858717c904ce0dc82c701de171420580050eae15e42c38bb9070e163c87c855b17ad03be1f085c50816173408780ef1ba61cd4414882b02a205247e287d310063ecc10e9485005608c411682a8814700c400280a302662c044718b088267374c4158fcb0ff62d42051c757000e15e42c38b448063001c082803101462be43cc87350286161c5c9931b0b1e2e2a051c105000a028c2e2813302a6081c5a98b5f0812500a103c5c50f46534c5d1415396aa03944b08b72826704141508587172d028e0828aeb15da06a44158fcb06de1d5c2c3853b15e900c6003810500622be40998b9f0d4601345c58585014504ce3ab8587014714ec5c94031800e04142ee800f014600c4099850917461e0c22f9413171e16141134133820a1d5c2bc8587044d028e0828b6080630f842e293cf29a620ac3e9948501622e8c3ab853b295e3abc27984f520a2161c5c4400f820a2bf2003c207000e003c2e28b4e801f001c2e28b0b000e1714018840b279e08dc41485e91f8a13cc27a8fb302f2003a02cd3df08d2020a007c10f08ca2cf4007809b08a6169c9688b2d097e11a412e4031800a2c92003c5cd0bca21dc419886d0fa6102ca32920f0372374c1478059000a1f244ac8fb5290a00c409981530146001a103c2d709e6081c0828afd171e026c22985a70d46183442f84bf17461a842198055226e152216bc5e90392041400282d716a9081e082820709ea2e82103c105000a17a410385c503922bba103c5e910ee20cc43687d3020a0014284820715fa3ed4a4280b109a6429c764832907490b5e43b883303520ba4072428f87ba42c2103c00516e90416082819103f60f04081806b061a0fdc9b741058356081c082828f062e0cec27984f705ae0d1c9d8857b06850d1e1f3834706861aa47d78bdc868f117c5e5933b02961bd45d4434383f60c545ed433b862e1714147820706764ec41a183458b9617845f7434385ae081a19dc3170b8a172c2f3887710660a3c0028bc107ce081c5ea869b05d62eca18bcb0b051f081c14793b1020a172c0028619164a2d4406993af16590a3e1038105051e13dc27985cb0c3207ec34f43158bb61d0c22c836285af4cec001428f820a001414785cb242a0a66a678b34851f172c90a8b24820b064451c8191040e001408293b114a229c406993af14a90936294832c820b00140c882072992288c5288105046715ec538410594ba172c1198587297e295410d886d0332291c3e9815b020a52c422d80b1243d081e10391d303224e82103c2070b9606449d7827884671714a5f88771066065452e421b8812153a109d29b1669081e1a7855308e507261c394968317102458d40d38b0e034a0b2c58714cd03ae27d855681a70df42b94099945e0a9457e408b947224645f640058132062c18f8005000603ac045846b00ae005ca5f886d10ee3f2c41981a901a62e1457987fb02962e0a069c31f000a015c00180eb011611aca5f886d1f9600a40b680d302ca2642069c31f000a000c0458afd03920c140c583eb03ea0c7c014839d07e2001402b800301d6022c23594bf10da3f2c00b828917461d448cf844101a5072618f800500ae000c075808b08d609320c5c31f000a000c0458b6081d7) (q (ReplayFast.packedGroup 6 0x3bc0d9422f8b9613dc2c285e28457337c52a421f9d7a20a2061c7572602030c3f7418b830e000c0d488f50606062c4638831104e4a8427a829303db183459e41a98606061c00188f5169d064e3ab813482cb0c7c94d83030aa605840b24191837e2dd20c4c5890b96179443b8833108e205a0c3c161287610720b4c57b15d105962ee943b0f0a0e8c192909526e9058617a8006801f0f9c2e2800e82b7177446c415996ea05642e5805682b32e1c5d187a311d5054ea608fe123bd052e1c98158826b064416a41338a0e1162097c58d05a5026e2ed809a81ef176c22740f38b061232076c40b02b5030e07b8160817307f411540b381ca2fca04cc29b0131028e0dc813480e30c7c0384057863e015a00bc31f002d027e2eb84b2813748d4236408b8eae129a003c09b0116001c0818095877214ea045c0990eae14ec5f28007800e027c2e28099000a52fc43687d317822f742ad8112800f001c23b804d013214ec5f24007813e001c04c832d10da02e427a80990116027c2e280a28117027c196886d000e026405c800707ee4ec404f832d10e21e7c424886d0fa621ac7e285850b96026c2e291d3020a026400284f516c215f433a8a391782022c04a8279297a044c0a480cd02a202c405986dd0d1a135c3b991cf0892116c2a08055094212940b582670afe0af205ccbed2762052c5f740a3800a0d145e0409f8132001c8e98b0a8133026c04c809f07d6171405c8007000a028c9d88faf0d4a03b40a180c3011d03b62d392df27be14b438e40a38136026404f85c5017217340d692d1016252c43e9886d0bca059415294bf1929027e05c80ed0a2e03cc1f685c3075222dc413809f0eba52fc05140f381da001c8e993b116a1027e04f80ed800e474c04c809b01da02e200ec5cd003903b696880b114462d3c27d859f104102e604c85cd013603b405c8a650266485a05cc09901da026c00280b90b9a0afc2e28a510b1e1e6c7fe40b98132173407682bf013629c405c80990b9a03b415f80f30132026c07685cd057e29bc07680990b8a17342c785e510da1f4ca5888710f3e001400384f50cea02c41fb86dd0d1a0a9c26b87730d76429c76540f3813203b42e285cd013629b42aa85e710da1f4c00391d30d2503b60768301000d03b600391d3167a001c04d809923a62d3c8e9858f09ea17a44358fc5144630ac41040c38a1e03b204cc0070602026205cd3b1000d028e2878102813f0c140034099800e474c0828099013617bc5d14099820a2e8400387570136041404c853b295d02668e9809881370bfc003409581162eca047c5cd09da179202ccb25134e04c462340318c16508a007c5cb0b0e22f2003c00700b22f52003c007001e01640188a5d011e025405c8c6c811f041400780590062297404d920710d63f1499482eb181d00c602c800f000e07e40028031011e30c463d857b027d023e0828059240e00c4047801d18fd00c62ee8785011e016400780072382027c63e84fb0061027e02c8c7d011e026c0828059240e001c2ee878523821a340028045001e13ec438879f0dba19c44358fc52652303c33a8c6d013e028c627840f0afa0874299806a81470e64142409b820a01645c34031a31600c4035408f80b2003c52e40598186001c04d800f020a028c5b0808f025e025407980b900b104be20585cd17de170c0f6408f800e026c06180a3011e025405c8bdc81e7001405c8bb6811f1d740828007001e026c06180a316c2102c2e680050bba1e148e0803100d62114665842910523f147d9821d0afa05e404740a38136041443b883301462d82061c09b001e28e2051c40b0145026e04d840b001e001c06185c31ba620c43a788270e1642eca5f806a8187026c007800703f2030c1e085cd0816374c4148fc5043a3ecc0bc8831104e0f7c665806b0afa023e2c380df0bba23942f484f309ee045407980950b4e04bc64f8785011e391a079cc8b182a323462a930127c603340a985f48187001c0fc83c10136102c007800501e620a406140f39f8a026c2e6840b043a037c007806b1f66061c0c481790afa0014079800702ce07dc0dc85dd14a229c44698a550186161c8c594bf0806341c066882b09e616c405880c70bea054c52380e90d2a0984191868d047e1dcc26881690a8202346ff4153a46a100c25a826501fa1e142b58fdd21c6401207ec40323821a8410f40f390ee20cc20580c3a982294204dc00f000e0414002809b03f2030c1e08a2f00d603cc27b82cd0af62dd2079d4cf16e9030e51783c1295e030c27d8ba081872e84a758ba28137003c0038105000a28bc04d84fb09ee2e8404a8b8e81372dd40fc8c5d299e01aa018c167241a133c683400fa3f6001e0798007001e00c404d80ef0a1e141c061845f18fd026e07980310b8a003c00380df01fa08bc2e6850f0326056c10e92490fbe026c0a58c7281e7003c63e81a90062003c00380df045e1734079823117a628d427d815284630e8452d94eb014e13cc11840f3845e001c00780310b8a037c07e80f302b61914636422f820a003c5c341a9806217140078007020a1d5c0d48bd11706173429d819318e2186452c41a9801e06a45ea421b8a1211c20d4c031000e037c1d085c5001e04145c38a5d03271d5c29d80df01fa03cc0ad822f2491056e2088c0e82a753ac5ea40f38a12) (ReplayFast.packedGroup 6 0x1a341278ad4806f0f040fe83d704360a2a010c021002e0c0c5a8816100e22c94541810f006e19a45a240378b260e2420885cd0ffa50dc0bf94330b5a1f847e2878d029e09a442d886b0e46074c2af92550bd1008600b8303002e47140fc816100e200840628037028e0f046214147802e03440fc88471062209c070c3c101c1038e068823a81c3325496886c3190d031663f8c5d18e900de068816115d22b743ab84511a0d00860688161004200dc55d8c4706ba13d49688c3a806f10440b0861d07ba2b9c21492d110622b5441385850ff1008606891c50b9a058463f8acf1a0e1ff4a1b817f0b12050c2d687e11f8a09a442d886b039e157c2f492d1090a31b200bc021002e2db2010c017006e0314038802115fa02165178a9316ea48dc3e9886d06d233045c74021806e005c0108a2f15fa2e8c04285c527622d847e08b86818b031400b800706821d7401085870af60bec0ac40c5800e02161a085cb006e005c0108afd174617149d88b870b0e1e8c460407b8f9a332201bc1f9002e099c0388b75006e2e8c2bd825c806f005c1338a9300e22dd44a6803700421b3420193b11fba2e1c3d3870b1f86479c80b87a3079e21141c2825116c2050c0588829105a22240d2833503aa158c451869510121e74187862f022a1d34854864f106e1a0c2154037945e005e00b8021006e01ec04280bf02060d041ab8507018a35ac4869262817f039458d88f51561021605f803700f6005c0428020818b0d5c2839337270e07fc037810c810b30ac7e2886b0fbe1f4c042834102061a4c29585c3289e029c2c18878810b30ac7e2886b199203142e1944f086a1ff42798084818b30ac3ef87d3018a1a4a05fc03700f6005ca64807114e228645118a5107d2053404783690ed501ee00b8007068201ec05f80070682005c0108c2b1f8a21ac6648007120603163108c8c817f001c1a08017017e03942bd8a44817f00dc00b8411000e0d040dc8a7102de288a01bc01703f200dc12e807b81ca15ec613403783f209747e18007000a005c01b8c2b1f8a21ac003800500f62aec3f98c4880f730ac7e2886b19921f8442d87e3101a039c00384110b9a05a42c487fd02fe16b42e1855f17de04a414481ca806f005c1198156802f008400b80372762291c58d8627181d00de00b802100f600dc9d89231000e173452f80bf1856513c7e285c510d6029a05fc007299229741228a18806f008400b807b000a4ec401b407b802e00841a091d5291200de20885cd001e30ac7e2886b006e332c31383dd164900de1db8b34801f288c52e800f14a1005e010803704ce005c0fc8ab127623f0c607884526220d5c0c64057807605ca01bc037080600843548fdd23ce405c2a380b10b3e13cc2684037804207e4133807114324ec47e18a5d108a4c4404c402180422e8402b8341000e00dc0108b9716c210f427d8afd0b8a1f9c0d6875880af172c01b84fb0042015c5ba8005005205b499792c7174611ac57e833d0bce1a3443687d31f9649d47ed80b103cd015e0108b6d006e13ec02b8a930b1217a443b8833108e2e1c27d85890bd221bc3ce826910e22124435881506be0e245be823f072a08d45c740578042099c57e85c5006e172c003805705e62e1a02bc7a30e5100de5178021806e005c02b807b017e30ac3ef8fc50fa63f2c4358cc9000a322c99792c708a6327c0108b4e817f29bc03dc037002e015c14780170822015c0518005063e01ec53892c702c6288a03dd32f000900de05f80370b9a309403d834118362ecc152843d163501ee05f8037184a13ec4c580e50b9a06142d685c51636099c558858902fe17a4435887110de3f1442b884904d21e741c491a70ac2157c11f80c503a2038c0708723211601ec0a38788830b02fc01b8c2509f617342f3886b1f8a15f460181850b0e21bc3ce826910e22124072822b15620e2411f8c15052b0e5411a422b85e6001a103c1ff021903a61a4818c817f00dc6158fc510d61f7c40180bf188e03a42e28b4f04ce2b9c6608c8b0cf218349688bed0d1a02c41f291c281d330ac3ef87d3289e10d427b8c8b035a4b4464a80b10b12044c5738267169d02fe01b8c2b1f8a21ac48c84fb0b8a462c1a08007014e02ae0fc825c814f2a0c5a28cc1035a2cf201bc037148d02661e08a66806f17345288a6f006e29c404c834114720eac05382068133170c46987fd1432001c8188a23026216141b48a64806f29bc01b8a670682001c50c87570b9a0d2495b8a22806f1d5c20881f7006e28642c49437198e18743ef8fc50b62532452e886b03f2100c0af85e9147213d411582ab14ca104c184860d25a20f6435080aa806f001c01b9031299100de00386b30132234c208815f14460f9c3068719297e4924a32808f10da03a40a880370fa61ebc05f8208830b03942e680ed0e52303a06cc40b177e036455c415782ae283a0a5c3f9072606140a5831322761e54442428f985613ec7e2886b23150a162e184fb0cde179a13cc5c3070a525c42c40138026001a133cfc3000d09963e981130162022a130c57b068109761e0818c849b0d04003423f80fa4e4433a84a30e25078e2bd810282df15ec0b1c5c302dd055e5138a4f0b861ff2062c5891069004e8dd815703c6058c00980c482c7176c0b18157025a254a11bc5cb15b908c691481028367))))) (q (q (q (ReplayFast.packedGroup 6 0x172c2c48859030603ac437861b17a902be06880af09ea4b4463640af8b8600cc00180af18ea214410c8b86815f172ca7580ae813700cc04381b903f2026c05f80c58782011a05fcc7d14ba170c01985cb0b1203ac057cfc317a9026e019808700da14045c34087810e0bac001408780f6026c63f8c7d09f6021a04dc09b238a034480b8c7e813701ec52e40998bb60a5a043c5dd0d4d00ce1338033152601fe81480028067099c01981f900fe00a455d810f02d2021a03fc2670066043c001875705be2a8403d8acf1ba620c441380e908060844063833904ce00cc00185dd19922b5445285030c1a12d4354878501f901ee173800280e3000c1728006806701c4019816100522aec8e2816100062ba40b48acf15ba238c4288a9280e3100c2ee8033238a034468585b90f0a47e42a392008067099c50c40178bae4cdc084807080270e249b6400f800e05841a04003802e07ec001800f00264a6c9d880868027003c001801703f622a41ab806a801f004c0dc807b001e02fa009c0130aa6003c00b803315610146099802109dd004e00780170026043c1a081051561004e0078051002501ee00180170bb607ec28381330e8601ea028c1611561004e007824d1419000e00b800f03f630940098003017e01fa001c00f002e004c58d85c50bb6000c0fd800702c20d0452385cb09f6179c43687d3022602c40458c2708c20a1422d85bb181d004e00181fb00a2004c5238ab10776303c1c285250b1201fe1e08c1a80f7482c274802100fe119c02680f701ae0e9a010c4d10c1a116c010407189d2141c3a2824b08de17042fa853107a101662ed81fb079603bca0c81968043013407b400f801e043c00b800300421d740fd83c103c5003e02c8071002e000c0078021084206e40fd929b0782011c47a8a2280b301c400b8003001e0164454800f0042170c3ae80170006176c07d86170526142401b84eb2882183433394a30442101403d8b4502aa31d203dc0170006172c47a84f1035101c600b83bb0042003c00b800303f601441e08a5d04f20632010c00f002e000c0fd8071077600849d88b5111ea0f0464b4021802e003c01080710776000c0fd83c100f62d1464a84fb117d01ee47a8589169e13ec1c494dd10d621c44378815109209a43ce835f047e2cb414a8b3c80e3008404c807100f600840078017000623d45a88b350d52072466081ec80e30084087801703f601c409f4099821e005c0fd813e80e301ec0078021002e000c0fd807118fe2154418882719824a8464684f3062901ee010810f001e005c00181fb013201ec09f40998042043c00b81fb027e008400780170006162404c8c7f1096327a04cc10f02be0c1a03dc8f50b122cd44258b4e80e3082c00b4021801e005c01080712536005c00181fb144623d404c407180420eec00b4021801e005c00181fb00e20164010807b10aa20ac3e9923707822d1203dc01703f6053a010c00311ea008202cd4c900b101c600b8051002e07ec5388a5d0132005c001800f10aa20c441392a109e6026a02cca230caa2972010c18b1669003e010800f002e000c3ae81fb02d20f0456e4021802e000c007800702c20982007c021002e000c0fd800f15d22a0c3ab85c500e22b3c204805915423efc50c8165212e2b72038c021001e2ba43ab8a83002e07ec9d88ae700e22a843e282a5212e08da038c2f90042003c5748a830b8a005c00181fb068252fc43685db04c9003e00b8003063e001c0b083410b9601c4210840907ba003c34d882b10621f4c4138cc900f62d4464685c5293e32bc089407b8842016600b85dd00b101c600382f3000e005c2ee8c7f00b350341e587848043005c00181fb00420fa4133805900e2059420a80af15b901c620485c314321a6c4188ad3104e1a341e0860d031a08bc56a405987762b3a010c01704ce2ba48f48a190eae000c010809b01d20f74281869b00f62b52010c5db0042105c9de81370f1e040457481d90e06001a010cc7f159e12b4003401780422db4010801702c201c45ba8a9300b22e8c2e18037172e23d40c491c515f9016600b8509004205840388b7515261ccc5b0828907ca00dc5cb830311ea16245d08afd238a03440938059170e341c96891f90d1a16c42d987a3108e150c5c78547111620a427a91811f510166010801702c201c45ba8a93238a05140c48b9680430084072801702c22ac402c8c270b860fa40628b1b029a023c1b487a4818b0084072801702c22ac402c8c270b9a47140768c0f070a1e442c880e31829016600b802102c2016405f8037183501660b08ab101ca47140a28c0f0c3a306a010c0170606008400b816100e203142e181310ffa0804208810f02b201641b485911875056628483ef0b86173491b814d0fa21f6c0478fc51172164410e83a901be01341458c86826305840878ae7120e04c428482cf08be2b7456a92790781031601085c30822005c0b08071018a1ff40a38157806e2d120a3c5c303f24714093868d028e06dc0a7c3c118e9051e2e18ad3186903162e1841102c22a0c8e28127159e1a3456940218042005c0628303002d03162e2816100e203140a38ae91892325c1f3814d011e06b43d541478b9a0584038866918864adc56e40c58b8a05843fe8abb15ce0f9c2e28161297e21b443887d30f3e0824058943f25a2) (ReplayFast.packedGroup 6 0x11c4288035120a310a023c007002200cc001802b186a011c0b08abb054603e461640338022000c015800703263122015c0330055011e01b8c42806b001c0018fcb0ff600d2019c00305da0042015c01d002205840038c3503222aea008c02b006600440038017000629445928abb178248743e9886d0d8a32c46608c430c2630ea015c0ab005500460158011000e005c5288b25188e4afc0558bc0806708ac015c017000e000c5288b25186a189c8148b74802300ac008801d0b8a001c0018a51188e00cc27d87e7006b0b845e0402b84560046003802b002200ce2c98aba80230044015c01d000e17145288c47189213ec3f3815b1781007600b8b25000f00740158033000e00d42c485910d4600dc64340358056007401980070d4600dc0b094b8803b00cc00e80070b260584574402b8066001c0b0802a806700740038033006a297c1b4859315d100d600b85870206164c023401d800e164c00e8037003a0584003858715b900ae00b803705f90076019802b07ee000c00382ef003a000c52f8587068200d200ec0170039011e2c781ad14f500d601a85cd0f4e140c0624035835a299c5f282a515b100ce00880068057001c01585930b0e015a015c0070b26001c01580350b8a00cc0078341159e28642c0893f154100d600b8b2d166a0c2c1ee819506f220ac4098011150616242c88b4501362cf2015c0070b2600ac019800f15ba48a454940338b0e001a015c007005600445678627143100ae00b8011003b164c54140118b0e003a003c007000600442e28033246e1f4c43685e50b9200d401b94ae802300ac003801715fa084c00e801716a20044596840702a500760158011000e000c3ab801d0b8a00cc91b87d31056011c065819502f20bb41148b86808f04d45be4033800e00ac0b08003152605944288adc803b1d5c00b801d000500ae00880070b9a05840878003058e00cc2e283e7011e17940a68151029221b448385df0fa64924a32802b022500ce00182e30b9a058400b8a83165a2c2c1bd817d07ca19941768b34802300442e280070006011c91b87d310da179401b8032808f011c003805782c200dc56e4047800e004400182e302c223d49558aa1030e21dc54988331ba60bb4567403381f252ba008c007002e00445a8815707d2170c0b0801715060c0c42c8b4f10da3f2c3b187fb0d1a51045854011800e005c0088b3505da000a008c01700061d5c0088579168900460b080171506000c30e8010803b04d457e401181f22bf2003c0330022001c00e80710b8a000c5748c650196536c0bc82291745007600e8007800e000c1708047001e4aac43b88330af631fc0ca8c64808f003c00b8b2d01a62d42008c0330022011c02b807180e20d049a68a1927fe2a8202bc00307ce171457488f5029a040c04787551745011e0088033003b005c5118b51002e15ec8ef88b7104e029a008c22b00660044023805700e20d04081801d2452189c0428ba280e323d40b440579432297405188f50461011e0198047001e01c42bd8c7f193e0e1c29240478466003a008c0170dfa2d4459a85c3008e48a42bd80108067000c03d85c507ce00cc043805707ee01fc04c80af029a37649d8808f09e602fc27d8ba1018b042c13940bf94ce1764517407f868223d49559095158621bc7ff837d107d015e03d8033010e171403f801d0b02015c49f8aa10de22f2202bc5c514321bc452a403380f60f9c2e28003010e015c0558099015e48dc0a68dd927621f4c047886d0066330427d8c8b035a3252057c5c514322a849d887e709f62b9a055c2e10005015e2e2807f003a026403592290146189c02b40a3943206fc51740998b9623d450c9217154101fe03f8002810f000c00382e10006001c03fc2e502b501ee03d801700fe2a0c5118b35070a14945a786a906b6020627b81ec80ff001c16f800280af2a4c5b08385127d011e8588afc803b005c59a8a5d17aa007490b403394ce1d54517401d800640a490340178066164c00e80170066028c001804705e2311a023c0330146005c7e18bc100ae011c62483e30b8600742df90b10ade01b45ba4047a3d2007603f80170066028c5ba80030066007400b80a300ae0b945e08dd310523f14a5580be803b011c04080170066028c5ba8c47003a3f0c5e04081802e00cc05181b903f2015c7e1808116e603641e08c40810300cc2ee805708421d5c0748589010d015e00b8033014601ec61a4047802e00cc0518a50802f000c02b8017006602ac02383851746170c0404057a676026200bc0030132005c201803301323f74051800305ca0114354875d0d9a02bc2c494c30e2a037402b40af85e2063204cc00305d207e41e0818d006616242e58047070a02640578c9f292e1f72057c0330b12011c1c2852504f229c204cc04700660e140558589015e026400140af9742149451740ab815e000c00b8033015e02ac2dc8047081618740518147192d02fe00b818c815f00cc05580d1008e0f741c292431062209c30e81f901c102ae01980470c3a02aa00bc1f90d8a005a04dd31b04824f5a02bd1e70a8a0f4c7658f3300ae3cd2043c7851b51011e019808701360c0c0dc81f9015e0d5c02340af8af6021a04dc087006606e40fc809b238a15ec062409b8066021c0dc81f918fa026c627837b015e297406285c30066)) (q (ReplayFast.packedGroup 6 0x31a059c0cd01da052c082829d016506ae05f81ab1c1a04540dbc5171de506ae05f84770cfe09dc1378ef71d863b6431586530cee220c811914108a63bba0d4c0bf083e1c2c0d480df22e205440ac91e703720e8c2de806b00521cac2a2858d1ee506a606b80ef01ee04fc1ef91e700ae050c43d80f2832f17640434191832202e20c9c1f501760a243ec4191a76202fa09cc0bf0602065c09c815702b206e4383417d837208040a68238827306440c9800702b2021c00e802b00ae01c41ee817d081e109c0158829105a015c40a826900e204e49c8871f04a601ea0c9c1510f02064605f87770171027e13d809e830707d41ee80bb066505560aa81910306064c71c41a5a1ce17e20cdc65721e90506285804c825b007420480168203054401540938b36088c08081070106488c1e38223025a066c0a08092825b041c080819b0f51024e049812c833f1abc197415b93fe1a6a078c0f125360072078c19701e210240ad82c505ea00d20adc08122e2017a078c05f205203c468b80c681e340a417a8131032e0b140cb902905ea04c402f929b026e03c40ad8934833b0e44678419782a202e20c9c191090639120c8c155030612642408e3a8307127424d84e282ab22aca36849f09123e6a07ac0f50b6e22546f24113839a3aca07ac5b701ea124423c8e3a81eb38cc2428f82819f0f8498840c187c20ae202ec10f00ba03d406791e9018103d68cc80be819f017453f40c1817e03048cc8a7e818302fc210851d01a2478c8d7854323f1017602e8a6f169e033c06091e702860ad45d040c197420714988405d94de50ec53780c10226318c5a7818306fe06e42c68725080629bc91a85530e5610848b888a5188e0e8c07a91b31ee63afc74a8815198617cc9d288a11ee23d9c02e874a822710843bf9195018306e42a98421018205440aa878722e201b40898c4718c60e8c38787251efa1bfc7bd41698d1a05a20c7c07b2876144c62a90bd08e6321a070c40b26264b4a06cc0d902a203820c5c437031302d4015418787ee1dca0c2c897199d047e08f8fb70405058e173801702c305841738163184d05ce28285d302e5058e173816282e70d4412d84ee82df14149e3929482c30b9c1798161176505b6a50907506a105860b0869705fe0b9c523816d116a1e7c2ae8765182905b64318255163645c45fb41698ba642d428286cf00c3018426841119c32399c0888e8682cf01bc0b2c1fb040d058e1fb8779286238141d6416186020b9c612415f8822039c407932482b705540714159803a055c1c3807082af015c0154155871600720a9c9230806438480b400380064c220a8c0030661053e00182ba8297000c159405d8006017205ac003016905260018710828f000c55f414580064e9a09fc00325d904de00192e8826b000c4b2413180062eb2094c00316cd049e0018c1e8227000c64c410980062ca2082c00318a5040e0018c4a81ff000c5ef40fd8006324207cc00315ed03de0018b7681e7000c5b840ef80062e02076c00318d103ae0018bba81cb000c61740e380062b8a070c003146d03760018bc481b3000c5f440d780062d7206ac003179d034e0018b30819b000c59c40cb80062c7a063c003162903160018c088183000c5a340bf8006326a05cc003193902ce0018bd8812347cc0b380cd0b4a03040ce809103d102be0fd813d053e3e82055c0ff03e1029e1de8f0081473f7c03f40998baa403c91c8258811f142c39d40878006192a042c003173902060018b4a80bf000c02f407f800a0634216807f0102076c0f281e12176083c8f9920d077e0f0c0a083f3031d0206002818d02ce166c5fe81e9041a031c06a407f800a06340b391f30b360d4c0f5819f0be901ee0018c88808f1d04079804710c212447c64047893a5232018c003102100661ee8030800b474c00291e1000a10b400c4005a3a60012003c00318bd001600282eb000d00d60018bea800f001c001875d0f0e4fda003c003000a001c1758cfe800b1f3c002803522e202ca01ac1ab23a6001401a8003008e01c60018c44808f011c02bc00304ad011e8f58a68806b45c40018c2f00060f8c525801116e100160028035008e09243ae880a808f000c0028553275e192a01ac03523c2001401a8249085a1dfc8eb4035800610b464e4033800633fa003c003085a29a2002c7cf00062e7400185cf000e00141f4802b19963082015c00314d5001601591e1000900ae8e9801c8053000c9f5401d800631e2002d1d3000900663bf91d8802f000c6104007885a309c00383dd085a1f3c0018a69173600462e78cca800f474c003400f8eea365a003c003000a10b48f08c76800b40c41834003800640a40038003000a0b9400b80110eba001c002802900060b842ee8161001e172c3c18d6b1ade3fa400c8a2f17422e1c26486b48033001c002802900060b842ee816100221d743c18d6b1ade3fa400b85c3001e0064264862714aa22742be4019800e00a40078161000a000c1708a5d18fa006462740178022001c014800f02c2000c00282e1002e288c57e8b3508160d9425c868d01023b72008c007000a4cbc008800700520584002800305c229c45d1862718fd00460038029001e001400b800316a22bf40088129165900463ab80b90295001e0088303006600ac00e801102c2001c0018c471576) (ReplayFast.packedGroup 6 0x2ac417f8a1901c6141436d8a8300aa2a84270802115d20674549841101ce01ec05892950d1a0dd43dc87df042e05e4057815d009a04740c290970b2e04246e640af8a0a4e242ce84db24ca465a03dc0e30db62a0c57486eb035a057202ac2ff1432038c36d8a8307d602ec02a8ae90c2202bc3468a9323864c8403d405585121b5201cc03905da286201cc0e30db62a0c95f8ae90c2253643bc86a100aa141436482b108ce198c0ae81011f55008656e80211526173c07186db150613841708ae914322a4c0718ab100724ca2010c0e308762b9c94d8a190db62a0c0578ae920ba141436781a902ba0404010868d030906a62d180e2833b038c7d081fb122e013427e416f82de097a0cdc07d1c41065e038870f01710016002818c832b3c940b68f0483271c946314191845a195c02d86830fee43fc301914682df3f4c4408182800345ec000816e82e318a4421902302e104d633987230e9503fe8ca800281e3425456e40d99c1a3bd40e18eac81af382408a8e7681ab0eec042409b85ea2f5202fc87d0ec5000e0a880b905fe007418180bf01e20ba400182f505fe017c8b8809b01aa0b1404040d581e2043c09a80d501b2035c58583270b9e00dc07f418f819a1504065416587be36f209fc13f1e2e3cc40948f08827f063c09f81651e05063e78a81311e0d001e0878006830711dc33b417188ee112a0b7c4772115006624a801882db125c00c4165892600620b0c5950031057627c801882b7124400c4155891e00620a5c58b003105262458018828f122400c413f890e006209ec485003104e62418018826f11fc00c413188fa0062094c47b0031049e23c80188213127c00c4105893a0062081c4990031040633a80188187030c33440fd8a3a134a048c6e30c0d003e007809080b7016c0cd407f821e01fa07cc53d09cd03de1ee833281eb05941124015802a1ed2079c023215d03be70b8f25022a3a1203ec07d0031011e02384c5003103b688988250d0103ae8ca815081cb05440ab40dd80320a4478840d380ae01c2067c15d14cd00a60148898819b130c0aa80188197130407a8018818f1d7436684450025031629a84d080f70fac05d9209238616ac6c28800803301ec2b6801881330e440ef4091a352146c35492630eea443c2e981b2811714140b784d502da4a5a00cc09915aa321c0488b3d003231b41c580cf171e022c646934d187603140658a64818b171c49f8bdd048e0fe40628143033a315406382dd0f1643e4385868d01624aba062c5c707c2056c16f8c14811701ec643809915aa024459e801918da033c5c785d503f6031461d818f14ca23cc05880bb01162f72062c0c5019e2e3c1f0838b031e29941d2882b26821f4c10180bb204903163ab80cf171e0f841c5814d18760ff49a0868d031e29941d288291056215c3e988030d662f7405d9209055e16ac2d68287025e4af462a401981222cf4643809915aa163403d80c5187605341f3838900322e3c0bf94330dbe10e41d787cb191a204c19f94d88033026456a80c518760e240488b3d029a321c2c6807b027a3e8400c8c8c818b03345328091167a01ec0698b8f027a03141358c8d0ef6037464540d3819a29940488b3d190e03941738c15264a1f7c3e980d310ce3232069d2c301a5039603d877b0ef2322c64680dda57e034e1798bdc819b024459e8c8701322b542c6807b018a0bb460a818f171e05fca1b87df0fc209a436f8c3b04d60fc4189838f0ef2467c64640a989d601a402a8fff2942190465281f281331f3c03d4091818a01ec0488c6d07ea026464687792861026603d83bb171e40740588c8705fe2994179830117ba058464583ed264a1a5c9af91c28123321c0488c8d00f6034c03d89db171e175420d878f271e068c8ed85f5041a05c429c80988123321c03d840301522e3c04880cd15a9024603d8091190d034e0488ad4819b4cfc15a409181220012065d43b0189031e2038c54818b1cac0068c870e4a3152060c243054e1fb4446857081671cbc6d3409b82a2049c02f816305ea0c0c8b880c5026202fc06380f1064204a2003c19701020214003802b00ae01c466f80fd0166030404d802a8167015c0388cdf01fa02cc060c0bf00264d3428780e28167337c07e86cd016a190c29d81ad01c612bc03d409b8d9a058c019401982f210e2009c0130032038a02cc05901ca0f84065405987ba0f9c0694031802e060c01a401981721d5c29d8086802702e408080b9032204e405f80cd002603ac00e805900ae00c405f800706160524463882f0f7620ac4098829102a0e142018fdd0e1600640a18d070162046403e81bb10ca00a404d807a80b3015c0764013817205440c88139017e015c17b801300b203ca009c01d0026042406e80bb11e5004e05f81510026016407c4013817e00740ca882d04d2101c1c281510182053405886a9261e004c05940eb88021c2c0cb80ef01ee04fc8f38057028603cc1028ff3118d033605f82f7017205440c88139037202fc0d48057028e0e8c0d581b9028e015c1d18d271a5602cc03e8e0d05d609bc76c80cd01aa03ac06e8131026e00c421182c9043d03360dc814700ae0e8c69580cd0206034c07280c5081a0c2c1f5814d032503360dc814700ae0e8c6938d2b019a03b60cb80f2819b04dc066810901760302066c869053a))) (q (q (ReplayFast.packedGroup 6 0x11e70981371e2500de707813d1e05004631d863709a1000e078800300ba00dc64a400385ea017407b803700be0044113809b000603ec057842301fa1d5c417879f0ba60ba406d80eb008e1bec04892970562048c16d80bd205d024635b80910dae352c0b440fd972e2d141908c9681f7017417a803717c903de00181f928a2478c1e285d321ce0d32076ce0f02aa385a05bc15b1e11026e07b838b00bf00dc02e82ff18e9017607882ff0006149c17f805d18fa026c00187570a3a017c08085d301d60d34320902f20ee07f46a5821b01d9017e22980fc80bb004402e80f707160bd40578dbd15fa03dc1c582f500ba02bc6de801116c203dc1c583a5105a1e74417879f05ea01740578dbd0022026c0018757016e4d043468ba10476040402f86d70e3e1adc384819f0ba60d34158902f0cc602f66a59076816f026c17a805d015e03ec05b80bd01ee0e2c1d2882b0fa620b41348dbd00221634084949d03a216bc0bd8181129a2e845ba873125a220b43ce80f70b1a04d4008894d105e04042ac82e90c062db435c828d0d221a12084c0f7002205345ba40fb81ee0e2c1d2882b0fa6200c41488571b7a004447982032962050c2d585ad025e03ec346934116e903ee156823d16ea0ff438d834b06262df204dc05d01ee004417a80b101360e2c0578dbd15fa2d844798b75074a20ac9a088030d1a47f41748b6c8137004417f8b870162017407b858d05fe0bd459a8bd507d6026c07d82032962050c0a685ad186a069c1fe871b06aa313a07dc58d0b9e05fc3e887d51f8a215c13492a30abe1b7c1d885ad186a282c1c1409b8246000c22e835080bb042407b805d013603ec17f8c7c821347a404d810901ee017407d80030b1a0bfc63f88b30202148c2d191ae82130bfc8b880f700ba026c61a80fb8716059204dc05d22e203dc17f82f501362ed41c5935b2955026e07b805d071203ec17f809a81f70f746de405da2e20804084805d00220bd45ba8b6123d22e8c34b80fb1fc5042600882ff170d03ee17487a281ef000c06d85a5001d03c600185d30a3a32dc37686e7252a048c27740e181c2049c09e8e3481c338f40ad8f8481b70d3400140d1826e3c82008c3030022000a061c19319290046061804d002103160a48e128187113400140af87c20ed2055c1951c25027604e8f1081530e3c1f8831328f60c0480882710ffd027679d80191c4102667888f2f024e3c82047cf111e8a0554797407b92d243943ff401f803e01ec78481271e2d01ee0aa81391e050186a1d815680bf04040a5874a80ab053406940218bb61c9a00fcf131e0a04c4792401183f640a407d805e801f007c0308055143200445498021159e038c0078ae9011e2a8404c8abb09fe0e4454185c726463f0449f870b156201ec0ba80aa8133023c5508021001e2ba40088a93003e106c07185d5159e0e1c254870f074a2a0c4158fcb0f1e4e3c832825503461a3457385f50a361352047c021001e2ba400f8acf1f862a0c25480991575003e03080111526003c0858ab0801f008456780551432003c0088a93003e106c071883b15060f8403080df0d3620bc3dd809d0235003e00784f300222a4c22180e2801f015450c80e302ba003c573401f80c20044549810b1586018406f8055143200845678ab10152023c573815d015e2a0c1f0801f105620bc3dd811b0186027457440c386ea038a00fc021003e2b3a057c0a900222a4c09d80e2811f02a40088a9301c6023c09d8a82811f2b0c0108acf0702023a054c0e30a2a00442218a92813b015450c80e3016202ec94a86b31541023e0108acf07c2015450c80111526038c007933b15d22ac4204842310561f4c9619275154202c425d406181c6004454985d51f9e106c0308ae70a3642f42a6406180222a4c07185d51f9e0f3434581fb0d9a017e282812b02e60314367405580aa01840718011152617540108acf1f9e106c1c08ac280ab038c02a8ae7008e017a030c01101f62a4a02fc02100222a4c0718acf05ea2a841ef9029156222bc02f882d0f3a147484885830e9642f4078405f802221d202ac0111526038c28e8cd127a2038c0088a9319a21dd457490291562008456782f515420f7c28e90910baa07ec05880d11506171c02f868d1f5e0182008c0111542038c02a873915d101560108acf00222a8407183e3280e20ac2e98375150607e48dd80db205e19e407c401180422b3c02a8ae900222b9c34b80e3011e2ac437285271431023e0108acf00aa2ba40088ae706422a0c0fc83c115ba173c07185d30a0a1a5c1ef82e914323f246e980df105e13bc3cf86b70db2023c0ae401185d62ac41818a1900422b3c02a8ae907be038c34d801110562b741ba83c103f22a0a023c51d0ce204042d18453013a011a03dc021159e0ddc1c383811576147c561405580aa2ac403d82e9143101ee0108acf01c6174c02a8ab107be043c03d806b01c2037c0548297150502a607185050ba613bc36386c909d6043c3ab8201215a02a423a407b8ada038a02ac75700422b3c1ef80551432332c00885ab1f8203a4541405581c646e40108acf01c647a454182c7081607dc9e7882b00aa037c0b99295016203dc9a08aba80ab008456783df058e03840618adc807332dc071402180420b8401082ef15ce00e4550402181c600848c78ae68043) (ReplayFast.packedGroup 6 0x43c02b81590b3221fc67283590aea12f431883c28027001c02b80e3000a1b34009807900fa19fc00b801b074609b413a834f1dae3bb47a2862b0ca605ba00dc10f00b5005e002801905b21e02009c01b021e0014009801705d605647068e1304fe09b413a8e171c1638243158e210dce1bb470d8e192502244c70892931bed006e002800701c6143437b819a802f006c087800700ae038c0ac80050d9a01e403e850d0cfe03bc1758017003a009c08a8ef31e5209b41e440279cf63a0474483a304da09d406b864d069e39e4315816e803b00143738e8f000a001c071807d0a1a4a2a00dc10f02b200147068df904da0bac70580170596386c3738e208033043c003805701c6001404080590032007401380290062006c01982f7220500ce73084f30a1a09fc13a86ef0dd201f408f8e171c1204440608e1a8037001c02b8027000a038c009810f00320074014817705d6006a018c27d003900a6019850d1d4200c40878115022e39c472982f72145009e00380e3003202040878013000a002c0048027006a143404b8ea11bfa04540148e70806b001400380e30026020400e8027003200ce03e803184fa37f2013c027008600fc02580490062143403e8df71c1e382405d8635248e49da018c03f00860024005810f1cc200a6175810c803b001c0718019021e05640028e9d003a010c01f8e5b1c1a01f408b81b6803b001c02b810f0026056407180191d3a00548578ead003a0d64031806a803b043c03e8cbc8027001c02b810f02b20014366801d00260e8c3ae85d90051001e02b807f000e043c0ac80050732016c37986f70dda3bdc7798faf020a040c09c805f1c1a3bd4778837304de07741b84005806600148e98081008a02d40878005012a0c3400e80d307ce00cc17980bf021e058c03680850822173c99280350fbe00c40af880323861b443de4045800a02540434005801e00cc002806f010e00740424005800a043c10a818900de0c340bf805701a601140dc808101920184011817c80df015c022810f03121df43c28c5d00c234a2002c6db0009014e70985f300a5018e0bf808480c30c040c5402d80ee03640e08112800b0014180814e800b00140878301196e0622002c06101be1de408783f5000a1dcc9cf802c800b018c030877902c60eec0a291e701be1ddc3ab87670009018e3bc80d480c3474c3bc83bb02c6039404280e7086e39ec02280e2800b02fc08781f90a7e18342e4800502ba0182022c38900e100162eb8005001d00b63ab83f50602062421891e7202e058c16382b70eb607e43b3815301ca01140168063010e502418e809e805b039480e82c3223606243b3840303f2104c03d806304f6133421b8163015a0b1c18d80f5033e098c037806506e21984016407b877600ac036c16301ce0212031ce771d1610dc73d832b00e1018603e92a4804b07fc0fe802480bf017c1cc800300c20c04468818880c305649f4405f8732054402f81591a52317202fc1510056017c1cc80770126068420982f302c60c0404280bf011a09bc0ae836b063201842ff808080c3039c19b85ab113e00d202fc59b00be0684026852b0be2175c0f4808303fe429404e405f834214ac2f881ef072e1e0462e81e903fe020a02dc1591e0101460089010806300ac05880bb203a020200ec01d060200741dd805b00564ebc0c48643029e003c00c803107ee1dcc0fd92290bb6183429f853719023a8a018c031006a0bcc00e4031803a0e5434683bb00b60204015841b07d602ec018800f0332088406f8051100e470c0b140519f7a1e841019333023100c600e83bb00b602041f5868d005602ec03087d7100a470c0b1801d80b600ac02f8035003a00c40ab807107ba05641d2882b0fa60144030c08100321eb2028c05b005600cc063805b005600740ab807107ba00cc0ac80b9032e0e944158fcb0ebe1a340fd85db0a0e014202fc05b00560bdc019403180b605640158033001e007402f808102ae0e94415806105d600c2030c05b003a00ac02f808102ae01c425481d70171017e8b8807e80b740a494d812d02a201b4040805b003a02e44fd806100e1016ea2180e280a7014c7144031806201c202ac011222500ee39580cf001900be03a807a805b032c2a180cc80330154040401181b60044068827f0c7a18ec31c867b0cfa000c1408271003238d47ca8f611eba00b48b487e91fa6418c4208f97005e3e1426f84dd21ca03ac7c9402f8c0a182486890cf00bd006631c863d0c76006405e80af00b6388c71e803b22d2018c017405b81220622017c7e91fa6418c04490d100be393c1a785530e59006631c863d0c76137c26e809b005e00647a984df0c7218f430280f100b63bb2078ce991d2240d407b405b80b603c476b409b9bf6026c71340f781e203ac77640f18fee40ec8b48f5681d7195c02d91571ce9036e33e801101a209fc31e863b0c6e18e43118f7b1eb63d947bb803b050209c47158f5f026e3da426f84dd1d2e06447bc40d18c7618dc31c867b01b613442f980d081b7036c28280db0c7618e444840db8c6e18e433d80d18efa061c3c24047808e3c12048c09101a21a1a057c0af1c9902f67b181371c4d02be7ca81371f49026e7158e4b1c9a38d4711805b00763442048c091028e00647c240919c7a04a471a405f80c6118a02ec56721bd)) (q (ReplayFast.packedGroup 6 0x5c0434027803a00240dc808d01e50076059801d0047058403e80031c290076026802300fa000c0364007800e07ec02e8084800f013c00381b90036504c07980328037023400440078036013c00483f1000e150c1cd939d003a01440318004803b00241f8839b273a007c01780388037013c005800780fa05847238003800600fc0588003803606e413e826f004e00741b88007000500760dc80070012006c0dc82e700fe0072013c01b000a06e4003401d86e601e2002c4cb000a02e200dc1b90166007200cc01b0166006200dc00500dd0026059801100d6163400d808900fa003c00d801100d6163414080088023006c0d68010801f003c710401b816600f402f8005037201bc02681fb007a007404f8036803305840208008801f384c0148e14801304047a281011e6200a400d4005801202cc0448101007a009c79280930009002600c8009001e016c0244009803201240468009035a02d403a802b2621002603e8067037200ec0048077011e01a403c403b809a385401d806c803704040448f248033006c10080b3008a0064045401b80e20bcc00d86b3014a3ffc2a080268083024c02a401d803a0204020401d80f2041c00e808e8083014c02c403580860102008c065002200d2011c043016d000e00180228063010c018409380220252003c003000d024600880c2811f000ca72408b8006022a044c15d00c901f603e8064810b010c044408380060c32035c00300d5020600184aa80a30044028407f80064dfa03dc04321cd01de00180a080eb004463e406f80222e82030c011188d01260088b4e803700443bf4019807a01840268027000a012400d804300ca00f422d90770032133c0fe816b1949012600880430006009c01e8005009a0124041816720ed01b6057803680cf160c036816080cb009c00980110086000c026803d14de001404a804900ca41da024c00b0037006c01b40058022001402440658202352a022c03d00c100de00880368037011400d406381560b0202ec01700dd016e00180a280a7000c03493848077010c29a808480570ad41ed940a8023010c040801100c201fc056800f0086019401d804d005601f40298019195a41da029c065007602b400d80668077010c69c84c68057010c0018053002200ac005803a80a7010c02d80ad0602014c008802b0006003c52e8a2f13b6002c035405b808600440fd841b271e1e3c0d1802b00b610941e285f50121016e0218003245202b4007830114ba0e2c20d80530022288c9a6805b14a201941c880731de1014e001807714e1010604e838f036a01b405480f9003d00e602281b1002600ca01ac0030a56002c0dc807d02c2040400380531c8900ce01e80ab007203fc01980411d7600d404c808f00d20a0c86e8f01037a3aaa020c0ff0066010405d84ab013500ce01e8063006619c404b8e21009a05b40828f8b1bae011402e9076806701d47248ccd1c86013401980e10c7601ea019c03300c501d679780750126056c7884093827a018c026863b0066372403dc07b010e024c29681ae8067011402e803280eb056c03a8de700c6013404f409d8156003a024c003009102160fc85c080930114024801f013a011a024c04d003e01240148d6b20ed007e09f801f00520372032c0850006117400880ad008613ac03294e5003b010400e4085810a11740088046806310dc01840bb808a018a055c045004d00de01b8095015502e640c8b96816f07ec85240b580060632003c00b000d02ce009806c8163010c02d40ad8022011402f40858de60212023c0ad016500de01b804680ab01c402a807a815b02b409e81051e2d02ae05580b101d902ce78980c51e4901d671a81051f21007600e8074803701a400d8075a70a016202bc0571c2501ce189807500e64e4a058c0ab020a02da057c0291c41019e6568e0f008a002c00980111c2600dc0aa8e1705b6019c02e8132815b385c09c8e10812f02bc04b80ad027a3922057cfab1f3a052472140ad8272025a01bc037024e056c70840579d42071c779400580ae0012052c03d09a1006e034801a813f14d4043409d8082026ea728078812f3e8c0828e3c812b198c00240938cbe0012048d0e70419008e011905e80af197c03d405380ae001402885768003014c000408d8db60002045c08b000102260d28000810f04ac0004085a1720002041c1730001020621f800080ff46ac000407b8562000203cc351000101de8dc8000809f013c0004071996e0002037c8dd000101b6a6a800080cf4a5c0004063a32e0002030d0bd0001017e82b800080b742b40004059a05e000202bc5d1000101262f68000808b169400040438ba6000201fc50b000100f62828000806b17f400040338bf60002018c5f9000100ae2fb8000805317cc00040278d9e000200dc001009a1b3c00d902f003a048483a9296803b00048fc812106a1006e0008019024a0d4200cc0010ba601a40529076802f050400040138b460002008c5110001002e2cb8000800b004434040018002000c0154001800a0c0400040098016002401e85508003004c13e8000800f175c0334001821e05640598019000e038c00081611dea16a42a980e88003004c087800701c6056400286cd0cfe3bdc00b806b0b1a3bd425884b71de23bbc32881710c52060c80c8000802f001433f850d0032) (q (ReplayFast.packedGroup 3 0x405780468003004403e80050b060004001800b01220224007400b80a20032003c009082e00040dc852b0041000600484130002000c0038991071e09ac0da80290026002c0548073031d001e0008003001200140098395014e01f400080030052015c044806107123832002c0010006002401881b48003000400e8009000602cc0b0807d000e001401780a9003e150c65f80348003004400040078016008a000c027000e020c2c68009002a012c00b805f09e6000421b802c8003000c0048e07086e000200bc007000600a40098036802b06e400d8015004a005c009804d00f5005e0dc801b02ee14bc00a802500be) (ReplayFast.packedGroup 0 0x13a00140098009003244c40fd8005000601f4026800709ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32079 : (runProg 6 (evenMask 217) (s32079,get4 s32079 0) p32079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h80 h84 h88 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4718 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z163,Z3793,Z163,Z163⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4919,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1823,Z5774,Z1823,Z1823⟩,⟨(R Z2675 u124 124),(R (R Z7074 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4105,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5089,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z2055 u39 39),Z6208,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2927 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z521,Z4384,Z521,Z521⟩,⟨(R u60 Z1420 60),Z5263,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),Z7734,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4766,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R (R Z5580 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3858,Z189,Z189⟩,⟨Z1105,(R (R Z4965 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1839,(R (R Z5895 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u102 Z2768 102),(R (R Z7194 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z380,Z4152,Z380,Z380⟩,⟨Z1309,Z5123,Z1309,Z1309⟩,⟨Z2073,(R (R Z6296 u16 16) u80 80),Z2073,Z2073⟩,⟨(R u60 Z3003 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z548,Z4452,Z548,Z548⟩,⟨(R u84 Z1456 84),(R (R Z5309 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2277,Z6520,Z2277,Z2277⟩,⟨Z3337,(R Z7781 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4820,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5641,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z275,Z3980,Z275,Z275⟩,⟨(R u88 Z1137 88),Z5000,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1867,Z6004,Z1867,Z1867⟩,⟨(R u103 Z2819 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z455,Z4230,Z455,Z455⟩,⟨Z1353,Z5179,Z1353,Z1353⟩,⟨(R u106 Z2176 106),(R (R Z6320 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3067 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z573,Z4529,Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6584,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),Z4863,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,Z5703,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z302,Z4055,Z302,Z302⟩,⟨(R u88 Z1229 88),Z5049,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2012 103),Z6070,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u88 Z2870 88),(R (R Z7416 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u106 Z495 106),Z4332,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1389,(R (R Z5221 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2212,(R (R Z6341 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z3181 u64 64),(R Z7596 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4586 u63 63) u127 127),Z605,Z605⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2456 u64 64),Z6660,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),(R (R Z4731 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5537,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,(R (R Z5782 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4118 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5100,Z1254,Z1254⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6224,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2942,(R (R Z7447 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z530,Z4406,Z530,Z530⟩,⟨(R u60 Z1429 60),Z5271,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,Z6416,Z2249,Z2249⟩,⟨Z3317,Z7742,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z4773,Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5587,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z6832,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),Z4973,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1847,Z5964,Z1847,Z1847⟩,⟨(R u102 Z2774 102),(R (R Z7200 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u88 Z391 88),Z4182,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1321,Z5133,Z1321,Z1321⟩,⟨Z2083,(R (R Z6306 u16 16) u80 80),Z2083,Z2083⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7464 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z4466 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2293 u124 124),Z6536,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,Z7800,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4827,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6873 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4001,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨(R u102 Z1962 102),Z6020,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u103 Z2832 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z465,Z4247,Z465,Z465⟩,⟨Z1357,Z5185,Z1357,Z1357⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6324 u16 16) u80 80),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7480 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z580,Z4545,Z580,Z580⟩,⟨(R u93 Z1490 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R Z6598 u64 64),Z2382,Z2382⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z4896,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5712,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z314,Z4071,Z314,Z314⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z5056 u63 63) u127 127),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z6112 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u88 Z2876 88),(R (R Z7420 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1406,Z5231,Z1406,Z1406⟩,⟨Z2221,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2221,Z2221⟩,⟨Z3199,(R Z7704 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z613 u80 80),Z4685,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),Z5501,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6672 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4740,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1567 29),Z5545,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3823,Z178,Z178⟩,⟨(R u93 Z1076 93),Z4935,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,(R (R Z5856 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2738,(R Z7094 u64 64),Z2738,Z2738⟩⟩,⟨⟨Z354,Z4123,Z354,Z354⟩,⟨(R u29 Z1273 29),Z5104,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u103 Z2064 103),Z6244,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u60 Z2961 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z539,(R (R Z4420 u63 63) u127 127),Z539,Z539⟩,⟨(R u84 Z1441 84),Z5298,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2260,Z6440,Z2260,Z2260⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4799,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1641 88),Z5604,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2530 49),Z6841,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1121 u24 24),(R (R Z4978 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨(R u102 Z2779 102),(R (R Z7299 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z401 u80 80),Z4194,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1328,Z5143,Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3051 u127 127),(R (R Z7468 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z561,Z4471,Z561,Z561⟩,⟨(R u29 Z1474 29),Z5429,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z6552,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R Z7847 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4837 u63 63) u127 127),Z934,Z934⟩,⟨(R (R Z1737 u38 38) u42 42),Z5666,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4044,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1172 u24 24),Z5015,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6036,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2843,(R (R Z7407 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z476,(R (R Z4251 u63 63) u127 127),Z476,Z476⟩,⟨Z1362,(R (R Z5192 u63 63) u127 127),Z1362,Z1362⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6330 u16 16) u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7484 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4551 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),Z5460,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6608,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4903 u63 63) u127 127),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u103 Z1809 103),Z5739,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R (R Z7038 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z328,Z4077,Z328,Z328⟩,⟨(R u88 Z1237 88),Z5061,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6148,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2883,(R (R Z7435 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4365 u63 63) u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨Z2225,Z6352,Z2225,Z2225⟩,⟨(R Z3208 u110 110),Z7710,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z617 u80 80),Z4694,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5515,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2469,Z6704,Z2469,Z2469⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z4750 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5573,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3829,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1091,Z4956,Z1091,Z1091⟩,⟨Z1835,Z5864,Z1835,Z1835⟩,⟨(R Z2755 u38 38),(R Z7157 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4142,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5113,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2069 102),Z6272,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u106 Z2989 106),(R (R Z7456 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z544,Z4430,Z544,Z544⟩,⟨(R u84 Z1447 84),Z5303,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u106 Z2270 106),Z6504,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4812 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5615,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z259,Z3879,Z259,Z259⟩,⟨(R u88 Z1133 88),Z4989,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1861,Z5996,Z1861,Z1861⟩,⟨Z2791,(R (R Z7305 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5152,Z1343,Z1343⟩,⟨(R u106 Z2166 106),(R (R Z6314 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3060 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z565,Z4498,Z565,Z565⟩,⟨(R u29 Z1479 29),Z5437,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),(R Z6568 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z4855,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5697 u63 63) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2589 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4048 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1183 88),Z5043,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6052,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7412 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z488,Z4317,Z488,Z488⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨Z2199,(R (R Z6335 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,Z4574,Z594,Z594⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6632,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3456⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4910,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1819,(R (R Z5746 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2660,(R (R Z7069 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨(R u88 Z1241 88),Z5069,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2049,Z6184,Z2049,Z2049⟩,⟨Z2887,(R (R Z7439 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨Z1414,Z5254,Z1414,Z1414⟩,⟨Z2237,Z6368,Z2237,Z2237⟩,⟨Z3306,(R Z7729 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4707 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6733 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z692 u16 16),(R (R Z4719 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6766,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z4920 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,Z5775,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4106,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5090,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6212,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u113 Z2928 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4398,Z522,Z522⟩,⟨(R u60 Z1423 60),Z5264,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R Z3314 u127 127),Z7735,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),(R (R Z4767 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5582,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,(R Z6805 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1112,Z4966,Z1112,Z1112⟩,⟨Z1843,Z5938,Z1843,Z1843⟩,⟨(R u102 Z2770 102),(R (R Z7195 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u88 Z382 88),Z4166,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1315,Z5125,Z1315,Z1315⟩,⟨Z2074,(R (R Z6298 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u60 Z3007 60),(R (R Z7461 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z550,Z4454,Z550,Z550⟩,⟨(R Z1462 u124 124),(R (R Z5312 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2279 106),Z6524,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,(R Z7786 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),Z4822,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6862 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3983,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1140,(R (R Z5001 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1869,Z6008,Z1869,Z1869⟩,⟨Z2820,(R (R Z7400 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨Z1354,Z5181,Z1354,Z1354⟩,⟨(R u106 Z2177 106),(R (R Z6321 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3068 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z574,Z4531,Z574,Z574⟩,⟨(R u93 Z1487 93),Z5443,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4866,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1791 u39 39),(R (R Z5704 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z305,Z4062,Z305,Z305⟩,⟨(R u88 Z1230 88),(R (R Z5050 u63 63) u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2013 103),Z6080,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2871,(R (R Z7417 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z496,Z4345,Z496,Z496⟩,⟨Z1390,Z5224,Z1390,Z1390⟩,⟨Z2217,(R (R Z6342 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z3182 u64 64),(R Z7604 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4587 u63 63) u127 127),Z606,Z606⟩,⟨(R u29 Z1504 29),Z5497,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2457 u16 16),Z6664,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z714,(R (R Z4732 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1556 29),Z5538,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3806,Z172,Z172⟩,⟨(R u29 Z1051 29),Z4927,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R (R Z5785 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2731 u101 101),(R (R Z7079 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4119 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),(R (R Z5101 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2061 103),Z6228,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,(R (R Z7449 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z531,(R (R Z4417 u63 63) u127 127),Z531,Z531⟩,⟨(R u60 Z1432 60),Z5273,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),Z6424,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,(R Z7747 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z830,Z4780,Z830,Z830⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6838 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z4974,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1848,Z5968,Z1848,Z1848⟩,⟨Z2775,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z392,(R (R Z4186 u63 63) u127 127),Z392,Z392⟩,⟨Z1322,Z5136,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6307 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7465 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4467 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1471 29),Z5425,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,(R Z7807 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4833,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5658,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2575,(R Z6880 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,⟨Z1167,Z5008,Z1167,Z1167⟩,⟨(R u102 Z1963 102),Z6024,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2835 u127 127),(R (R Z7404 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z470,Z4248,Z470,Z470⟩,⟨Z1358,(R (R Z5186 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6326 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z581,Z4546,Z581,Z581⟩,⟨(R u93 Z1491 93),Z5454,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R Z6600 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4897 u63 63) u127 127),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1799,Z5713,Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z4072,Z317,Z317⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5058,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6116,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u88 Z2879 88),(R (R Z7421 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u106 Z500 106),Z4354,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1407,Z5233,Z1407,Z1407⟩,⟨Z2222,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2222,Z2222⟩,⟨Z3202,Z7706,Z3202,Z3202⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4690 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6680,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z722 u110 110),Z4741,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1580 93),Z5547,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3825,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1077 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z5858,Z1832,Z1832⟩,⟨Z2743,Z7100,Z2743,Z2743⟩⟩,⟨⟨Z357,Z4130,Z357,Z357⟩,⟨(R u93 Z1281 93),Z5109,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2065 103),Z6252,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2971 u42 42),(R (R Z7453 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨Z1442,Z5299,Z1442,Z1442⟩,⟨(R u60 Z2261 60),Z6444,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R Z7765 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1643 88),Z5606,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u88 Z1124 88),Z4979,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1855,Z5980,Z1855,Z1855⟩,⟨(R u102 Z2780 102),(R (R Z7300 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4198,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5146,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),(R (R Z7469 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z562,Z4474,Z562,Z562⟩,⟨(R u29 Z1475 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z6560,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z4847,Z936,Z936⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5667,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2579 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4045 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1177 88),Z5017,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z6042 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2846,(R (R Z7408 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4252 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨Z2189,(R (R Z6332 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4552 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),Z5462,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6620,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1024 84),Z4904,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1810 103),Z5741,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2633 60),(R (R Z7053 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4078,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5062,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2030,(R (R Z6173 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u88 Z2884 88),(R (R Z7436 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4366 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨Z2230,Z6360,Z2230,Z2230⟩,⟨(R Z3209 u110 110),Z7716,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2478,(R Z6708 u64 64),Z2478,Z2478⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4753,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z1836,(R (R Z5865 u63 63) u127 127),Z1836,Z1836⟩,⟨(R Z2757 u38 38),(R Z7166 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4143,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z2070 102),Z6284,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u106 Z2991 106),(R (R Z7457 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨(R u84 Z1450 84),Z5305,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u106 Z2272 106),Z6508,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3331,Z7770,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4814,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5616 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6850,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨(R u88 Z1134 88),(R (R Z4990 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R Z2810 u39 39),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4211,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z5155,Z1346,Z1346⟩,⟨(R u106 Z2170 106),(R (R Z6315 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3061 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z567,(R (R Z4510 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1483 29),Z5438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),Z4857,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5698,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2590 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4050,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1184 88),Z5045,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2008 103),Z6060,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z489 106),Z4318,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨Z2209,(R (R Z6336 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,Z4576,Z599,Z599⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6644,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3458⟩⟩,⟨⟨⟨Z152,Z3767,Z152,Z152⟩,⟨(R u84 Z1030 84),Z4911,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1820,Z5748,Z1820,Z1820⟩,⟨(R u84 Z2667 84),(R (R Z7071 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 Z335 103),Z4099,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1242 88),Z5071,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2050,Z6192,Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z516,Z4374,Z516,Z516⟩,⟨Z1416,Z5256,Z1416,Z1416⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,⟨Z3310,(R Z7731 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4708 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6747 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z693 u16 16),(R (R Z4720 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6770,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3795,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1039 84),Z4922,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨Z2705,(R (R Z7076 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z343,Z4114,Z343,Z343⟩,⟨(R u88 Z1247 88),Z5096,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6216,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u113 Z2933 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7740 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4770,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5583 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z6809,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1113,Z4968,Z1113,Z1113⟩,⟨Z1844,Z5954,Z1844,Z1844⟩,⟨(R u102 Z2772 102),(R (R Z7196 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u88 Z385 88),Z4174,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1316,(R (R Z5126 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2075,(R (R Z6300 u16 16) u80 80),Z2075,Z2075⟩,⟨(R u60 Z3009 60),(R (R Z7462 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2281 106),Z6528,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3351,(R Z7795 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),Z4824,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3992,Z281,Z281⟩,⟨Z1146,Z5002,Z1146,Z1146⟩,⟨Z1870,Z6012,Z1870,Z1870⟩,⟨(R u103 Z2823 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z460,Z4238,Z460,Z460⟩,⟨Z1355,(R (R Z5182 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u106 Z2178 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3072 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z575,Z4534,Z575,Z575⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R (R Z4867 u63 63) u127 127),Z979,Z979⟩,⟨(R u103 Z1796 103),(R (R Z5707 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z306,Z4064,Z306,Z306⟩,⟨(R u88 Z1231 88),Z5052,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2021 103),Z6096,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u88 Z2873 88),(R (R Z7418 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z497,Z4349,Z497,Z497⟩,⟨Z1393,Z5229,Z1393,Z1393⟩,⟨Z2219,(R (R Z6343 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3183,(R Z7696 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z611,(R (R Z4588 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1505 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6668,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4737,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z5540,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3813,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1057 29),Z4931,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,(R (R Z5788 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2734,(R (R Z7080 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z347,(R (R Z4120 u63 63) u127 127),Z347,Z347⟩,⟨(R u29 Z1260 29),Z5102,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2062 103),(R Z6231 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u60 Z2950 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z533,(R (R Z4418 u63 63) u127 127),Z533,Z533⟩,⟨(R Z1434 u20 20),Z5275,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2252 60),Z6428,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,Z7748,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5597 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6839,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1118 u24 24),Z4975,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1849,(R (R Z5970 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u102 Z2776 102),(R (R Z7296 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4187 u63 63) u127 127),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1323,(R (R Z5137 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z3049 u124 124),(R (R Z7466 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z559,Z4469,Z559,Z559⟩,⟨(R u29 Z1472 29),Z5426,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z6544,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R Z7822 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z4834,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1735 u38 38),Z5661,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2576 49),(R Z6882 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4012,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1169 u24 24),Z5010,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1966 102),(R Z6026 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2840,(R (R Z7405 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z471,(R (R Z4249 u63 63) u127 127),Z471,Z471⟩,⟨Z1359,Z5188,Z1359,Z1359⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6327 u16 16) u80 80),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z585,Z4547,Z585,Z585⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6602,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4899,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1800,(R (R Z5716 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4073,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1235 88),Z5059,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6136,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u88 Z2881 88),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u106 Z501 106),Z4361,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1408,(R (R Z5234 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2223,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2223,Z2223⟩,⟨(R Z3205 u110 110),Z7707,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z615,(R (R Z4691 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1509 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2466,Z6692,Z2466,Z2466⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4745,Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,⟨(R u93 Z1082 93),Z4952,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R (R Z5859 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2747,Z7126,Z2747,Z2747⟩⟩,⟨⟨Z360,Z4134,Z360,Z360⟩,⟨(R u93 Z1286 93),Z5110,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),Z6256,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u106 Z2978 106),(R (R Z7454 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z542,Z4426,Z542,Z542⟩,⟨(R u84 Z1444 84),Z5301,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2262 60),Z6496,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3325,(R Z7767 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1647 88),(R (R Z5607 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2532 49),(R Z6847 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,Z3877,Z250,Z250⟩,⟨(R u88 Z1125 88),Z4980,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1858,Z5988,Z1858,Z1858⟩,⟨Z2782,(R (R Z7301 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),Z4202,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,(R (R Z5147 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u106 Z2164 106),(R (R Z6312 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3055 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z563,Z4491,Z563,Z563⟩,⟨(R u29 Z1476 29),Z5432,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z6564,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,(R (R Z4848 u63 63) u127 127),Z953,Z953⟩,⟨(R u102 Z1751 102),(R (R Z5671 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2587 49),Z6907,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,(R (R Z4046 u63 63) u127 127),Z290,Z290⟩,⟨(R u88 Z1180 88),(R (R Z5020 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z6044 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2852,(R (R Z7409 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z484 u42 42),Z4313,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨Z2197,(R (R Z6333 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7486 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4566,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2412 109),Z6624,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4906,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1815,(R (R Z5742 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u60 Z2645 60),(R Z7067 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5067,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2047,(R (R Z6176 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u88 Z2885 88),(R (R Z7437 u16 16) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4367 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1412,(R (R Z5246 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2235,Z6364,Z2235,Z2235⟩,⟨Z3304,Z7723,Z3304,Z3304⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4705 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5519,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u110 110),(R Z6712 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4754,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5577,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨Z1837,(R (R Z5868 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u102 Z2763 102),(R (R Z7191 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4146,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨(R u102 Z2071 102),Z6288,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2994 u124 124),(R (R Z7458 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z546,Z4447,Z546,Z546⟩,⟨Z1451,(R (R Z5306 u63 63) u127 127),Z1451,Z1451⟩,⟨Z2273,Z6512,Z2273,Z2273⟩,⟨Z3333,(R Z7775 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4815,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5638,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6855 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z264,Z3959,Z264,Z264⟩,⟨(R u88 Z1135 88),Z4991,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1865,Z6000,Z1865,Z1865⟩,⟨(R u103 Z2816 103),Z7323,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4214,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5156 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u106 Z2171 106),(R (R Z6316 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3062 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z568,(R (R Z4511 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 Z1484 93),Z5439,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6576,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R (R Z4858 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,Z4052,Z294,Z294⟩,⟨Z1200,(R (R Z5046 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u103 Z2009 103),Z6062,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z491,Z4322,Z491,Z491⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨Z2210,(R (R Z6338 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z600,Z4582,Z600,Z600⟩,⟨(R u29 Z1501 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6648,Z2435,Z2435⟩,Z3460⟩⟩,⟨⟨⟨Z159,Z3773,Z159,Z159⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4915,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,(R (R Z5749 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u84 Z2670 84),(R (R Z7072 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z336 103),Z4100,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1243 88),(R (R Z5072 u63 63) u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6200,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u49 Z2902 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z518,Z4378,Z518,Z518⟩,⟨(R u60 Z1417 60),(R (R Z5257 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z6384,Z2239,Z2239⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7732 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4714,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5527,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R Z6749 u16 16) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R Z4730 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6772,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1042,Z4923,Z1042,Z1042⟩,⟨Z1826,(R (R Z5778 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2708 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4117 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1251 88),Z5097,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6220,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2934 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,Z4405,Z525,Z525⟩,⟨(R u60 Z1426 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6412,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3316 u124 124),Z7741,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R Z774 u80 80),Z4771,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5586 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6817 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨Z1846,Z5958,Z1846,Z1846⟩,⟨Z2773,(R (R Z7199 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u88 Z389 88),Z4176,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1317,Z5127,Z1317,Z1317⟩,⟨Z2076,(R (R Z6305 u16 16) u80 80),Z2076,Z2076⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7463 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4465 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2283 106),(R Z6532 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z920 84),(R (R Z4825 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6868 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4000,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨(R (R Z1894 u38 38) u39 39),Z6016,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2829 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z462,Z4239,Z462,Z462⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨(R u106 Z2182 106),(R (R Z6323 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7479 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨(R u93 Z1489 93),Z5452,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6596,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,(R (R Z4893 u63 63) u127 127),Z980,Z980⟩,⟨(R u103 Z1797 103),Z5711,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z4070,Z308,Z308⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5053 u63 63) u127 127),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 Z2022 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2875 88),(R (R Z7419 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u106 Z498 106),Z4350,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1405,Z5230,Z1405,Z1405⟩,⟨Z2220,(R (R Z6344 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3195,Z7703,Z3195,Z3195⟩⟩,⟨⟨(R Z612 u80 80),Z4678,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6670 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4738,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1565 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3816,Z176,Z176⟩,⟨(R u93 Z1070 93),Z4933,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,⟨Z2736,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,⟨(R u29 Z1261 29),Z5103,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2063 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u60 Z2959 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z536,(R (R Z4419 u63 63) u127 127),Z536,Z536⟩,⟨Z1440,(R (R Z5276 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u60 Z2259 60),Z6436,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,(R Z7753 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4783 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1637 88),Z5603,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2529 49),Z6840,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3874,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1119 u24 24),Z4977,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R (R Z5972 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u102 Z2777 102),(R (R Z7298 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4188 u63 63) u127 127),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1327,Z5142,Z1327,Z1327⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z560,Z4470,Z560,Z560⟩,⟨(R u29 Z1473 29),Z5427,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z6548,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3372,(R Z7836 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z926,Z4836,Z926,Z926⟩,⟨(R Z1736 u42 42),(R (R Z5662 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),(R Z6883 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,⟨(R Z1170 u24 24),(R (R Z5011 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1969 102),Z6030,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,(R (R Z7406 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z473,(R (R Z4250 u63 63) u127 127),Z473,Z473⟩,⟨Z1360,(R (R Z5189 u63 63) u127 127),Z1360,Z1360⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6328 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3105,(R (R Z7483 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4550 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6604,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4900 u63 63) u127 127),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u103 Z1808 103),Z5738,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z323 u39 39),Z4074,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1236 88),Z5060,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6138,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u88 Z2882 88),(R (R Z7434 u16 16) u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z502,Z4362,Z502,Z502⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨Z2224,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2224,Z2224⟩,⟨(R Z3207 u110 110),Z7708,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4692 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2467,Z6696,Z2467,Z2467⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4749,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z5572,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3827,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1083 93),Z4955,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R (R Z5862 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2749,(R Z7127 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z366,Z4138,Z366,Z366⟩,⟨(R u93 Z1287 93),Z5111,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2068 102),Z6260,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u106 Z2982 106),(R (R Z7455 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z543,Z4428,Z543,Z543⟩,⟨Z1445,(R (R Z5302 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u106 Z2269 106),Z6500,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3327,(R Z7768 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1650 88),Z5612,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2549 113),Z6848,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3878,Z255,Z255⟩,⟨Z1131,Z4981,Z1131,Z1131⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨Z2787,(R (R Z7303 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5151,Z1336,Z1336⟩,⟨(R u106 Z2165 106),(R (R Z6313 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3056 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R u29 Z1477 29),Z5433,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),(R Z6567 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z4849,Z954,Z954⟩,⟨(R u106 Z1753 106),Z5693,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2588 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4047 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1182 88),Z5042,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6046,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z486,Z4314,Z486,Z486⟩,⟨Z1374,Z5210,Z1374,Z1374⟩,⟨Z2198,(R (R Z6334 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z593,Z4567,Z593,Z593⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6626 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4909,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R (R Z7068 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z333 103),Z4083,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5068,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2048,Z6180,Z2048,Z2048⟩,⟨(R u88 Z2886 88),(R (R Z7438 u16 16) u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z506,(R (R Z4368 u63 63) u127 127),Z506,Z506⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨Z3305,(R Z7726 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4706 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6716 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z768,Z4756,Z768,Z768⟩,⟨(R Z1604 u127 127),Z5579,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2519 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1102,Z4964,Z1102,Z1102⟩,⟨Z1838,(R (R Z5871 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2764,(R (R Z7192 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4150,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨(R u102 Z2072 102),(R (R Z6294 u16 16) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2999,(R (R Z7459 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z547,Z4450,Z547,Z547⟩,⟨(R u84 Z1453 84),Z5308,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,⟨Z3335,Z7776,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z900,Z4816,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3976,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1136 88),Z4997,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1866,Z6002,Z1866,Z1866⟩,⟨Z2817,Z7351,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z5178,Z1352,Z1352⟩,⟨(R u106 Z2172 106),(R (R Z6318 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3066 60),(R (R Z7475 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z569,Z4514,Z569,Z569⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z4862,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z5701 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4054,Z300,Z300⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5047,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 Z2010 103),Z6068,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2868,(R (R Z7415 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z492 106),Z4326,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1383,Z5220,Z1383,Z1383⟩,⟨Z2211,(R (R Z6340 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3180 u64 64),(R Z7587 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z601,Z4584,Z601,Z601⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2446,Z6656,Z2446,Z2446⟩,Z3462⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3774,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4917,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,(R (R Z5752 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u84 Z2673 84),(R (R Z7073 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z340,Z4104,Z340,Z340⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5088,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6204,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4382,Z519,Z519⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨Z2240,Z6388,Z2240,Z2240⟩,⟨(R (R Z3312 u124 124) u127 127),Z7733,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4716,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z5528,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6757,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32079 ok32079)
