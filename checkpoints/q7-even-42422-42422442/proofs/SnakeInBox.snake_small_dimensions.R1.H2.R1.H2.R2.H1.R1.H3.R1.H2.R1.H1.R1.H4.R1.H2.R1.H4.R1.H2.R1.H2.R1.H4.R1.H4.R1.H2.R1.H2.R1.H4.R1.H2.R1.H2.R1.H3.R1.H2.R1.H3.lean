import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s32916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 6641584558137745408030) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159878) (lf 139646433149012) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007157) (lf 8707745985290935238668) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1144006675268616232) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 1144001175227105310) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826975) (lf 138004547862548) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 1044943972181000214) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 100066497658934) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418983) (lf 819749696624312364) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 17181925552) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 127555160834104) (lf 3457325) (lf 3457325))) (node (node (lf 125906229469349) (lf 711647911599128592) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 864790090139303988) (lf 1614019) (lf 1614019)) (node (lf 62129856897071) (lf 78069083783176) (lf 62129856897071) (lf 62129856897071)) (lf 3473761))) (node (node (node (lf 1335435) (lf 1080971122617221136) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 774706003098042398) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078755400) (lf 16845766664) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112709673787531) (lf 94563771711523) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 810740296735686696) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 17181925398) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1044931881579905060) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327047) (lf 105559559266368) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 1080958476085788716) (lf 1564861) (lf 1564861)) (node (lf 13282160193960214593576) (lf 1062957274601717828) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277113) (lf 140753327489132) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 774698306382430224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 864791190456238134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943791) (lf 1044926379994693640) (lf 16040943791) (lf 16040943791)) (lf 3359083))) (node (node (node (lf 13221601413) (lf 86867056025630) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 7527082316872943042590) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531287650685304900) (lf 137998104690700) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023657) (lf 1153029266276384782) (lf 2023657) (lf 2023657))) (node (node (lf 25840603750411) (lf 95663149137955) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 92364614467624) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315693637) (lf 137999849816102) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 9076734923155465437220) (lf 3277079) (lf 3277079))) (node (node (lf 157236471259158) (lf 112163273048140) (lf 157236471259158) (lf 157236471259158)) (node (lf 12953559221) (lf 819750794525327406) (lf 12953559221) (lf 12953559221)) (node (lf 9224444023324234301610) (lf 1130534362313244752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 140753058463800) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 810727104206766096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 105559559307328) (lf 1679563) (lf 1679563)) (node (lf 141303419363565) (lf 17180327944) (lf 141303419363565) (lf 141303419363565)) (lf 3342711))) (node (node (node (lf 13356032135) (lf 864783491727163427) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 8855301933377975222302) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 210015244697710) (lf 936838887815544854) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11745353871) (lf 918841538447507508) (lf 11745353871) (lf 11745353871)) (node (lf 134153036538020) (lf 9372026945722454507560) (lf 134153036538020) (lf 134153036538020)) (node (lf 7449944167) (lf 138001864065092) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 1044926379994841126) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 131954482479190) (lf 1368227) (lf 1368227)) (node (lf 21475369016) (lf 918829987132964910) (lf 21475369016) (lf 21475369016)) (node (lf 132507057873069) (lf 140754334613612) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178833) (lf 1153051260267364422) (lf 3178833) (lf 3178833))) (node (node (lf 97318121824421) (lf 918813494592765968) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 9372026958916594040896) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 140753998102536) (lf 132506789224625) (lf 132506789224625)) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 918841536031588368) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 756691604454309918) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978771065127054) (lf 139646433230934) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7852564533) (lf 1153051256375050252) (lf 7852564533) (lf 7852564533))) (node (node (lf 3020005387) (lf 878297596391964716) (lf 3020005387) (lf 3020005387)) (node (lf 132504104607917) (lf 1080950779504492574) (lf 132504104607917) (lf 132504104607917)) (node (lf 23623114846) (lf 137999849668630) (lf 23623114846) (lf 23623114846)) (node (lf 3285391) (lf 1044949469739221014) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 1144014371850010678) (lf 1543675923) (lf 1543675923)) (node (lf 135252682399922) (lf 864785692092792876) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076870068535266164902) (lf 127553751547960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 891820490170613828) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855906) (lf 9371657637358869921808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9371810779537410097204) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 108856348950536) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3162467))) (node (node (node (lf 1089541) (lf 878294296917508126) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 6641611579735509680158) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078722576) (lf 138001997414408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577880247) (lf 7674593210272011567118) (lf 16577880247) (lf 16577880247))) (node (node (lf 774698310208405636) (lf 107213927219244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 819747495990444072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990891) (lf 138000521789476) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 936838887815708708) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 1144019869408149568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 1144008871808516140) (lf 2056381) (lf 2056381)) (node (lf 132506789388457) (lf 1130538759554515012) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 140753998577782) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 6641611572038928285712) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 100062001168438) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 107763951239176) (lf 17114718383) (lf 17114718383)) (lf 3211631))) (node (node (node (lf 1006706695) (lf 89620801650718) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 8855247890182446678046) (lf 61026049810447) (lf 61026049810447)) (node (lf 65427317907479) (lf 138000521592844) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105577) (lf 1153051256509267982) (lf 2105577) (lf 2105577))) (node (node (lf 96216999387275) (lf 107214061355054) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 1144006672785145896) (lf 64325255864341) (lf 64325255864341)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 9076861023945032040484) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459918) (lf 10939449428) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 819750796135940142) (lf 12953575607) (lf 12953575607)) (node (lf 7315742797) (lf 1062977065811017832) (lf 7315742797) (lf 7315742797)) (node (lf 3211591) (lf 140753863868472) (lf 3211591) (lf 3211591))) (node (node (lf 57727112241189) (lf 819734302790434832) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 918839883542921280) (lf 1663115) (lf 1663115)) (node (lf 132507192074417) (lf 140750642249736) (lf 132507192074417) (lf 132507192074417)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 92369916067880) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715618958) (lf 86867190546462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 140748628738070) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 44531361898509) (lf 98966986031156) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508531) (lf 783720898799976492) (lf 65424767508531) (lf 65424767508531)) (node (lf 7986864231) (lf 138002669371472) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 1153029267886997542) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 131952334995552) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575601) (lf 9371864819434403758126) (lf 12953575601) (lf 12953575601)) (node (lf 132507057627309) (lf 1130538762775740532) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391829) (lf 1153051260938453072) (lf 3391829) (lf 3391829))) (node (node (lf 96768366002340) (lf 79170609250320) (lf 96768366002340) (lf 96768366002340)) (node (lf 8707800064226900869260) (lf 6443155528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 792723703766220812) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 734173610343907344)))) (node (node (node (node (lf 1204357) (lf 79170608848912) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 9371702681051725103134) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418185) (lf 137998238859272) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443547829) (lf 96766552883214) (lf 16443547829) (lf 16443547829))) (node (node (lf 5167521805) (lf 819749701120606252) (lf 5167521805) (lf 5167521805)) (node (lf 132503030800529) (lf 7527046293573482151976) (lf 132503030800529) (lf 132503030800529)) (node (lf 843843) (lf 138001863180310) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 747687701855387684) (lf 3350935) (lf 3350935))) (node (node (lf 3556941843) (lf 105558753935395) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558581) (lf 9371810775139363586092) (lf 35737953558581) (lf 35737953558581)) (node (lf 62129454227529) (lf 138004682096696) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391797) (lf 140750777352262) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 756683908007133200) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 98962489655348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203907735783) (lf 936838887815544840) (lf 140203907735783) (lf 140203907735783)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 783715955963707422) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 7527055295275178770462) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178579089) (lf 129752774836232) (lf 132505178579089) (lf 132505178579089)) (node (lf 140204310421687) (lf 936845489046421518) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 918828891447050372) (lf 810743601377476654) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 819747497601056808) (lf 12282388627) (lf 12282388627)) (node (lf 1990819) (lf 1130531060825522212) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 1107975676205924388) (lf 3244303) (lf 3244303))) (node (node (lf 1302683) (lf 13086933064) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 1925227) (lf 1062958374113345606) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 140750642249784) (lf 3408193) (lf 3408193))) (node (node (lf 127004935774343) (lf 783705505637187600) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 100062001266742) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946257) (lf 130853695766536) (lf 62129856946257) (lf 62129856946257)) (lf 3375473))) (node (node (node (lf 1543626759) (lf 1080971123556745246) (lf 1543626759) (lf 1543626759)) (node (lf 1360147563759878158) (lf 819741999237611550) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 190221820510282) (lf 1130512367516958732) (lf 190221820510282) (lf 190221820510282)) (node (lf 2056427) (lf 91263223513108) (lf 2056427) (lf 2056427))) (node (node (lf 10671497359) (lf 107214061436974) (lf 10671497359) (lf 10671497359)) (node (lf 11363716797751741530132) (lf 9371864816135868874792) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 96768163774502) (lf 3359007) (lf 3359007))) (node (node (lf 1581201) (lf 13087014996) (lf 1581201) (lf 1581201)) (node (lf 12819292335) (lf 864786791604420654) (lf 12819292335) (lf 12819292335)) (node (lf 7584194637) (lf 1130538761970434152) (lf 7584194637) (lf 7584194637)) (node (lf 3457353) (lf 8560226106682844512324) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 864770298124697616) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 105559559405632) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419347177) (lf 1044949469739221000) (lf 141303419347177) (lf 141303419347177)) (lf 3473789))) (node (node (node (lf 9740205152082650513412) (lf 918841537642201128) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524526737) (lf 918821191039942686) (lf 97318524526737) (lf 97318524526737)) (node (lf 1826911) (lf 140754333843470) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 130853695766550) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1225023080250851340) (lf 1080971125033140276) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 30239992635415) (lf 9371729710346070769708) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986798631) (lf 138004548419692) (lf 7986798631) (lf 7986798631)) (node (lf 3375401) (lf 1153049059096592422) (lf 3375401) (lf 3375401))) (node (node (lf 88253503491431971867082756) (lf 139646433230915) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728433) (lf 95663954772014) (lf 141300197728433) (lf 141300197728433)) (node (lf 8855504637150434525356) (lf 96766418583560) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490135) (lf 1153052362329145452) (lf 3490135) (lf 3490135))) (node (node (lf 127555161366694) (lf 79171280355344) (lf 127555161366694) (lf 127555161366694)) (node (lf 14027415695) (lf 112156629188684) (lf 14027415695) (lf 14027415695)) (node (lf 7986913395) (lf 7231871351402665394188) (lf 7986913395) (lf 7986913395)) (lf 774698303698001936)))) (node (node (node (node (lf 1204359) (lf 89619862126608) (lf 1204359) (lf 1204359)) (node (lf 1351139264859291660) (lf 7084324430306089467934) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62128917192777) (lf 137999715434504) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975260727) (lf 1071934784021905422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 42334217674757) (lf 918841537910636588) (lf 42334217674757) (lf 42334217674757)) (node (lf 8855234388183685070992) (lf 783718699910938664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1925349) (lf 138004547862550) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1153012775078117412) (lf 3514795) (lf 3514795))) (node (node (lf 5704687637) (lf 105564055715904) (lf 5704687637) (lf 5704687637)) (node (lf 1405154423445291048) (lf 918828887621337132) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 13282160193960349040680) (lf 17181925432) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 1108013063494090856) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 6715389541134645952528) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878448541828) (lf 1144013269855109172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735727) (lf 96768163627016) (lf 140203907735727) (lf 140203907735727)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 819744752982736926) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 8855220868584682405918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309182611) (lf 138005219033096) (lf 16309182611) (lf 16309182611)) (node (lf 16577896681) (lf 936826793187803150) (lf 16577896681) (lf 16577896681))) (node (node (lf 25839664226315) (lf 878301994572759086) (lf 25839664226315) (lf 25839664226315)) (node (lf 1482805) (lf 864783493874843688) (lf 1482805) (lf 1482805)) (node (lf 7852597349) (lf 140754334023716) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 1153029267752779812) (lf 3522833) (lf 3522833))) (node (node (lf 2326540) (lf 139651063988296) (lf 2326540) (lf 2326540)) (node (lf 1400987) (lf 810743596881182766) (lf 1400987) (lf 1400987)) (node (lf 7449960523) (lf 140754334302278) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 1098992666072973368) (lf 3522881) (lf 3522881))) (node (node (lf 6715398561535624495238) (lf 9371729694952907980816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1144014369366736950) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792662171728) (lf 108856349229064) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506547))) (node (node (node (lf 4764917767) (lf 810740295393411107) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155279) (lf 7527136360068471586846) (lf 105015240155279) (lf 105015240155279)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413)) (node (lf 3113068) (lf 140753326931988) (lf 3113068) (lf 3113068))) (node (node (lf 11745222795) (lf 864790088797028387) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574692) (lf 92365419888680) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443547845) (lf 140754334040102) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1107982276497424422) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 6443155523) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 9371810776238875213870) (lf 17114325167) (lf 17114325167)) (node (lf 7315693613) (lf 1130537662727225452) (lf 7315693613) (lf 7315693613)) (node (lf 3342667) (lf 1153051260133146692) (lf 3342667) (lf 3342667))) (node (node (lf 10920724715757726105608) (lf 864770299735310352) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12249124497688531386436) (lf 1080969471202082880) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347121) (lf 140753058463752) (lf 141303419347121) (lf 141303419347121)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 92365419511843) (lf 2885787659) (lf 2885787659)) (node (lf 132503030849705) (lf 9371864810638310735902) (lf 132503030849705) (lf 132503030849705)) (node (lf 8523604055) (lf 16844783636) (lf 8523604055) (lf 8523604055)) (node (lf 17248952513) (lf 17180327958) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879456911) (lf 100066497560630) (lf 11879456911) (lf 11879456911)) (node (lf 11437233557518980268054) (lf 810742497369554988) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15638257863) (lf 138005085290612) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 1153056755678101542) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 6346391609265000529936) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1144009971320225838) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 140746883694600) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 1153056760509939822) (lf 3539291) (lf 3539291))) (node (node (lf 3154468875) (lf 1143993478645809168) (lf 3154468875) (lf 3154468875)) (node (lf 16040730767) (lf 1144026463994642508) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 140749300662284) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312))))) (node (node (node (node (node (lf 155653) (lf 864780748316999696) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 999913480043151502) (lf 131948912312404) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679253) (lf 1153029266142167052) (lf 7852679253) (lf 7852679253))) (node (node (lf 7453250302387237781643) (lf 1144021519011135528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390276241) (lf 86867861749790) (lf 97318390276241) (lf 97318390276241)) (node (lf 17114587295) (lf 138005084798996) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 1062958370958917654) (lf 3219847) (lf 3219847))) (node (node (lf 114910844559501) (lf 100062001127478) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802505322663) (lf 8855256905078282829868) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577781959) (lf 138001863180344) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 130853695766584) (lf 3506477) (lf 3506477))) (node (node (lf 99517413499013) (lf 711647911733346320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 864790090273521716) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 1044913185854963720) (lf 69826572574767) (lf 69826572574767)) (lf 3490145))) (node (node (node (lf 1597579) (lf 1143993478645309456) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 774706003769131038) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632368042000) (lf 10402332680) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 65427854778423) (lf 1153011674090078222) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 95117487743109) (lf 94564442800163) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 810740298346299432) (lf 3691421747) (lf 3691421747)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 1098975077108449316) (lf 3227913) (lf 3227913))) (node (node (lf 47830836371463) (lf 107215269396544) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 1144008871808499756) (lf 1548467) (lf 1548467)) (node (lf 16175145191) (lf 1130533261996294212) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 1099009162774216814) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 774698306516647952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 8855301946572114755638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 1062940778772611080) (lf 17114718439) (lf 17114718439)) (lf 3178861))) (node (node (node (lf 13221798021) (lf 89620801552414) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 810734799982854174) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 738675560435449868) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17248985321) (lf 1153035863346249742) (lf 17248985321) (lf 17248985321))) (node (node (lf 25840603750407) (lf 95668451049518) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412501) (lf 92364748685352) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605)) (node (lf 3326231) (lf 1153035864822644772) (lf 3326231) (lf 3326231))) (node (node (lf 157236471259150) (lf 1080976071694614604) (lf 157236471259150) (lf 157236471259150)) (node (lf 12953559213) (lf 7527091332868290822190) (lf 12953559213) (lf 12953559213)) (node (lf 1941613) (lf 1130537660848177232) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1108015258624950328) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 9371756716550672252944) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1080969471201968192) (lf 15772262603) (lf 15772262603)) (node (lf 132507192107185) (lf 891820483057057800) (lf 132507192107185) (lf 132507192107185)) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 864783498371137576) (lf 22541129293831) (lf 22541129293831)) (node (lf 8781505959783715651750) (lf 9371810767442782191646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 210015244697694) (lf 96768163627030) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 6420178585566483398790) (lf 107214463991860) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 108863463579718) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 1062940778772758566) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 139648916504662) (lf 1400995) (lf 1400995)) (node (lf 21475369016) (lf 918829987267182638) (lf 21475369016) (lf 21475369016)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211601) (lf 1153056757825585222) (lf 3211601) (lf 3211601))) (node (node (lf 128104447402149) (lf 918813495263854608) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 112156629106760) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419117745) (lf 6124958620587021942796) (lf 141303419117745) (lf 141303419117745)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79170474631184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 756691604588527646) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 1144046255204073558) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852433461) (lf 1153052355886694412) (lf 7852433461) (lf 7852433461))) (node (node (lf 5167489035) (lf 810742494416699427) (lf 5167489035) (lf 5167489035)) (node (lf 132503030833297) (lf 1144001175227203614) (lf 132503030833297) (lf 132503030833297)) (node (lf 193520556818512) (lf 11812429846) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293443) (lf 1071971067906097174) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 107215269199936) (lf 3422724115) (lf 3422724115)) (node (lf 135252212596902) (lf 864785692227010604) (lf 135252212596902) (lf 135252212596902)) (node (lf 1908841) (lf 138004279394360) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 1044942877501489220) (lf 3506479) (lf 3506479))) (node (node (lf 8412490009117514285188) (lf 7084306408210998558736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 98962489540660) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735787) (lf 747687700647411720) (lf 140203907735787) (lf 140203907735787)) (lf 3195235))) (node (node (node (lf 872488965) (lf 774706000279396382) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 6715398556030482104350) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 138002668584968) (lf 16174948557) (lf 16174948557)) (node (lf 17114783975) (lf 8560036925811680657422) (lf 17114783975) (lf 17114783975))) (node (node (lf 918813498284261508) (lf 1080958479508570156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 7527091329569755938856) (lf 12282405043) (lf 12282405043)) (node (lf 1925315) (lf 90170355810340) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 1044925280483213348) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965458) (lf 1144019866924638272) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564851) (lf 1080958476085887020) (lf 1564851) (lf 1564851)) (node (lf 15638241449) (lf 140754334285892) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 891820483057057848) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 1080963973643829302) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017710) (lf 108863462883336) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 86867861594142) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 9371756724247253647390) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 85221546852364) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134952) (lf 114354578178068) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 9731956875) (lf 95663954444323) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 918826688598081576) (lf 64324987297813) (lf 64324987297813)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 1153051257985663012) (lf 3473693) (lf 3473693))) (node (node (lf 1302673) (lf 6443139107) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 8855256906177794457646) (lf 12953575599) (lf 12953575599)) (node (lf 7315742765) (lf 1130533264412213352) (lf 7315742765) (lf 7315742765)) (node (lf 3260743) (lf 7674737355146901635140) (lf 3260743) (lf 3260743))) (node (node (lf 31338833174537) (lf 819734303461523472) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 936857579513495560) (lf 141303419363537) (lf 141303419363537)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 107213658587176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 86867861635102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 11811618838) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 44531361898505) (lf 98962489499700) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 783720898934194220) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449927751) (lf 127555161251944) (lf 7449927751) (lf 7449927751)) (node (lf 3260711) (lf 8560226090190170095654) (lf 3260711) (lf 3260711))) (node (node (lf 24741763391493) (lf 131954482479200) (lf 24741763391493) (lf 24741763391493)) (node (lf 141300197744817) (lf 95663954755630) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497500845) (lf 140754334679156) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 9076861061328427384936) (lf 3424597) (lf 3424597))) (node (node (lf 1044931881915957412) (lf 79171280338960) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132620) (lf 131948912312392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107209818288) (lf 738667308461096972) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 878288798419763216)))) (node (node (node (node (lf 1335429) (lf 79170609111056) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 6420241643651337650206) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 16844488712) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 891790796242731022) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 42334217707533) (lf 864785690750451747) (lf 42334217707533) (lf 42334217707533)) (node (lf 132504104607889) (lf 774711501327269928) (lf 132504104607889) (lf 132504104607889)) (node (lf 843811) (lf 138001997414422) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 7674593222366639472676) (lf 3416479) (lf 3416479))) (node (node (lf 5704425491) (lf 105564055699520) (lf 5704425491) (lf 5704425491)) (node (lf 31339772813353) (lf 918828887084433452) (lf 31339772813353) (lf 31339772813353)) (node (lf 57731139051561) (lf 138005084799032) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424565) (lf 1107999869354557520) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 756683908678221840) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 1080962874132316212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194343) (lf 1044925280483049480) (lf 16175194343) (lf 16175194343)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 878297595452440606) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 783713202218582046) (lf 130304812884133) (lf 130304812884133)) (node (lf 131955422757008) (lf 138004547862536) (lf 131955422757008) (lf 131955422757008)) (node (lf 140204310323383) (lf 1044931880103510030) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 918828891648401540) (lf 878300895061114926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308953267) (lf 7527136365566029725736) (lf 16308953267) (lf 16308953267)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 140748494667812) (lf 3375377) (lf 3375377))) (node (node (lf 1269907) (lf 6443040803) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7527082325669036064814) (lf 1466539) (lf 1466539)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 1044943972181000248) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360903) (lf 783705505771405328) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 100062001283126) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913489) (lf 135251742343176) (lf 62129856913489) (lf 62129856913489)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 774711497837576227) (lf 2617368583) (lf 2617368583)) (node (lf 1360147563759845390) (lf 819742000042917918) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1827037) (lf 1130517865075179532) (lf 1827037) (lf 1827037)) (node (lf 25502318700) (lf 11811618836) (lf 25502318700) (lf 25502318700))) (node (node (lf 11745239183) (lf 1080959579020197934) (lf 11745239183) (lf 11745239183)) (node (lf 11363716796102272647188) (lf 92365419872296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 882802295128490022) (lf 3408159) (lf 3408159))) (node (node (lf 12886196368) (lf 131954482479188) (lf 12886196368) (lf 12886196368)) (node (lf 12819292319) (lf 864786791738638382) (lf 12819292319) (lf 12819292319)) (node (lf 7584194605) (lf 140754334580840) (lf 7584194605) (lf 7584194605)) (node (lf 3195211) (lf 1153035866970128452) (lf 3195211) (lf 3195211))) (node (node (lf 57728185999397) (lf 7527136352371890192400) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1080969471202066496) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 140751447654408) (lf 132507057856721) (lf 132507057856721)) (lf 3506557))) (node (node (node (lf 9740205152083120300038) (lf 92369916166184) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 132503030849709) (lf 918821191174160414) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338135) (lf 137999715434516) (lf 6510338135) (lf 6510338135)) (node (lf 17249067249) (lf 17181310998) (lf 17249067249) (lf 17249067249))) (node (node (lf 1225023080250851336) (lf 1144013272338382900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633258023) (lf 7084360466799689891884) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 130853696135278) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 9076861025044543668262) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414894044227608610) (lf 139651063988320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17248559293) (lf 1080959575597432878) (lf 17248559293) (lf 17248559293)) (node (lf 1080994218401956012) (lf 76969572139016) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359067) (lf 9076897092324469669996) (lf 3359067) (lf 3359067))) (node (node (lf 127555161366692) (lf 1080943082923016208) (lf 127555161366692) (lf 127555161366692)) (node (lf 16040730823) (lf 1080976068271849548) (lf 16040730823) (lf 16040730823)) (node (lf 7986896947) (lf 1153012773467504652) (lf 7986896947) (lf 7986896947)) (lf 774708755769425936)))) (node (node (node (node (lf 1335431) (lf 79171280199696) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 774706002158518302) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750363153) (lf 91269867290632) (lf 53331750363153) (lf 53331750363153)) (node (lf 65428660084791) (lf 6125057700878335901710) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5167751181) (lf 94563637493795) (lf 5167751181) (lf 5167751181)) (node (lf 8855301943827497320592) (lf 783718700582027304) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1990885) (lf 138004682096662) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 96768029556772) (lf 3547567) (lf 3547567))) (node (node (lf 10182981059645083369476) (lf 105558888177728) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937331240) (lf 918828887755554860) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 108807456308923179341512744) (lf 1130512371275055172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473719) (lf 140753059053672) (lf 3473719) (lf 3473719))) (node (node (lf 56628540203047) (lf 7084324422609508073488) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357547602052) (lf 7527136373262611120182) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194287) (lf 91263223513096) (lf 16175194287) (lf 16175194287)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 864780749256523806) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 9371729702649489375262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 133055068520594) (lf 17181138952) (lf 133055068520594) (lf 133055068520594)) (node (lf 2023669) (lf 1044913185855307790) (lf 2023669) (lf 2023669))) (node (node (lf 17043571204103) (lf 864786790262095907) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579237) (lf 8855301938875533361192) (lf 31339638579237) (lf 31339638579237)) (node (lf 7047258181) (lf 96768164585510) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7674737337554715590692) (lf 3277077) (lf 3277077))) (node (node (lf 19059081228) (lf 112163272949836) (lf 19059081228) (lf 19059081228)) (node (lf 2056363) (lf 8855247898978539700270) (lf 2056363) (lf 2056363)) (node (lf 13355938164705535279146) (lf 1130531063778312272) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3547567) (lf 140751447654456) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 6715425569931664982032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532530700077006856) (lf 918839882200711232) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1657386792662138960) (lf 114354578456584) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221903) (lf 864777995511398430) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810587) (lf 1130537656284774412) (lf 1810587) (lf 1810587)) (node (lf 25502318700) (lf 96768029392918) (lf 25502318700) (lf 25502318700))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 134153036538034) (lf 1080956277062549544) (lf 134153036538034) (lf 134153036538034)) (node (lf 16443547813) (lf 11812429880) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 140749300875302) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 13087014998) (lf 352291) (lf 352291)) (node (lf 17114325151) (lf 95663283568686) (lf 17114325151) (lf 17114325151)) (node (lf 7315497005) (lf 1108015261108060268) (lf 7315497005) (lf 7315497005)) (node (lf 3391821) (lf 8560226107782356140102) (lf 3391821) (lf 3391821))) (node (node (lf 10920940896786378440740) (lf 8855301925681393827856) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12249124497688531337228) (lf 1144019866924793920) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057660081) (lf 1108015258624950280) (lf 132507057660081) (lf 132507057660081)) (lf 3408255))) (node (node (node (lf 2885804043) (lf 92369916264488) (lf 2885804043) (lf 2885804043)) (node (lf 106114751783057) (lf 86867190644766) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376054815) (lf 138002668584980) (lf 6376054815) (lf 6376054815)) (node (lf 141304291786944) (lf 891820483057057814) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 14026940559) (lf 107214598209590) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 8855247897879028072492) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15638257831) (lf 135251742646390) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 107763951239224) (lf 3326251) (lf 3326251))) (node (node (lf 95119098552453) (lf 6420178585559972954128) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9372026949020989390894) (lf 581699) (lf 581699)) (node (lf 69826572574827) (lf 738668406630367240) (lf 69826572574827) (lf 69826572574827)) (lf 3318163)) (node (node (lf 7181033515) (lf 9372026932528314974224) (lf 7181033515) (lf 7181033515)) (node (lf 16040681615) (lf 9372026965513663807564) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 891789696731381772) (lf 16443662515) (lf 16443662515)) (lf 810737552788455440))))) (node (node (node (node (node (lf 90119) (lf 107212047974416) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 756691603649003550) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074081079438) (lf 139646433230932) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679221) (lf 1153035863212032012) (lf 7852679221) (lf 7852679221))) (node (node (lf 1155085) (lf 783720896249823267) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1080950779504410654) (lf 132503030833321) (lf 132503030833321)) (node (lf 193520556818512) (lf 138005219033108) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227907) (lf 1071965570347876374) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 107214598307894) (lf 14027202705) (lf 14027202705)) (node (lf 104465887019174) (lf 9371765739143089799212) (lf 104465887019174) (lf 104465887019174)) (node (lf 16577781927) (lf 138001997414456) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 135251742343224) (lf 3359023) (lf 3359023))) (node (node (lf 125906229502117) (lf 711647912404434960) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 864790090944610356) (lf 1663171) (lf 1663171)) (node (lf 69826438324271) (lf 140747017928712) (lf 69826438324271) (lf 69826438324271)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1144003925214478352) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226405969936) (lf 16844783624) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13798700558169410289718) (lf 792724803412082702) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 112711552868493) (lf 94568939520044) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405331) (lf 8855247895680004816936) (lf 3691405331) (lf 3691405331)) (node (lf 1892547) (lf 1130494776941264932) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 140749300858916) (lf 3293449) (lf 3293449))) (node (node (lf 47832447049751) (lf 1080969471201902627) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 94564443144236) (lf 1548459) (lf 1548459)) (node (lf 15638257833) (lf 1130534361507938372) (lf 15638257833) (lf 15638257833)) (node (lf 3391803) (lf 1108016362028974190) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952352403462) (lf 774698307187736592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 9371810780636921724982) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773452463) (lf 140748628738056) (lf 140203773452463) (lf 140203773452463)) (lf 3244397))) (node (node (node (lf 107763146522757) (lf 107212987596830) (lf 107763146522757) (lf 107763146522757)) (node (lf 25841409253391) (lf 810734800117071902) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 1153049057485979662) (lf 2105589) (lf 2105589))) (node (node (lf 9961376916589078724614) (lf 107214061338670) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 92365419773992) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8707908128071660404772) (lf 3375389) (lf 3375389))) (node (node (lf 12819095695) (lf 1080976073842098252) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 819750795330633774) (lf 12685058221) (lf 12685058221)) (node (lf 7584194667) (lf 1130538760359821392) (lf 7584194667) (lf 7584194667)) (node (lf 3342661) (lf 140753326932024) (lf 3342661) (lf 3342661))) (node (node (lf 31338833174565) (lf 7084369458605781860368) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 918839882737614912) (lf 13758980235) (lf 13758980235)) (node (lf 141303419363561) (lf 936856480001851400) (lf 141303419363561) (lf 141303419363561)) (lf 3187075))) (node (node (node (lf 40133315338247) (lf 864783491928686632) (lf 40133315338247) (lf 40133315338247)) (node (lf 8781442908838841073806) (lf 918821190503039006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056403) (lf 96767426281486) (lf 2056403) (lf 2056403)) (node (lf 210015244632158) (lf 891803990382395414) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1187857) (lf 98966985949236) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 6715398563727063498796) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274567) (lf 138001998282822) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 1098969576328593446) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 139646433148995) (lf 1466531) (lf 1466531)) (node (lf 2621505) (lf 918829987938271278) (lf 2621505) (lf 2621505)) (node (lf 132507057823949) (lf 1130538762373087342) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244369) (lf 1153049061915164752) (lf 3244369) (lf 3244369))) (node (node (lf 128104984289447) (lf 8855355968876922372112) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132676) (lf 1080976068271767624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818464107210014928) (lf 792711609138135052) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 10939433027)))) (node (node (node (node (lf 1106053) (lf 89619862028304) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 756691605259616286) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1144046255204073568) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 738668406630432782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1140957189) (lf 810742501865848876) (lf 1140957189) (lf 1140957189)) (node (lf 106114751733905) (lf 9372026940224896368670) (lf 106114751733905) (lf 106114751733905)) (node (lf 23623114832) (lf 16845766678) (lf 23623114832) (lf 23623114832)) (node (lf 3318163) (lf 1108015258624950294) (lf 3318163) (lf 3318163))) (node (node (lf 3422740499) (lf 918839882200645667) (lf 3422740499) (lf 3422740499)) (node (lf 135252682399910) (lf 864785692898099244) (lf 135252682399910) (lf 135252682399910)) (node (lf 62129454243913) (lf 129752774836280) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277107) (lf 140750643134532) (lf 3277107) (lf 3277107))) (node (node (lf 8412526037914533249156) (lf 7527028265980833103888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336097181701) (lf 918833286473154612) (lf 42336097181701) (lf 42336097181701)) (node (lf 16175194347) (lf 96768029392904) (lf 16175194347) (lf 16175194347)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 774708756708950046) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 7084333437505344225310) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432081) (lf 127553751547912) (lf 14027432081) (lf 14027432081)) (node (lf 17114783927) (lf 1153012773601722382) (lf 17114783927) (lf 17114783927))) (node (node (lf 7527046280383705464964) (lf 1144008874291871788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 819747496795750440) (lf 12148170899) (lf 12148170899)) (node (lf 1925283) (lf 137999715598372) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1062939679261130788) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 112163272884296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 1144008871808598060) (lf 1564843) (lf 1564843)) (node (lf 16175145129) (lf 1130517868967493702) (lf 16175145129) (lf 16175145129)) (node (lf 3350935) (lf 1044942872669356088) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 7084333429808762830864) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 1144014369366540342) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974385) (lf 114361021104136) (lf 1974385) (lf 1974385)) (lf 3309935))) (node (node (node (lf 2617319431) (lf 107212987695134) (lf 2617319431) (lf 2617319431)) (node (lf 1360112928808026126) (lf 7084369466302363254814) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12618104422856248672278) (lf 137998104985612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089211) (lf 96768029392916) (lf 2089211) (lf 2089211))) (node (node (lf 96216999387271) (lf 95668451147822) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363446580124630417428) (lf 918826689403387944) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 1153052357497307172) (lf 3490077) (lf 3490077))) (node (node (lf 1581215) (lf 10939531348) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 9371765740242601426990) (lf 12953575583) (lf 12953575583)) (node (lf 7584194661) (lf 1130534363923857512) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511))) (node (node (lf 57728185999399) (lf 8855256889685120040976) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 1044943972181000200) (lf 141303419363505) (lf 141303419363505)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 918826688060915747) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524526761) (lf 1080950779504295966) (lf 97318524526761) (lf 97318524526761)) (node (lf 9224371956932425629850) (lf 1130533258372415502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 108863462883350) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 44531361882121) (lf 107214464090164) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 783720899605282860) (lf 65424767508519) (lf 65424767508519)) (node (lf 7449927719) (lf 138004279984232) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 1153035864956862502) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 139646433230883) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559295) (lf 1080959575597416494) (lf 17248559295) (lf 17248559295)) (node (lf 1080994218402152652) (lf 140754334695542) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3539285) (lf 1153056760107286632) (lf 3539285) (lf 3539285))) (node (node (lf 1044931881915957412) (lf 1080943082922999824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 139646433230920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464106941382832) (lf 1153011673955860492) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 756694357259911184)))) (node (node (node (node (lf 1597573) (lf 107212048089104) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 6641602572536254922782) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395921) (lf 16844505096) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 936826793187524622) (lf 2023543) (lf 2023543))) (node (node (lf 3020005381) (lf 864785697394393132) (lf 3020005381) (lf 3020005381)) (node (lf 7084346957107568115856) (lf 783718698971414568) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 106994141370981130044981282) (lf 138004279394326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 3556941829) (lf 107215269298240) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558569) (lf 94563771940908) (lf 35737953558569) (lf 35737953558569)) (node (lf 62129453998121) (lf 138005219033144) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506485) (lf 140751448440912) (lf 3506485) (lf 3506485))) (node (node (lf 56628003282983) (lf 6420241635954756255760) (lf 56628003282983) (lf 56628003282983)) (node (lf 125358017388738) (lf 1144013269855027252) (lf 125358017388738) (lf 125358017388738)) (node (lf 132507192058031) (lf 1062939679260966920) (lf 132507192058031) (lf 132507192058031)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 783713202352799774) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 138004682096648) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280365750) (lf 140749300678670) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 864783493069537320) (lf 16308920467) (lf 16308920467)) (node (lf 1876069) (lf 1130537657895387172) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7674728330355460833316) (lf 3408145) (lf 3408145))) (node (node (lf 1269899) (lf 13087014984) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 810743596075876398) (lf 1466523) (lf 1466523)) (node (lf 7315742795) (lf 1130534361642156102) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 140750776483896) (lf 3473729) (lf 3473729))) (node (node (lf 127005875364007) (lf 783705506442493968) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1080963973643943990) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722695761) (lf 17181310984) (lf 62129722695761) (lf 62129722695761)) (lf 3457393))) (node (node (node (lf 4764852231) (lf 774711505823563816) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 8855256897381701435422) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 25502318700) (lf 17181310996) (lf 25502318700) (lf 25502318700))) (node (node (lf 96217938911371) (lf 1144009973803499566) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 1080956277062533160) (lf 134702322573477) (lf 134702322573477)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 936845490657034278) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 139651063988308) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 864786792409727022) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 1071986464089030764) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 1153049061109858372) (lf 3244363) (lf 3244363))) (node (node (lf 57727112224777) (lf 864770298930003984) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1144019866924777536) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057856689) (lf 1062977062656868360) (lf 132507057856689) (lf 132507057856689)) (lf 3539325))) (node (node (node (lf 9740205152083120300036) (lf 107213658685480) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 106114751783081) (lf 918821191845249054) (lf 106114751783081) (lf 106114751783081)) (node (lf 8523620447) (lf 137999849668628) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 108856349229078) (lf 17249067201) (lf 17249067201))) (node (node (lf 9731956877) (lf 864791194952532022) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 7527082324569524437036) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040927463) (lf 138004682637422) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 1153051258119880742) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 1144046257687216240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559281) (lf 1144009971320143918) (lf 17248559281) (lf 17248559281)) (node (lf 1067481769849749676) (lf 1044912086343319560) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3391835) (lf 1153055660864077932) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 1143993478645727248) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 1144026463994560588) (lf 14027382927) (lf 14027382927)) (node (lf 7718199347) (lf 96766418944012) (lf 7718199347) (lf 7718199347)) (lf 878296495001272336)))) (node (node (node (node (lf 1597575) (lf 107212048171024) (lf 1597575) (lf 1597575)) (node (lf 1351139264859242508) (lf 7527046288075924013086) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 62127843385361) (lf 137999849668616) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826975162455) (lf 792723703900438542) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 81000834017446539126980612) (lf 94568939421740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497287824) (lf 6715425583125804515368) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1876163) (lf 138005084798998) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 882802294994272292) (lf 3383707) (lf 3383707))) (node (node (lf 30238650327059) (lf 105559559241763) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 918828888426643500) (lf 417835) (lf 417835)) (node (lf 13282128667113555558440) (lf 1130517868833275972) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178809) (lf 1071986465498316908) (lf 3178809) (lf 3178809))) (node (node (lf 56628003266567) (lf 774698305577123856) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 891803990382395400) (lf 17114718443) (lf 17114718443)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 107212987498526) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 7084360459103108497438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 64327135158293) (lf 17181925384) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001705) (lf 1062927584633225230) (lf 17249001705) (lf 17249001705))) (node (node (lf 25839664226311) (lf 864786796906020910) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339638579221) (lf 9371810772940340330536) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047258149) (lf 138000521805862) (lf 7047258149) (lf 7047258149)) (node (lf 3162391) (lf 8560226089090658467876) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 112155958018083) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 9371756733043346669614) (lf 2056347) (lf 2056347)) (node (lf 16040960235) (lf 1062963871671484496) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 1062977062656868408) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181279307) (lf 105558754000960) (lf 7181279307) (lf 7181279307)) (node (lf 1657386792527921232) (lf 127550328602632) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 810740296400142376) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 864777995645616158) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827027) (lf 140747891376140) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 90163711868950) (lf 2089087) (lf 2089087))) (node (node (lf 10671480967) (lf 878307492533633076) (lf 10671480967) (lf 10671480967)) (node (lf 134152566751396) (lf 1080956277062631464) (lf 134152566751396) (lf 134152566751396)) (node (lf 15369543845) (lf 16845766712) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 882796790993584166) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 131948912230435) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 95663954657326) (lf 1581121) (lf 1581121)) (node (lf 110016382146554406048989228) (lf 1130538762238869612) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457357) (lf 1153035867104346182) (lf 3457357) (lf 3457357))) (node (node (lf 10920940888539839889416) (lf 9371810759746200797200) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130306155323589) (lf 1080969471202164800) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419314385) (lf 140753326931976) (lf 141303419314385) (lf 141303419314385)) (lf 3441023))) (node (node (node (lf 5033287691) (lf 107213658783784) (lf 5033287691) (lf 5033287691)) (node (lf 132504104607919) (lf 86867861733406) (lf 132504104607919) (lf 132504104607919)) (node (lf 8523603999) (lf 138004279394324) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 140750642249750) (lf 3162371) (lf 3162371))) (node (node (lf 114910844559503) (lf 107214598225974) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512781245968695318) (lf 9371756731943835041836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16577847527) (lf 138005219508342) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 108863462883384) (lf 3375405) (lf 3375405))) (node (node (lf 125905692598437) (lf 6641539514444890226704) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 819754094670823476) (lf 614467) (lf 614467)) (node (lf 62129856929839) (lf 747675606019325960) (lf 62129856929839) (lf 62129856929839)) (lf 3375457)) (node (node (lf 90068884478223274941366282) (lf 6346436652957855711262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040648847) (lf 6443155540) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 1044912086343680012) (lf 16577880275) (lf 16577880275)) (lf 878300893047848976))))) (node (node (node (node (node (lf 286727) (lf 918813493921341456) (lf 286727) (lf 286727)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159822) (lf 131948912312406) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7852564565) (lf 9076861010750892507148) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140957195) (lf 783720904101576748) (lf 1140957195) (lf 1140957195)) (node (lf 106114751766673) (lf 1144001175227121694) (lf 106114751766673) (lf 106114751766673)) (node (lf 193520556818512) (lf 17181925396) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260675) (lf 140750776483862) (lf 3260675) (lf 3260675))) (node (node (lf 936845489248256140) (lf 1080963977066709046) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1107989974220161190) (lf 7527136367765052981292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15503777959) (lf 138002668585016) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 17181311032) (lf 3408175) (lf 3408175))) (node (node (lf 6641602578041397330052) (lf 8855148803294062952464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8855301945472603127860) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 91262015422472) (lf 69826438291503) (lf 69826438291503)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 756694358199435294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 9371720695450234617886) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473473078755344) (lf 138001863180296) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17114783987) (lf 747675607227482126) (lf 17114783987) (lf 17114783987))) (node (node (lf 112711552835717) (lf 94564442988588) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 9371756729744811786280) (lf 7717969971) (lf 7717969971)) (node (lf 1892515) (lf 96768030367780) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 891802890870915108) (lf 3326217) (lf 3326217))) (node (node (lf 47832446984199) (lf 1080969474624847936) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548443) (lf 1080958476085805100) (lf 1548443) (lf 1548443)) (node (lf 16175145189) (lf 1130537660042870852) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 140753461706862) (lf 3473723) (lf 3473723))) (node (node (lf 100617059377319) (lf 8855211853688846254096) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 100061330079798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 11811618824) (lf 16040911023) (lf 16040911023)) (lf 3342701))) (node (node (node (lf 1105927) (lf 86867190505502) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 810734800788160542) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 96767426265100) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007273) (lf 9076861011850404134926) (lf 2007273) (lf 2007273))) (node (node (lf 9961448974183116652550) (lf 95663283355683) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 1080956277062434856) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852564517) (lf 1130517866820010022) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 1153049058962374692) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 1144026468625399884) (lf 14966841503) (lf 14966841503)) (node (lf 105565801316524) (lf 819750795464851502) (lf 105565801316524) (lf 105565801316524)) (node (lf 62129722712141) (lf 140754334384208) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162439) (lf 140753461166136) (lf 3162439) (lf 3162439))) (node (node (lf 22542605918217) (lf 819734302656217104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 918839882871832640) (lf 1925323) (lf 1925323)) (node (lf 132507192074449) (lf 1044942872669356040) (lf 132507192074449) (lf 132507192074449)) (lf 3219847))) (node (node (node (lf 40133315338245) (lf 92363808899107) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959783715651726) (lf 86867056328734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 936839987327189014) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9346855575561) (lf 98962489376803) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 7084333445201925619756) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047274535) (lf 114361021718608) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 140748628885542) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 131948912312355) (lf 1351717) (lf 1351717)) (node (lf 21475369016) (lf 8855355985369596788782) (lf 21475369016) (lf 21475369016)) (node (lf 132507057823917) (lf 140754334629998) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375445) (lf 9076861048134287851600) (lf 3375445) (lf 3375445))) (node (node (lf 128104984289445) (lf 9371864802941729341456) (lf 128104984289445) (lf 128104984289445)) (node (lf 8117504253868195217548) (lf 6443139144) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014896) (lf 639588116658765836) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 131954482479139)))) (node (node (node (node (lf 1138821) (lf 107212048072720) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 8855193846986918133790) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 137998104625160) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662517) (lf 747675606019391502) (lf 16443662517) (lf 16443662517))) (node (node (lf 3020038157) (lf 878300894926897196) (lf 3020038157) (lf 3020038157)) (node (lf 132504104607913) (lf 774711499716657192) (lf 132504104607913) (lf 132504104607913)) (node (lf 843877) (lf 16844783638) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 792724804888477732) (lf 3326211) (lf 3326211))) (node (node (lf 115460667555987) (lf 918839888039215168) (lf 115460667555987) (lf 115460667555987)) (node (lf 1107989974220161190) (lf 8855301941074556616748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 62129454243881) (lf 138004547862584) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326259) (lf 1044943977013116998) (lf 3326259) (lf 3326259))) (node (node (lf 8412526040113556504708) (lf 756683907872915472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 98962489638964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192090799) (lf 90163711868936) (lf 132507192090799) (lf 132507192090799)) (lf 3260771))) (node (node (node (lf 2483101701) (lf 878296495940796446) (lf 2483101701) (lf 2483101701)) (node (lf 130304812916909) (lf 783713201413275678) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174948497) (lf 138004279394312) (lf 16174948497) (lf 16174948497)) (node (lf 16577781943) (lf 96766553161742) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891648401546) (lf 1144021519279570988) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 819747496929968168) (lf 16308936883) (lf 16308936883)) (node (lf 1990851) (lf 1044925283906158628) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 1098968476816965668) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044239291965446) (lf 13086916680) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 6715425586424339398702) (lf 1564827) (lf 1564827)) (node (lf 1080992019110461608) (lf 1130531063107223622) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 1098986069003108408) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 7527055287578597376016) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 918834385984782390) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946281) (lf 127555160834056) (lf 62129856946281) (lf 62129856946281)) (lf 3342703))) (node (node (node (lf 4764803079) (lf 1080953531370700830) (lf 4764803079) (lf 4764803079)) (node (lf 1360147563759878182) (lf 7527091324072197799966) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 778315) (lf 1130511268005314572) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 936838887815544852) (lf 2056435) (lf 2056435))) (node (node (lf 9731956871) (lf 95663954616366) (lf 9731956871) (lf 9731956871)) (node (lf 11363716797751741530148) (lf 8855355982071061905448) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 1153056755543883812) (lf 3522845) (lf 3522845))) (node (node (lf 12953313425) (lf 6443139139) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 7527136368864564609070) (lf 17114341567) (lf 17114341567)) (node (lf 62129722662957) (lf 1130537662458789992) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342663) (lf 1153030369411907652) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 9371765723749927010320) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 105558888316992) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191877809) (lf 140750776483848) (lf 132507191877809) (lf 132507191877809)) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 918826693899681832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 1144001175227007006) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810636) (lf 140747891392526) (lf 1810636) (lf 1810636)) (node (lf 9445881521099197104318) (lf 114361021104150) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1224988445433233416) (lf 1080962877555081268) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 8855220876281263800364) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986798663) (lf 129754184507500) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 8707908129171172032550) (lf 3326247) (lf 3326247))) (node (node (lf 55528894308389) (lf 139648916504672) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559217) (lf 1144009971320127534) (lf 12953559217) (lf 12953559217)) (node (lf 1080994218402152620) (lf 747674506507681800) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424599) (lf 9076870070726705397868) (lf 3424599) (lf 3424599))) (node (node (lf 127554691580068) (lf 1143993478645710864) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898083468) (lf 112156629172300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818463007429755056) (lf 792724803277864972) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 878294295977984016)))) (node (node (node (node (lf 1138823) (lf 79171279937552) (lf 1138823) (lf 1138823)) (node (lf 1351139264859291684) (lf 6715389548831227346974) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 62127843418129) (lf 90170355646472) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826975260759) (lf 1044913185855029262) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5167489029) (lf 918828892922937388) (lf 5167489029) (lf 5167489029)) (node (lf 8855301943827497320616) (lf 783718699776720936) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1892581) (lf 129752774836246) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023))) (node (node (lf 5704425477) (lf 105558888153123) (lf 5704425477) (lf 5704425477)) (node (lf 35737953542185) (lf 94564443029548) (lf 35737953542185) (lf 35737953542185)) (node (lf 13282160193960349040712) (lf 17181139000) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 1071984266475061352) (lf 3359031) (lf 3359031))) (node (node (lf 30239321546759) (lf 6641602564839673528336) (lf 30239321546759) (lf 30239321546759)) (node (lf 112163408068740) (lf 1080962874132398132) (lf 112163408068740) (lf 112163408068740)) (node (lf 17114734831) (lf 140748494503944) (lf 17114734831) (lf 17114734831)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 878300893987373086) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 783713203023888414) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7718232147) (lf 138005084798984) (lf 7718232147) (lf 7718232147)) (node (lf 17249001717) (lf 882783596854050830) (lf 17249001717) (lf 17249001717))) (node (node (lf 17043571204107) (lf 819750794189783086) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 864783493203755048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7315726437) (lf 140748495478820) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 8560172045895129923620) (lf 3457297) (lf 3457297))) (node (node (lf 2326548) (lf 131954482479176) (lf 2326548) (lf 2326548)) (node (lf 2056371) (lf 810743596210094126) (lf 2056371) (lf 2056371)) (node (lf 7315742763) (lf 1130538759688732742) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1044949469739221048) (lf 3506497) (lf 3506497))) (node (node (lf 127005875298439) (lf 8855220860888101011472) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 1080963973644025910) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662171752) (lf 107756703383560) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 783718705078321192) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 864777994706092062) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635)) (node (lf 3113076) (lf 1108015258624950292) (lf 3113076) (lf 3113076))) (node (node (lf 10671480971) (lf 819754099167117364) (lf 10671480971) (lf 10671480971)) (node (lf 103366241173668) (lf 1144006672785244200) (lf 103366241173668) (lf 103366241173668)) (node (lf 15906676901) (lf 140748629696550) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 1044931881714122790) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 10939531350) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8855301942174068244526) (lf 12819226783) (lf 12819226783)) (node (lf 7315693645) (lf 1130534364192292972) (lf 7315693645) (lf 7315693645)) (node (lf 3293515) (lf 9076861041537218084932) (lf 3293515) (lf 3293515))) (node (node (lf 57728185999369) (lf 864770299064221712) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 105559559422016) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347153) (lf 1099005860212703240) (lf 141303419347153) (lf 141303419347153)) (lf 3359103))) (node (node (node (lf 1006739467) (lf 92369916182568) (lf 1006739467) (lf 1006739467)) (node (lf 97318524493969) (lf 8855355976573503766558) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510338079) (lf 11812429844) (lf 6510338079) (lf 6510338079)) (node (lf 141304358904001) (lf 114354578456598) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 97316511015053) (lf 107214598111286) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 810742496564248620) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577798375) (lf 134152231018612) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1153052357631524902) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414891845003001860) (lf 1144046259834699888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151792) (lf 1080959575597514798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1080994217999302828) (lf 1107962482066030600) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3490139) (lf 1153056760375722092) (lf 3490139) (lf 3490139))) (node (node (lf 3154485291) (lf 1080943082923098128) (lf 3154485291) (lf 3154485291)) (node (lf 14966988943) (lf 1080976068271931468) (lf 14966988943) (lf 14966988943)) (node (lf 13651122103080490516530) (lf 936845488912203788) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 783705503086960656)))) (node (node (node (node (lf 1204363) (lf 1080953530431176720) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 774706002963824670) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 11812429832) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826975162423) (lf 738668407972724750) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95117487743115) (lf 107213927120940) (lf 95117487743115) (lf 95117487743115)) (node (lf 8855301943827363070096) (lf 7084360464600666636328) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1876131) (lf 138005219033110) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 891809494249029668) (lf 3178761) (lf 3178761))) (node (node (lf 47830836371475) (lf 105564055797824) (lf 47830836371475) (lf 47830836371475)) (node (lf 21072592938) (lf 94564443127852) (lf 21072592938) (lf 21072592938)) (node (lf 13282160193960348811304) (lf 1130531062973005892) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211577) (lf 1108015262517346412) (lf 3211577) (lf 3211577))) (node (node (lf 88858040197222780681601030) (lf 7527046280379342618640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 864791189785149494) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 140203773485231) (lf 936839987327189000) (lf 140203773485231) (lf 140203773485231)) (lf 3342697))) (node (node (node (lf 11074117765) (lf 918841536971112478) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 810734799177547806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 1130481581190922252) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105591) (lf 140747018272782) (lf 2105591) (lf 2105591))) (node (node (lf 25840603766799) (lf 918829992434565166) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 918826688061177896) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852630117) (lf 91269867438118) (lf 7852630117) (lf 7852630117)) (node (lf 3211543) (lf 9002947946860493013028) (lf 3211543) (lf 3211543))) (node (node (lf 157232243326990) (lf 112161125564492) (lf 157232243326990) (lf 157232243326990)) (node (lf 9224227824150015983770) (lf 7084369475098456277038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906726091) (lf 1130533262801600592) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 1099005860212703288) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 810727103535677456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328511995280900106) (lf 105558888218688) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192107241) (lf 129749620293640) (lf 132507192107241) (lf 132507192107241)) (lf 3277175))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 864777996316704798) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 140754333827084) (lf 1827019) (lf 1827019)) (node (lf 1720444884563640414) (lf 891802890870751254) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11745222791) (lf 107214463893556) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574692) (lf 1144006672785342504) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892455) (lf 107763951951940) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 936839987327336486) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 131948912230467) (lf 1351843) (lf 1351843)) (node (lf 21475369016) (lf 1144009971320029230) (lf 21475369016) (lf 21475369016)) (node (lf 132507057873101) (lf 140753327317100) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490125) (lf 9076861042636729712710) (lf 3490125) (lf 3490125))) (node (node (lf 10920940896786378424328) (lf 79171280240656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912724033677) (lf 1144019866924875840) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314353) (lf 140753461166088) (lf 141303419314353) (lf 141303419314353)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 1080956280485314600) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849681) (lf 1080950779504394270) (lf 132503030849681) (lf 132503030849681)) (node (lf 2089183) (lf 129752774836244) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 936857579513495574) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 100062001020963) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 7084369473998944649260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16040911047) (lf 17181311131) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 114361021104184) (lf 3391789) (lf 3391789))) (node (node (lf 99517145063557) (lf 6715326490739862650896) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 69826572574823) (lf 96766552817672) (lf 69826572574823) (lf 69826572574823)) (lf 3408225)) (node (node (lf 11745468587) (lf 6420223629252828135454) (lf 11745468587) (lf 11745468587)) (node (lf 16040845455) (lf 131948912230484) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 140746884055052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819744752043212816))))))
set_option maxRecDepth 524288 in
private def p32916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7e1bd839ea0cf17e426c84b2a0cb0e047d54003809604b40018070a0c700c4038506185ee41623cfc72d0f3e14623a5c6c10e950e8e277844b0745417e821804f0f3a01c4186c77b0d490c2e185832b061900e60ab8038a0b3056482c505d82b20bb40e681a3202a147a358c7bd0d61416e0ac81cb0342406c038505989ce015c0d1505782b2042417581a320ab04b437586c18f561b02170c17f05bb0b8419182dca0a711d433190519f2605027f0c0611fc1413e23f85970cd13f9e1ac8fe6a09b18b4390504b82be00fc0c3457788ee3a1a2b9c3c1080512662bb84990ae541260498e850ab6411e10c90458fa21c063db8700a087139428e504189ba063a81fc07f015140f61a88304a077125c24c85aaa07313541f185769f473e8c12850378e5a1e7a81ac7c50e8e0e820bac157006a084c0ba40ad80fe02b23e5c31f0f961f220e0c1610a0a070273fc34b1cfd40ce3f1872b863e1cec39550318fba1c663e18718a05f08e41208201015540b603f80aaa05704d40555013809e404a814c2ed0345409e00d84b2a04b13cc1d0c37b0741408e1bd805b07454086155833ea03f058428084b2a03b068c80dcfa70d3d406603786df8dbe405e3e386a0a02b3e9c3ca47619ffe1d82809c37b074201bc808c7470f8a1a7a807c3b9075a30a2806cd13058a320a3b5c7cf0f861daa2fec4b30c9e17f423647cb8fb21c8a349c7cb0d26402e3bf8488a0130de41c74fff8f8a1d1a745c15702e93a261bc84bb07660e3a38ec6ad0dc100e616284bd007205da373c3190dce1f1438e40b389060d6c33740af815e003c0594e879d021222742c55b0cb13a0e2458e8186ca1e0c3c287369cff07fc13782669cef15442dc4695869e19ba226c44d0d2a1b5273ac3c70ca211fc2ce866f065a1502737c6a10d07002c34186809cdb1934313866d08ba17fa733c48b1cbf1994725c7d70ef938561ac86709c27133c1ca4e0f89a2078c2974689897a05d2004c0ed0096013c0248e0f1cfe384c00483f91d0900260258e0f009e011c0268e651cda0124709825504ba3a0427080ed1cfe039400486891d0d1c861aa866a8d130dd42f1829c8013012c707804f008e01347328e6d0092384c12a825d1d0203b473f800900c6019407280070002078472f8e75097a14743cb879b0d061a2436f872102ea0c6c105821306ba0a6c2ed8e829c1f03b403180650096013402480471c1e39bc70a8e671ffe0584283825d037a07847308e4b07fa3a2a725ce8909c212f473b8007000214743cb86830dbe05dc1628e4aa00f0e0c1d2425d82c213ec0f281bc8103020412e80e2a00b0acc19f500185560c1a73dce0d0e3d3866105829a8ce3193433847bb8f561c82004c2e301da018c032804b009a013c0248047000e00040048e191cfe384c73d8e6d1cca09540b081c10372125c25084df09f607847408e5f097a14743cb86830dbe05d410582130f763a0a70cc2e30096013402480471c1e39bc7338fff1fc9383e025804d0092383c1c180471c2f141c1d24e118702057c02180268f770f742ed85708d1b1a343dd46e589ba010c1cc40098dca0b8c076804b009a013c02380091cfe3f9473340098dca0b8c03180650096013402780471c2239b47328161038206e428084fb03c23a1474080091cbd384617186e50096013402480471fca383e1fa8e0e9c1b1f1c36f46e585c603b40318065009601340278049008e38447ff900107ea0fcc7078e1902c2141c0df81e503c2385c706800989c212ec003800100121474049879f02ea1a4634886e4810704d4041500381ca054a708c0ed0096013c0248e10a003384c12a8e649fff385412a8e669ff305ec0134fed87ea3fe2368cfed0da13ff62bc82668d3b1b4434e8ffb8efa122a708ce6f1cda0fd47084ff987e6099a7fbc64d0382140428286709feb05840e04ff38d261f2c32b4ff18efe12327f7c5a901c2099a7f6c7d90ef93fae67383f519c53fa60ff82668ee31dc42454fe78c9a11fc2d4866e9fcb058428381c08d5b1ef4356400989c2002235dc7ab0d751e963de87a49fc71f1c39f4fe18a0e06fa7efc6c70efd1bfe3e686fe8ee33e743bf476f8f0a1dc234ac6950edd3f7613a83769fb71d0c3bd86e29fb30d0c7e5466b8c9a19aa004c009000212ec1c7851d1f1b1cfc3e387968f4712547c687a29faf14f42b74fd58e261f0c3e74fd383fe098a7e8c6990fa51ed604285431f951a5e34b87b49f9f1f5c3e44fcd82c6059419f4fcb83fe08f27e4c32504c53f1e34b86b701e13f1639886c78f9a1b1a37acfb306c119fe33f86f503f93f0e0bc8345046d1c463e687109f830e141c3846c9f7f10d42264fbd814e060c11f4f9f9f3e16f27ddc55304313ee62a986589f6f0aac7dac1ff068a0cfa7d9cf9d0e613ec611e8faf82f20a727d6c2a305f93eae26c839a9f531b747d3c7c50dcd3e963f1873986c21a6e34d87388f1319fc3c484949f4719943ef87098f6e1c22382c7d90e093e860bf81ee8b7316e432c8f9f8f663e763e687ca9f370d947ccc1431f2f1cbc7cac7d90da13e4e3f086d98f0a1b623ebc7d90fad3e4619183069f1f0d1411c4f8d8f8a1e227c5c3651f131f5c3ec872e9f0f0d947c2c08f0d9b1cdc09c86998d321b327c1c08f1f0304e40788f7f8d8e1f3435a4f7d88ee05027bdc3c70801) (ReplayFast.packedGroup 6 0x3dda865c2290151115e1ef843287df139c0e781a087d30fa422b83eea19315a42f450a1897642843ec50c78a420f04229840084bf097c2808ff48f87097c3e14ff79fee1f62862c353061104a60848128a1870dd40a950c18efa122285fc34906ed42f6380870ca1771224394877ea1730aac16b50b78a0a06f285ac7db0cc942ce10384b2a0df139425d906ea16312040a450af87a23a2284ec3c107c942563638136a12712dc2da8516a123015c7544ebf89763afa840c11f0d051da61d085b30ed141fe25c851c8fb300dc3ec44c586ee0c8c1824391898a0e4283dc48106a60522833c7bb0015417e01986b18d62031a82ec2eb0e991ac635886848a430f041f3451f8a42123c28f505b8f2a145a82cc4d51d25415e2418148a0ab1b04005501d87a640227fbcf8d1f213eb67c884bb00761e5c7f183909f2312ec28d44298ec210a23a6ce130e9a410270bcf9106ed1f661e98e888f9b14ac32086470bfe12ca3e3cf9d1f711f1612b87c38a0206f23dbc4530f6d1aee35d800a8f7f141c80347bd89f2401a3dcc0c10d051ede22b84028f57139c82e47a1809a416a3c9c3b120bd1e460e5901c8f1f139c70b478d809a42723c2c05b20a91e0e0b08ff684830e04120477b85da424a3bcc38120cd0e8e1bd83a28eef016c84a468982ae1a220b9c15702e505c60ab817082ef055c0bb439386f20e4a39dc3111f5906960ac81a4833f05640cf41a182b2068236dc73b0db51b3e39d86ce8d731cec35c47538f0a1d4a3afc7850f051cb63c2875e85531cb415446878e5a1a1a347c72d0d1d1a9e39686a68e1f1dec387468b8ef61a2a3aec7b70eb91d463db87508de71edc37946b78f6e1ada389c7c30e251ca63e687288df71f3437d475b8f9a1d6a29dc7d90a751d563ec87548e2f1f6438b46f98f561be23bac7ab0f7d1c9e3de87268def1ef437b47658f7a1d92392c7c70e491aae3e386aa8cfb1f1433e45f78f7217da29dc7a10a7512563c984948ee71e4424a47598f1e12523abc78d092911463bc84508eab1dcc22847538eee1142394c77508a10efe3ac83be8e4f1d541df47258ea60efa387c757077d0c7e394831e8e1b1c9c18f46fb8e4a0c7a154c70f05511be638682a883fb1be40fe46f78dee07f2343c6fb03f9002e343800a8d0b1a14005467d8cfa002a345c68b00151a3e347800aa09f12a42b744eb80aa13aa820c05b2101130e0af904082eb130c0ba50258c9a413a709c05b204900e60e980388d2b193434a4e0f8702384a337c4fb1c1d020602e8080821f04cc08745ff8c9e17fa104c163041119a632686688cdb193433645418c9a19ba0dec161037906ee0b081ba831f057c0c7418d82be06320c4c15f0311062e0af818a837305840dc439787020e5a21dc6510a810ade0b282b6870f0e1c21d418782be061a0a4c13102910e661c08398872b0e041ca4e1588fe38527f2c05d20fd02ce32680b29b2301847f246e587021b92120c3df0731068e27381591b22068a11dc23b064a090280ac457080d3ede2cd85e89d8316bc28b4ebf89c636448304ebd8a7a15b275dc4d520f53ad61a88fb68ddf1cb43774ea9839a4242749c3c107d5398680a851a9c9f13f429e84b28f17073482c46c38c4a1e2c3614e17839a01cc6c8d0150a391da6835851a874b3af46c883a503ae3aa2352c243018d102624083c108010e966c88e170d4a3af46c883b11d763aa472783b71d6a398475f83810a160e9426f85030a0e3b041858e9303de0bbc2049057088e11245588aad090e11043bf87cd0ed142b607c80e2a15704f40a947c19f8a0d7a1c8c37907211a963528e171b211a9675486a50f823642352cd910d4a385e0258e608e9f05640d146a58d4a1dec376874f07063af473090911d26018470b509182b2139c848508b870601841d2474f9d763644027874f0e5a1a9c84550a981ce01ba3a7c74f1d7a429e27283a0a14b00b403850a381b2009a75fcebd00c23eac74990591d7d0e3e1bc84bb071d41b6272906ca1433e3482150378d4e40dc28d4e158b523852761c05720ad3af67618ebca127072c02684f12125399e23a8e66a13f0d24184440985924272202c40508be1022306c4c5087e183284ec1cb05da1b9c039509b818e1abe3e286aea0ab0bdc225905521011c8e3ec8723063d42661a282dea12f02fc809509585d642027f0c1611fc1424e03985f10c4a1e2c3774749868608da1cdc38107351cfe39f87c700b61d2235ec7c50d79424617581a2a0f70e0483d508f84861622846c3c1080d01ce0ac8072a117013c3e050898a661572340c7c70d02021c0055087821204b283fc25504b941d625284a7004d1d3683a874ca0f701041f183988e8f409483d8746a0530e0c27b83a48f8341fc03844eb89d60e82181c62709650c061808303067d1e2e39687c08e871f1c3c58494837f05840df468d8d1a1d0a761c6491d851d263a4902480eb0564026807389e240a2000c073000201d2842c6c70da5420e103833ea02f405c39f508182b213cc0d1507f805a393a80ec15905d64074039507d84ae09723cfc79f0ddd416617582c90dce41627d5c00d003a3eaa83dc7c50d3e01c283cc22d04420cfa83bcfe30e9141d63bd86eca0e712a42d5438f80620e3a838c4b70a3941be28e906d874241ae7ff8794a0d31a9c396874f0741)) (q (ReplayFast.packedGroup 6 0x391c02480eb00d61a84355820b0452381c03b809d07960f4c3728f569d531cbc1b24e19858a05c26aecf1f1cae426c22b84b51bb63d0c2498ef3039600b472380c71d523dac27a8d5d0a5e1a8434f81e71c1a3e9c76490a9058a090c70c4ea9896a12ec25e8f57221a3b2222bce571bb63d0c2498ef3039600b4723804920fa3d9c84d90811ed63aa4035807101ce0edc70384571ead3aa62498ef321023dac6ed8f431c8e012434f8fa71d523a32840d07d1ece3c7c72b909b1bb63d0c2498ef3039600b47238d5d0d421a7c7068fa72102090c8544d5d9bb60124063910500e2039c70390dd1ab942a62498ef31bb6072c7238049018e06842798d5ca137031c2e78f1ea0fb395c6ed8f4309263bcc0e5802d1c8e012406380eb00d60c343ce907d0b5a3c7c2e48f6b09ce0ee428d507d9e3e41f47b58ddb1cae00b42498ef31e86072c723804901d601ac34f8fa70d4238348408243033e0bac7465081853a0a6c0f3820b1d163b2283ecddb1cae00b42498ef31e86072c723804901d601ac186879d09ce0ee428e5013807e041a7b9c00d03193dbe0f1818c9ab717ec15b439780820e5a249c4931e3d1abe39883628d4b00ac809420984120cfa249c0c71c8e376c35284930b924402249c0c704ae14040e181bd00c200346ed91011ebe0dec74681c31bb601247b78f4303a23b248778e07005601dc07380c580da1a8434f8fff0d5e0e841cf80c509264202352c0c70a02391c3528f6b20fa07942e480611ebe3dbc6ad86a11c1a031c28081e50b92376c337852f1d9212d4266802f1ee605da7b7cddb075643cc29746a5818e391c6ed86a51ab60ee41d88f671abb0fcc7af4d5b9bb601242758e071ab63b2401780709ab7376c0f08229007e062c26e90631ead1a9606382570a02376c72380490d3e3ffc6ad8ec903c21a926adc6a11c1a3d0c01c8e568d4b06f40308f5f0762429a063c0c71d1903f612a80fc89d700ac02490a887bf002400040c7a20e376c1ef8e070056356c0258071018e3b246ed804b220e0f7c7038f6f1aba3dac6ad86a11fc613ac7b390370fb212d48868f5689d73c7c34f86af1ffe3e9c0638ec91bb6012c88383df1c0e356c7b7909b1c8e13ac03b80e720223d7c779910b0a0e078435281bca1371a7c7ff91071ede35747b584e107ea0e847af40c79bb6012c88383df1c0e3dbc6ae8f6b09c2356c25e90371ece031c7af90691ab6441c6ed83df1c0e012c0158070a06f00ac27080ed0b6640dc03740c79bb60f7c703909b018d3dde7c69008818f35747b584bd1bb6012c88383df1c0e00ac7b784e11ab601bc350869f061a3834357879d0d12146c1058f1f0b5a3ddc1fa8e4700ee031c121810506ea0a6a883d1071d19444626e910d80860e6a883c3df1c0e35747b58ddb07723d9c1d88f5f220e00ac6ad804b00d6376c6ae8f6b07623d7c34f8fa7221644327b9ce5705963dca885cd5d1ed63dbc6ed806100be442a886cddb1aba3dac1d88f5f07723d9c7b787bf07ea442e779910f1c8d441e6ed909b81ce426a1efcd5d1ed6376c88383b9076e3d9c7ab804107be0e5a883cddb220e012c74651079aba3dac8838ec9097a442c6ad8ddb00e21a8470681771e860b1472b5107a216356c6ed91071c8e012403891071c8e443478f510781ea00fc883510d9bb6012401f8d5d1ed63dbc34f830d1f4e1e748868ef3221f092c1f7510d9ede35747b584e11ab608a40f0818b096a1472885cddb221300b472b5107a07e08a478f476989c21da281ad0350db909060208240a1b7078c86d50ff858e43fa882c06b1bb5440e2649008a02313b401580e7202143fe2638176a1f70eac1d0501d899240721e1c3c3087543e61558308931b0f4c07c898c81fb03f414c4e7b9cf60c6286ecddb21ba0eac0208f569c3338640b850f584861e82879c4cf1ead43c6276804d01d64046125806f203606826aec6491eed356e6ed8d5b1aba3dac87890111c0e00fc87a50f1801a00440078ddb1e3e43cc7ab83b521e217847b350f39bb6384487a50f18386376c1d58f5f09f214bc7a184d103a23b22808cf1f1aba3dac014800d1bb6404487c509b87ea391a808cddb1fca09747238243009201dc073806d21361a7a6aed0ff1bb5356e7b78ddb21e2381c808910121e63b240e18ddb1aba356c7a181cb1e3e3bcc86d866f00c217847af83af1ecd43ce8798ddaa023376c01590111ebe43ec723804901ce01b4350869f0d561abc8808ddb01ce01dc02491031d92071c7798f1f00c21a9412e510389f2376c01581c309a2062c105809d07960e647ab83d31ece14bc2f08f1ea1f7376c88190fb1ed5440e02f81c31bb6073c7798f1f04aa43f628381bca023376c8088e4721fa44067b590ff83ae3d0a87ecddb21f73c7c7f290f99de643de0e58f42a02300ac0739010a1e3376c87890f59d9243ce0e88f42a1bb376c1d783ab21b940460249010a1e33d0c877c1c31bb6075c78f8f6b0452437a808c4eb202201b2876c67d21d71aa404e507787960e8483b9008a1d300ec1628176a1cf015c175874ea1cb136c0c650e385560d4418450e1868a3f2a86fc4d1031543767b38f57099e090286dc4fb09a206fc0de818d1d6a062a86cc4dd0319435e196823ca06740cc33050d58d5a1a12869c4dd03154346114818aa19f0dd47bb50cd8b9a) (ReplayFast.packedGroup 6 0x32ec27381c92202339c623846b08b6337c1f383b31fee16b42b8507599ce2d0c6758c4708d6116c1c08cdf07ce0ecc1e9892c95eb074403846e1826604d483a46ad99b613ec0e58cba891f12842ba43898d221252187c2ed15390016247830f19be010c6538c1f000a05d60e88cda800b123c6778c47061e337c0218ca70426307c01481750dc21b8c356830d168633ac1c48ce707aa03b41dc809d000a01ba1c4cceb194e05d4371830d183e2bd467183b1071140a61f58e0e9687192467f4af587ea322c63280e723110e268c38174861f311c677848f064e0ce411e846b08b60e2426083d707da2bd41098ca7183e00a48c5918306720cbc19a83b707560ed46758ce319ce35741f9902907ea078c7f68cf319f60c3c6328cdb1976092c1768b42a317307c193833523160edc675918d8c8e0b6a8c5cc1f0052460e80487450d4e023c036804b19152bd622d846b07120fb46238cef07ae123c1938339047a462c60f918319b6463457a817f1522075c3238ceaa31b31dc08c8b18a30731dc8c18cf6a3170e24022848ea313012c03551878dc60c341ef5185a012405c0375183887e2c628c0c47722c945fe27d81bc891f45fc24748898706102a247c48f064e0ce411e846b02660cbc22d8135026233bc6238cf3194e460410983eb07da0e04013816104c632ec444824b18ca10b4071448f864e0ce411e846b0266116c09a8cef188e45fc653821323020fac1f68381004e058424f8cbb2306070c247817519c61b74279805b1f4e0684098882d07f210b463280bf0fe5460e0b08cbb094e127c42a81c90b8e33aa8c0cca7042604cc09a918107ae337c1c08027093e0e628bfcc4719de0c9c19c823d08d604cc22d813502be38448c1802707da337c0e1838307ae130401b8ce31132023c8c290090e8a307c353917ea30b0eac60f5183826604d40c5815f093a009a8c0c133026a225c44c8026891f11ac22d848f073145fe027806e911304cc09a8889110e009a8bec09b027145ee0d381f0a2f3157c2b284b28e671c64399517782c60584130517588ea1ca28b9c20504cd45c67258488a2df11cc23a8bdaa2db457c8b5cfdf091145a68af91679fbe122a35cc48d01e21ae43c3516582861b463688488a2af09e48ab51638fae3e5489e81430af202d42055161885642328afc08f0271457623a847714c5456e1e083ec9eb73d446e883ab1eb545661da83b31bb13d567a98dc907723d528abc1a704c93c762c18f1ca23f0a4488f509b864a0c840d4909aa2ab365476281cf1d2d454e254861284d3136c0c7426584d20cb4132515181a6166c13f8266a29f069c185514d8b320d642a0514b9f12198a8a4c7050499451e28281baa09307dc824514580ba06e28a1c1f70aaa026c10c51419fc2101289fc583227b11f4332513b85761c8a89cc713059d0f261e48082a26f135c0c54e199c32182c36787d5224941ce25190729ffb02d47fe51358e461bf410b513388fe1a52898c4d7031144be316866ca25b064c1264fd59faa0b3a895c31d059d44a60fb87c90fa21c143808697049e085c0e485b6a24f07dc10c51258ab6196a746c60b1d1944862179120a24719cc2cc904ca243166c0698406a23f14b40f9511d8792032c041511b8d161dca88cc5670ac212ca88bc6010cad442630586569cef160c73b40a38146442288ac1ff04e2034c2d4835904cd444e355830aa21b05e416b510b8b061992884c09f004d441e0bc81e8a20b0aac16d445f88be0faa880c4d507351d4e3a987d2a1ef1bd432b50f38c2a0c2a877c36121d33ecc32c472d8e5a0f62746ce8d0cad437638c86d4a19f06ec6c885a30809433628081baa153071c76b509b819a09823b6c6cf0ed942062a18658a0fb05e416c4f6b8c020b6a7b3c19305f53d7e02e80269eaf105c73b4f438ebe121278fd045042d1c3615181930e1a1f3e384824e8e2b198c7c9814285a3182c08c82d10e2a1c4c34c87cf0276196c0428ef38a8608f2764c68709293a367ea82d09cf70ccc11c4e65865a08e272bc34b04cd391e310866285830b0410d4e198136381e08c813a9bb713ec0dd476f8ede1f82396c72d0fa5367626d81889b1318541844d87834e09826aec4d103111f0e0c48187092e00340de47478d6e1b5a36fc6df0e8e016c02c8d868e8f1b7c6ce80571b111b7e025804d009e399235ec4cf0a5d124e87f82c71cf5115e87486df0001031e6ed9109018e115c1fe8f5f1bb60fe47b383af1e3e1f0c22b8fe51de61af424980c71bb60ff43a38f5e8d7b031c22b86bd1bb51f0e22b80c71bb61f0c35ec04f0d791f0e22b80c70d7a376c8848ddb1ed60ec427290690f85097e02e825e8f87124c0388dda87df12f401786a10d3e38347d3868902ee0fbc0fb87c287bf0f7c03847c389ce01341f7874f054609443dcc7090e19171e2e3852e8d7b0ff47af4391887e0e42249c457018e070c35584931de51aae02e87c2892743dc6ed448f87e60faa22bc4931de6376c72380491cae00b47a181cb08ae03940358e8d033f1a7c35e8fa70d42056487382eb021212440cf87b90251115e22b90cf1e3d115e72b8ddb1e86124c77981cb005a391c0248457091e35747b380eb00d61a8434f8e0d1f4e068478f82431c0e0a6c10586ab1c323b22703d0cd018d1aae6ed8e57005a124c7798f430396))) (q (q (ReplayFast.packedGroup 6 0x322c67384e700560ee487884eb19e61a8434f830d0a7a13fc7f18fa70f3a1f648308cdf19f61de467b84b90a3616b42d5866719fd1ab63b8865882eb0f7437240c5800a031460f817508cf462c67541758c82307c356817503861e442b8800d21be00740af84cb066a119c32385ff096615848ca4791807e26320bacc1f02ea329a062c0c5000903f662b8c2318d630b2062c1c3064e0cd407e8c1709ae08ac0c482db0c8e1e4481480c48f2331fc6168c1b039a308a062c46b01fa305c0e180c5001a118c3c84c1783861a3465f8c2318d630c4616468d9956305c60d81c518451836346860c81fb041407e813102a60dd461d40fd8bb6070c65f84d7018a08ac006818903860a7c193833505b6191c63f80fd0f8a32bc1ba8d16995f11ac2318caf081531fe63f8cb2997f070c62b8c31195732ac0e881cb194532ae65f81c71955315e62b8d0903aa32aa62bc1d718ad32ce68481cf197d32be0eb81cb1992325e283908a98ff075c0e58cc898d7074c0eb8c1698af30b40e88cae9863175427d9194931b135c11a818a8d770f8481540c5845644da002ccef000a34f4098810501890fbe0478886833f0ce41938135015602bc01f8238818b054c1ba8d5e800b34341f78381000a315c0208d211a623334618898d0d7631ac02480eb018a32cc0178c9718fe067c0354d31826604d40b08061004d0fbe1f78d218d76118c235840d08050fbe0628cb31a4213241f780e518620ed44c68c7f08ae34324c6c1c30d760314659840d08d6118c0e38cef199a01843c843ef881a116c23583e51a421aec63580c51966001462b8339064e118c1f7902b041608e40068c3101d60ed402486e10386071c66687918f8a101a370c4c9007a406474546bb818a32cc0028c57081a04d40988cef01ee0fbc10586e100be1aec0718d210486096c12a803d0992355466684ed1862071c0268fa91d151b860028c5719de03dc0628cb3081a1b84618805d199a071c6988c31075e325c82e8d0c8dc311ac23181350262038c12d84008d77001462b80410702103467780f707de03146598133026a04c402f80e3004e1b8412d825504e609b46aa8ccd0d7a35240e485b310fd0fbe235845b026a02bc054804107c903160028c57081a11ac099845b026a00fc0628e1107dd0316062840d08d6118c201800518ae00fc09a8cef01ee432a248c0b508050fbe1f284910161031602f8c31008e001462b840d018a0fbc248c22919dd031663580eb192e12440628ccd0d76352427387911a191aee0f38cee89230314666800518ae00fc248804718620ebc1dc83b51a6235246908c9700be3eac6358c7f01d600b435d81c32312067c68646bb89a20c9c19a82db031912460028c57007e057c09981351c22009c1c18d21074e34c2062c40d08d6118c062805d23510fbe01f846b08b604d405890d307c900060eb8000818b001462b803f02be1034235813308c604d401383830806001462b8135007e103422d846b026638441f280f5205500162068085018a31ac1f784910d76333402e800503c240a2248c3ef18621034235845b010a0fac1da84908d7730c480d83ef186203b40628c6b081a11ac22d808507d604cc09a90371a921aec0028e1103ce263469046bb809a064402f86baa06f30c4076802b009a01bc3508fe307de1034235845b010a0fac3ec84918dca34821f7cc31005603b40628cb3092235241dc81d5097a42b4666804d206e0fbc03750ad818a31ac0428135026201740028255215940a612a805d0f8a4682248ccb309223484206846b08b602148144491986200ac07680c518d60ed480e8cef0e8a3f943538ccd009a071c03740c5986202d4206846b010a118c24880c50ae246a60308402818b02d4206846b08c6101c6868491005603a403b8085235203140e181e103ca13ac6598d490d42383401c8c7e818b095c02490fd1a62325c1bd80c489233334248901b83963432248c085235213ac80d8490a3531034235845b07d60ee41da8d491c1e3482248c0770092333464b8159005613ac35091a90e9e1244341810918fd46a61758d0ca34f11f40a151a58a06401a8d1c4b7039e146a8d0c46b08c643f4200519f8a2e3e343ec519d9f2e0d8a87ec06121f9466e1dc84bd03aa40da8ccc13102a5465e1ae81528d77333464b8d311a1a34f427983af0f21046e35d811aa32b132c29746818ae2311c3408c6501ce307a340c04700be017460f8ce31976322c279815906f600ac63b8cdb0212072c87386810dd1464e1c18400a323166c131518781a6041a38ac47d0e291c7638e809c9f533ea40d04c43805e00ac62143df80560f7a8c1c53d203d15c65a18ceb0ae2462c60f4571968633ac8c180050ae2307c1db83b919be339c1ee83948ae32d0c67585710052311c60f83df230e336a8c7c4bb097a337c0218ca6a30f0c343ce86a11c1a3f8c8c38cdf09761f64673851d09c2139467983f319c5461e0218ca7007231da8c1c571000a135426b80448ae315c45a18005026a04cc8c39183004d462e0eb8cdaa30f00142b8907519be2d0c6759187076e307a8c3cceb02be329c0b08cbb039207b4434518399d641d466f84bb188e00dc1c18ce319b6307c880c1d70f2541d626a83dd073115c65a18ceb000a0ce40998327026a41d4013815f02c2127c2568237194e) (ReplayFast.packedGroup 6 0xc5476851c788fe19b27d8cfb105b946c65808b252362288a8e2ccef02a542ce1998325067242ca06ac0d5004d22261c28888a3870ccc19282daa3830abc2ff460d8c1a0e424b5c8a5115212ca4b4c96912d612ca8dfc553163939b6157860f1cd93ece30882dc88773ecc66443c7878e10ea8dec2ad004d0bc612682f1027d46ee616915ea373156c32c87d30d3245f216fc60105bd440e3199102a36f02148dac6c7027146ce13191ab04cd46c60928140a1673f34859833ea35f00fc86f51ad807e40fa8d5c05d037d46a63008654a3470d647f451a1855e0cfa8c9c0bf0285404680882dea31f0e148c9518b96862b328c4c08502ce08fa895c5790ce1444e241835b0ce116962d284b2a21f09e40f851038c6212ca874d0e906c943ee3398fe6a1a7080c1e150d18c5a32fc316914ea19718b470a4f859f0a0d9a862c085027142b623d8142a1430d8c398909b8d8e2d0a83ec59f078541de2cc82730bcd41be69e8e84a0d31cc41b2505d807e434282cc2ab191540f6092847b028140de69e8656a06b154432c502b830207ca62bc28518ad40a68af8b2ca04f15e4127501d9f723f448af501b9f3a196280cc4b30c5e06d41835011866608fa317c6290c5e12ca7fbc7050e5d3fae2c6859309653f6e15590c49f930a142cac17903e5163e2c78595096532ee1a58cba80b70eb402d4fbf89ce468a7d7c3ad21413ea61d98ff69edf0ea48374ce78782339a7afc4731f7d115e270845687c712e41f14ec1809e43ea75dc34520f939ee026910e9cc300d480e42a982ba0aa237cc15d0df107f60ad81fc8d0f056c343467f82b619fa37bc15b0ded1c9e1be87268e4b0df439243bf86fa0efa387c37d0e1d06ae13681aa9c9f11f43314c4b88fe312a01ec03d2205391e13b909a8d7b13e435e439180760e42708c4d11edd0e8e02c83a299df120467746a589ae1a92698c3831a61361e02190d28987010c2614d5f869e1a54727866c83570d642d281ab1fa5355689582149a930d8c7e2917c9a7b1f54690c69b06c934367ce8f6b0cad342631b830899ff069c81e4cfb88f2391a67bc6290c5e45e2679c47d1f2a1f5c0a082ef0cc533be1ab80e1029133ae23a848899cf41641f34c6b855a31aa671c4730911337e2cc8cdb8ce602ca666c2ab068a3ad47d782d6889b11340a04cc9862a0d9a65fc48306b619c488987688e8f050c3a380f2823701dc019811a997709f47e48376996702d40a14caf891232ae7258662994f0d446c34ca389060d6c3364c8b86a60c1263fc597016531de199832302f208e2635c26304ce01fc7af4c65868a39ec16c4c57868a05e473d907c9897168c3158668988f0cb41908285188715a411e4c31827230b636787d50cb1070602e81c098470f0c1814c1b8b3a12ca34ec69d0285305e2158e929687024409c498d86b2166433547718c1e12ca181c62b060516461ad8483016619b42c883028ed30d6c82b46e183ee0d7c18f86bb85ca0932352c03f046a063a348c4d323051a2601784eb897a1e4a22bc4b71d810126099813500910f8e271851c80b7016c3b443e19cc206821eec2eb034509061ee856c8003000460f40f5803a409a000cb43000101062b680a70add0006002800100823aec60b4041808233aa024c15f007e009a020c001008201240028cdf19ce13541204049808200040628005026a0124006804719ce0f8435d80b101ca082c11a83e28093010434880f50092010434883830002031419c832f04c632ec6738cf3009a115c01f81ed07ea263454a4457800a0f840628133026a1aec01380b101ca057c10583e38dc2329a024c6910002010402480f587e6339a024c3831a6200fc19c832f0092099c0f990fc80930e747f5404180021a442758049008203d401f80c5194e337c8c78c7708ae336a07ac0c5000a03940758cdf18ca0ff467984e10b663e443cb8fe31c1a0f8c35280ae809313ac3488383000203140028d310d12308c02480f50ee201ba07ac133026a011c026802702be328a024c00109d61a246118691070634c4062816703da306c037804901e9308e002813501ca02a43528fdb07c503d607a806e983700143b8c6a11fc60f8a07ac133026a011c026802718c203d43f646898d220e0c69884eb0002031409a80b12056082c07287710d121b8c186806f009a012407a8c608ee3001409a80b1046a329a275c00109d60012348c001018a001409a8ce3009e139434884eb00de1a841868fe31c1a1e7435283e30162463c28d85ad09310f8e1e583e107c6339c7448cde8d4b0314002820b046a1a2465344eb826a13aa348c04f000a04d40728691005200c405583e319bd1a4607280c5000a04d435280ab0d7602a41e583e319ce082c11a8cdf1d12329c3a286910d111a9607284e5018a00fc65386a50082337c8c784e520ed1a96057820b206a1a22275c029006200bc66f8ca707c608d4058400189d6338c2b880470d02031467583b109ca1a9427283b120d2000462544ed89764022275c4eb0ae201843b8805f001a031400283f320ea32ec6798c430ae2011c34084ed0dda0c340378c1799d60edc66f44ed89da06844c6c24b18c91dc62b8805f00c2011c062800509d60fcc0ba8cf319be32ec6328ceb188e0edc80844eb865e15c402f833900c2098400d80c5000a32ec6328ceb188e)) (q (ReplayFast.packedGroup 6 0xaac1824041830608e40208236a58307fc1308fd3257f02d42bc8f939f26469a95ec0b52577166c13352b99db6451471a52b7a19a451c33552b5a1ba0bfa959c64305b94ac61ae8630a55f160c90f8f939f2644f2956c62d19454aae23c910aa553165c82652a786aa4782950d0cd25414a961ea8658a0b71e2482d52a383f6161412752a19b224514202529f9b2e07246ec529d86b64a6e33991e0a5130aac9148eb50c9e4a2294cc7010dad4a5e511921f15d94a563978366a5171c5c3eb8e4f25160bea949cb4322be2c72948c0b5234d49562bc9254a51f4254398528da10a487a945ca3703262832944c2ab1d6a0d443289018a50f361c16e47719f661dc416e52858c2a15e432f5283a4de4a060738dc0a4ff05e4142823aa4fb0d5493dc62d06110606308818105b949e67d98590a4ef15a411d45918166162c2c851b1964a11ec8d85275840e0f1a939c57904a549c630a8670a4df38fc8a28ee6a4db02fc178526b8da642b2934d1ef1685499e23d8f9aa4cb485c54d526382fe0b5a930c16705b11e0e1ad84830f05497e0fd857d04a149761a2823f24b70ccc16b52598c2a40928f0c59723c1495e23f9160a4ab02d48b05253953602fc5065251a49a288a927d01d1819493680e8a88a49740745db4c6b86560ccc6354d899b12393a921c4810b36490a924cc8b02a5491e29685e6a48b08540b382dca48703848b0524182ca46f291fc27303fe0d642cc898d236614147e94ffda27a3ff48d3523d81ca4712840cf9d210148e60428c30a45f150c870463181ca18c40a9445f88a6117a318ccef0c61479e19582d68f4f1f4c34c8b428c631e9c8f3863123e747545bb46318f4e18c41b287310d8e1cbc3eb867b01ca479c14d8f0723b640a42c191f30cc248941778e729f633e7436383451a1a04e432b8659066602143008fb0a3cf1e9c1b2873101ca47968f283650e623e7488b86c7068a0ccc91747a78c621e9c8f39238a477064412680b5216148e691c83650e621b1c91391f386ca1cbc7ca921f0e621b1c91583650e5e1f5c15583531916064418486150cc611c423c8149016a47cc592523986ca1cc43639028a3cf479c3d352378ca2080c19f5229868a061430882d885e33e5438282f10e45487e23e91928f4f1e9c1b287310d8e4894318902906ca1cc439787d719f64856363922ca3bf0cac19082daa3af02fc54550578f921f5467987388f4f400c1b287311f3a1e9c05a8345222e0b6c19590b099b7180416e47a78b5a336c1b2834504161cc490a86c71f3a04e45a186570cb201e425f87a699b70d9439a86f30d6e1cc47ce86c70e5e1f5c1a2863120ae445c90682db05ba0594156816723be475c5d98ba9120a47fc558847900d219940798579081a120466d51d799f62b640c98be915b20c548eb51df97722fb456f83150326475e03481d8a0af0d141428179243d336e1e091e3080d18c666d91df0c62415a8e9c62d238d18c631883650e621b1c31991d523b518c61558c8b0c6206443b48579016a426e8e98ff723a9415e801848306b648a466d83650e621b1c8ef91db23aa336c1b287311f3a477c363911705ba059c0af87350d6e039491091db083a03cc034909b0d2e1bfc1ad8483053648cc4548b1d1526415c0c082db0cb20c942a18c230af2475c2dd850b03e1308e6119112a467154c0fb8216a0af0ab40af835b11522a4c0bf91e320ad477e8f391dea3d347a45bb4fb18a863ec28efd00309060d6c91491dea4170ccc16d51df86b6120c0728cdb23be475c2bc923316ee2d7420e83650e6a1adc34b80f30b7601a4285920b153548ce0728cdb23be15e49195235a3de04da919c3650e5e1cc438286c71f3a09440fa9232a3bf0d6c241911301661e0c31e920b053a477a919c34501ca445c917c2dd02f20a748e6d0812399336e2cb8cda9fef094c7fb8364a3f7183c16d4fb3830a3eca8f0c47f0a8118ce39787311f2a1b1c91746318556444c64586330c6206440b0876923c202d48fd8f8715d947ee8f983650e5e1cc43828f9d1a1a426c12686570cb20c9458e86010a860f0c16e818123f54136339904c9f8f3f1c36b52318a5a0a52917d22b215a48b68af8b24a457457c5115229816a0522913d15f15d948968af8b00a44705248f1c0dd23c548868af8b16a43f0b5c16e91a918ed4876092847b24370d7c7cb8140a4031c5c3828193062a480290cce750605485e50690ad15b1336e66d90028f4f14dc34387a70ab94856398872f242734341508722a4232c34851d01d17b9037e06f90a2a41f04cc1568fb481b7093418e82fe81ab036c06a520d83060b72905c17903dd482671791451da142b605f90aca3c3322c8f081bca19f451486752079fa2195a902c7010d9546a62a191a8a40702d43b452019ece0c7412651ff96862eba8fecb4316c947ee4b584b303ee23428fcc23f0bb208da8fbc3651a1a1cc28facd0d0da547ce1b281f72293452439751f19b0e0b5a8f7cfc506c947b67cb8364a3d709e48bd51e78556479a8f4c0bf1511479e1b2873123cb0d1468651e381ae009a3c1c78323c301743b451df868a47761b2873123a33e74363908123a1476e8af8b2aa3b305e416e51d784be05228ead01d15d9474e5958b7703ee0d947fb824ea3a347348e7c3331a194736862823ca3970aac68651c98326) (q (ReplayFast.packedGroup 6 0x25bc1a480b512e631dc5bc4973816a01041b6834d06924ae405a819312e53b3e54d8a0d15be47d490f4ebb92de441c020834d243225bc1b68e699e0e3b6c0e58db498ef064c95c4973946e3aec8d3496f86d20102426c5a904d503f623e905122790106020900319de03f2340c0e104d5010607e804104de31da1c4c5a91c2a067e28291b280830d1407e826f06ee19d40a6868102c201040d983890ca212ac0cf438985560c2415583450c2a0e244268e6912e5010607e826f0d0207fc02082670a0206fc07281ff12de0d142d080f51cc70abc8fd40418d0203f41a2826f06ee19e40ff91ab0082398a75dcf951d9d398e8d584a502c2037c156920f1b97119408740418942125c1a280408ee30ea46e5468181fa09bc88380fd0d021dc24b7c00d002e0d140c28239046e15ac0554771868a09bc1bb92c30cea07fc1308fd31cc62b7c4b9896f24f2483c06f85a10b4e060c3b84e639fa615e476787d7227a294c67d8a828d0303f413781ff0d011ece0c98d988a63481c09c44678faa196a0d7c7c90fae33ea07ec0fd256203942338e630a621ecc0d78153068a0aac09892371d7605e4958891f124607cc94f83088f67119c07281532562119c07e8e630a6205e43d9453181ca3b5c0a9853124e30aac82cd2db03793b5e5aa8ab90376451427d8c1f017e42c452f4e63a562119c7318ba101ca41640a94e6381fa441c958846715722d540c980fd1cc603f476d4e63a5622ae40c98ed11cc60bbc76c92b115723b4431e8e719dae075c6cc446781fa31dc23347b383e613ec2988ff488cf1ecc07e814d08cd38ce6bf8de501da38c2233c34506ee39c415583090a0a06f400e816108cd307e6bf8e331c5d119e1558345071218f491b927108ce307a96fc6d302813c966108cdd03ae33b2738c191037643348a3914509f639c433a92ce9ce319e433a921925a202fc8f48a8b1d9e160c54187d71ce23c942248664a5b7141418452d99afe35c40748daca5af0f0420552d588d2102a968cd7f241238ce0eb8e328f6703f488387b2a53f17e426684b298ef05e41a282d7066631dc7e192398a8648e23d9d2c30f6538966cc8e2501ce37ba93cccdd197a072c6105271a3ea49923d9c0fd029a1ecc5a48a37068a0ddc33a8b7908fa3b3c7ca87d719e6050472782f71da13b3e1a286c50f9204e488b8659010a0b6c2a183330479360e7128d7f039638ba424c6790cea49e23d9c14d068a0ddc33c867524324b446cc8ed103ae192476b44eb85ca3b3a0b9d29f1b4903f60b987b31092058427582ab24e20dd41848505037a007402e80fc9af735ec6c081d31b0503f607e82ab068a0e2431c923705b208a461dcc3b18dd03f6155834501fa48dc1c4c2ab071103f607e82291c8a30ee61d80e718b94b4e68c8d5303ae30f2962c50500ba06f2938c2ab03220a241a28a9b15ba49c49298a0d255e2b7c326837524ca1b5c3848253049a15e40fa92c50d2949c61448add03220d141ba927115be02cc3558768a4e30aac2c18d0d0e0e094c4abc0b520f513ae0b988490f660a240dd90cd228e451427d84eb24e2255c3358f79a59e391493c91e9017e2a2c2c18a830c423de2938d21906ea19aa275c84902e613aa722cd851c8a075c71f51f98af210127bfd2811bfd39a623e81c090934b0c424495b83263b9a09fc47f027e1b5c36a87090e32094c06d857924e1255e1ba87b288db49e45a44387870e11b2424d1f90f660a241ba92d51cd239b496c8e6d25ae3dfc73692db109204944ab895b25a54b762bc9132a5b7212405f813f0dae1b54384871904a6036c2bc86150cd521267368849109a4b4a96cc8cd11a24b4a96bce6d03263dfe482890125a53be609c8f7f01dd39e623e8e7902820bb436c87e11c9d39a6967927925a239a477382ef1df236940eb86411de131866318c61067d4b563d9817323f20dd4144887d10f6486473692d39f66306e23f8c4b18361502968c19324f14b3e5a48b7116f228dc966c47b19f604948285279976e294c9578bb8a4332a6c56e8a0d255e2b7a8fcc14d0f6540ce8f182ad067d3b3e17682452065357e90c8ca2999b17e46af47b3a00605cc66682ab0f66322a666c17309d64ac40b98ab916aa2e84072829d2562064c7678bdf0262247c491834523f2060c10f9223055a3332911c481244547e67b1834505ae0d1419991f9010a04e436287d71edb33ec5eb4f639dce36940e88e989d9f4ac448f89230ce649e26f0c5430ad2196c3d38bc8999b043c232833e8f670c2428281bd0a63017485844eba28a42c21c4d2290c5d07063318d0d0fb505ce072828102a61ecc0f28281050a05e40e1834501ca0e2485c92b117ba2d545ef85830cf6248448e820b05722e846c881c102e62f5c5e0862100ce3b3c7b684eb1ec50e26098828505021934666878282e737646ef8d971b9e378425e85010b56139430c81730a620e220e0c1c121611ece14087b3200544ae2bc85408f674ac4140828517ba2d540bc80e50f66160c96647b385024ac45ef8483050a2f740bc80e5259e2f047d8841d0f6607bc285863d225616ea967c28125622f7c1428bdd02f203940598579259b2f047d8841d0f6616ec965c50b03dd4b2635b80f28d030384130419f81ca3ad4907813500021a040138543014e067a963c34906094b16231833ea587) (ReplayFast.packedGroup 6 0x3f5a05cd2b1017148c60cd8199223548b604782ff83ee085205cc0b900820bfc5aa8b0d22be023c0fb86cb0e02491282cc0bf04a125ce886924c85ff0bfc1a080b90082039482c834f0cea39b41bb8299030248b44b988a9114a306a916ce6d119a234460d505980820bfc8f9814d20b10bfe0b582fe92e70b6c150922a85ff19e44b98341017201040a682db05420cac155837723ae0a3c6d0819305fe48ae0fb92298e464856362915e85ff2cb417f8a2292e7010491386c51f2a2de41a080b9029a28dc23e814105b60aac4b98b48817302e430080410c62391458652078bd648c42f2403d87a200f28ffc6110c1e3faa8fad0fd080944ae240916084a33e54382814304a211c4895509f8556427a70dc3691be902e60a680b89afb1a643f040b98c02010405c8e1b1afa479e3008e44a21b02fc0fb808f22be1b1436582f10e023eec5db4d7d80820d04511910d055635f2886c0411446180432b87c921533e548d84e6f9cde01c282cc0411d77082492881f7011e457c36286cb1f2a1c0490f8fbb181935f60208b251a1a49aa104cb2d14464abc59540b981720d04300828f1b0208241558d7d1c8b481c8af4d81869e19dc1bb420981720a3c10483410c02360471cc67906ed378e3e491169b0301046c091d706820cac6be82d70082059c147836d1bc63c1a6f2c52d0bdd1aee35d921e9bc707dc35d8de30daa48ac90282149bc707dc936921f0d8a40a235dc6d30dae1bec38486ba9afb010459691f5252d082630080411bc902e60a680411afa039414c83410412378c05c8e37869e38ae33a83769c3b492c5804de38692378a70dcaed16ee489c2a98d7f8d9e119a104c0e5008235f414c8209068218046f29251017e42e46bf910d156135f60a68d7c9bcf023c77c4de5a40e489a6bec209068242e46be4de385564b0c96283089aff35fc71781d11c3936865498adf141a362e946915e9b0302fc903922a9afb02e40b5c34f0b1502e61048041017202d46c191d7221a45140b5837523ae02d488681931ec50bfe90f82ff0da6188490a4c1f9b36362c0e98da08dab023c51142ffa43e1b4c36a86c70e3248b409282fe8173082402080b91b06475c8868d7d037613ec60f83751c8935f60c98de31af905ae0c987b31d1e074476840b98082494c6c090a923ae02fc05e80b902d5360651b80b71b01378e0c98e2703a2386a6c1cb79146e489c84291a69b0301049298d812152475c05f80bd02d7055c0c98a2310962a2c91581f702d605b436287230e0a0a9415392a3049e1a3c2c384949b0301045a48b79146e3aec9134209829a082216acaed1eee156c5b242098412136c020818b001e003401f8de505aa4164961458b8cee4782104c0e50082136c0c5803f001e003407181b91b060a646f2802905aa361c0b383410cf23604326863b0cda19ac231858b0411360607281b91b060a642d68d810a86176c2ea8f772152475c6f18e2b0336064c71d8de71c6e3ea471c4f7795da489c78cc08f1c7b1b2c380821c9b0303940dc8d83053216b43008f192152475c3238e2b1c7a38ec6f38d811c6e389c25b84e7076e145c1eb8f76a3af48945dc928d14a538ae715910d952628348af81f705e21b12715c1931c56075c6be50a9817e48ac5118e298d96023c0fb87010429378e6f18e2901da35f26f2c0e506920d340dc80e306d2360e7128d8315362bb40478df5039635c26c1ce251b06064c5499253011e37926c1cab114a602fc6c14f1995da489c36787d5224a47fc5b24f178a0a192a226c43508f61132781c1ff04da08e2732c191259535de6bb8ea1215236ba6bbcd77039e075474747998f4a1e626f8c0e71b4d36ce73283769b6336d476d81c71d4935de6c681c91b3125be0488dfe85bf14042d541478376433427d8db11e06075c78b40418082051c1a58357200507062bc913c828f01040a3834f06b6400a0a3c04106560d1488680e5038236cc14e92b115720b7c5ef804112de0d4c0a28147174243348a381b9002e00345eb862122c22f240558bc1012201a46bb4db3a562070455c82df17be01044b78353174206ec8a384fb17ae18847828db303ae3c6216fc2df02f201041a291e685bf475c95881c116aa0104195834501ca0a7455c896f06a62e840c98df104560b7c6f04df180820cac914832d25624a7c1a2823f030637c294fc04106560d1411482d69be32f445e0839b1be22f248ffc42b07d137c6048838b1be1475e0e092b1008225bc1a98ba1220e2d5455c87b320a301a45e0496fa0060706020832b068a44344b78041069207041a69219037643348a3914509f60db47bc496f80820cac1a2910d00820d240e0819112de0d140dd90cd228a06e427d8017001a0d241a691d7065a0db482851d796922ac452980bf25a141462f3856901ca02ac82891d725a228348fdcadf251a310a8ebd253017e29d4535809100d235c2828cb79146e31dc75dc47d0d8a3e540a08973824a2dc20e0c96f220e3aec4b78041069a0d24196834503822d245298bb9243e1b4c363813912e647fa76bc42b0bd50f1e88c83c709653b3e37b868498ef04e44b991fc988704e48c58973810a310a0e0c041069a25bc1b6832b068a3b3c4b98e350382475c5bc41c180820db476d8041069a0cac1a28193146e11f40e08d0d05ee4b7a4b9c04106da))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac41888f068ba7174c5be83171741174e1898315170911b60c98313054638bc768814704921c8a235cb3916aa088e18b8f06801f003c110c34b04de0dda007c14d0ba60ddc1448601001e07d41108a9b141a494c1119218844307d4144860108da4adc0fa860108d6088452980bf0447094496542218442088c10f82030402058c0fa80e5032617ec05a80e3049a11fc383866d0a821b1c2fc85a307f21de407a83e9099a307c0348b4317c517ee2fd92dd0e1917ee0c98041148e02fc716446b8c02010459c846b169111b6020846d0bf6064c3dc8a4715162a242c1870c8f7302fc621824d05461ee22fdcb3908d70a8c00cc7cb0cad003e2e983770512003c4b7823f09a6006443d887d243211fc666866c8033134c2a18041018a00643268fcd067e17ec6ad80251835006602080e508da00640dc846b032630ec05f8c4306263304713833f01c6007c6ad4c4380822e649578b9688d7180459c8b79146e0c4c15186571dce1f2473c82f72515006623680410032356c19f8c4308d6064c8a28f6298872ce41898d1892df0214300853088d711b402080191ab6310c8a381bb082f433427d8f78801f0104072815f0452136c87280430456003c00a8011001a06e40718d5b082e25bc326833f08b611ac1f6496fa4320104236896f1887064c61d80bf18c130ee52383131dcd25be59c83131a3230ec19f44178372105c326833f08c619b42fc8c1a882f4864020846d12de064c63091e9017e29d454584171ced25be59c8b65062625ba2e9c60100820cb41a7834d06d2174c90c8c430a8611b471282371fdf02146bfcd7f02713896072879121ca003c00681b901c638947f7819306262ce2621c23d047200fc87245d38082174c2b4823d0472029c87245d381ca01049278237047a4394007800d0372038c7128fef1bee174c62181cd039636ba927d263001a00fc927526381ca010405590e5002e493e0dc86471aee310e93286d30d8e310a905c03f05ad479e0478b0c9fdf37d46f8cdf11c5d16961ab8fee8b3f167c2d25141811e37e288bccf30d8942a623e8140a0a342a43974beba03a2b723d8c26b1fc24b5a0eecc07017340745924041808233bc05c41a98aa6358208ec1cd1b49010607281530172047413e837503ba0d0402092511fce010405c835105561d1c0d48d89242918c62ad8bf683bb1ec43188041161a077408e80b9214609e48288ab88f63077408e80b904fa09d43d8901d15ba01a45f547b180822a4c0348b1683bb01040ee8631161a428c0ee863100822c3405c87b12376156c97347b1a006077608e80b906ea3f9c05c811d04fa01040ee8747a49e2cb20eec041023a02e413e8e1d029a494413a834b06ea0d040ee87b12429077623e80411c3a2a4c5958b170a2a10743a380b503ba1ec66798dc083bb02e437887b10f9216ec88b82db05ba15e4199816704d606440ee50839b0e0fa280cc579016a09927c1d14104c93c5e33d8f069c8b148c78b4de3a1ba0be26bec4d70add34265db8c0d03822a2208ec11d008203943188b0d22be1b3c3ea80b902a6407474292e717b91846310865e8b4f35f43324511855618443079018841f1944841411d841e0aac972811c841f053410743c98b42169c25942e1894215ba107c041041e4944170811c83831f5c0e08f950fae469c17a80b507921c8a170c0b906960d041bb86750082387428882e10af2457c80e86c5181a22a63eb913c85c302e41a5834106ee19d48f382e100820394454834b068240fc93182668a2302e41a5834106ee19d40208e1d23ce039428888a9811e457c80e8df50d8a33cc60643c983ea099a107c0b9023a0f242cd834101720d2c722860105c20104072920b016a40fc30080b9011e457c8dd86991f06150c16d840d05420ccc2f4826303c637a4107831e87930d0405c834b023a479c2cd915f23761b2c2a186b70791144696c8e328793023c05c82db0666098c13391b3016a13ec078840d0bd1047605c811d06960d041bb82ab0682342416d41a98556288c6c48de305b504760a6804101720d2c1a0837725d2494445288a90cea4bac08e851106660ab417080df04c2099c0d48579004e4b8c04283c88a230d0416d411d80824944596847d16022cac45188a70c02190c88b85310f9202340438f950fae33cc0a08663227a3c0458b8121023a186430f857b0a22446a975c04101720d2c1a0837725d2494433a8b2d08fa2c0445188a704862a4c97582db05420ccc977857925c644f404680870fb61f843638f9d0df61b6409b86590a6e1bdc0a0810902421a12977cb0104ce02d438a92ed8c422c92975c04124a22cb45808b2b0c86445c3e48cf31e02145458b52e981720d2c1a08e38a5cf490c5e452e586823dac72242f588fa393c17a8140a4170d041a5920b04cd4b8e59681391afa44f28d0c64f23414b6601f82dca4c70ccc1029263015145ce7228a928a0314041334e33a07e02a400b820522e614061308501037d37de96c8e3301ce03ac6fb52e18e0a093496fc19106094b6e49f8941004d4b462158572a4c3180493052cb8f92195a6c4c7d71b1144be1aa912ea58b0b5c26d82da85530aa424a5045a08a196a958c2d9067e059c0fa82168413082457652a38db20c7a94fc2110df549b6049855b043949ae9028218a49b0644183524b89ae) (ReplayFast.packedGroup 6 0x3e542368df5209638cc74d800d0a02369c0ea81c71e023b4427d91aa88db0104716814d148e3f9c2cd8b992522099a0a3c041028e174c2fd846d0ef2389c02085d312dd1de6020917316f911b602085d30ef211b471346f18a6e3b3a236c0410ba61de415181dd16d6064c23686c50de21f248c54779808221245be45fb801e01040a383470ba617ec1138d550ef22e841af87310d8e3e7482cc1371d663e1616586568ef3003c0a3832100820d1c2fd8d55044e0ca4193832320f2174c6ff8eb32506064c5aa877906be0b2c9474d558082174c5be8b3903263552388c3131e0d051e007834306de0dcc19081471e0d0e260fb90590d89051e0208711029a38bc1898b3915f24434523400f8082003c0a38aa315620a8c7c291d506960dd463b8a93071233bc5064c778cf22faa1c4cab118ee07041c48ade9f0b051c558804115460a8c0078f8523ab2ae418881dd15a53e160a68e8d8cea19e490c4e29823204da3dacb1f1f0a2f420eec1191d19051e0ee923d028d0b463638f9d0f6907760078375028e0d2c0ee86791c3a07fc63b8f950fae0b445dc8ffd029a294a168c34b071107760078375028e38a40a6867905a2494433a81dc85a30c4c151834b03fe31dc16891d5071307fc1c451d5a3aa30128ebcb431fa240d28eac1c114f938a61ba80411c5205345234e298696010433c8b97203a2be40ff8c7703822e641c4c3890b523f4a63bc6c50f921ed609c87b50cb111b690480b508d9051e02081470ba603940a9800f18ee38a28e6d109176131de63b80410ba645cc4b7c96f032646241b187310e6a1b1c7ce86f32317442409b8657059607640348be6a3131f2c36787d522122f428b9c0e5053a01042e98b8506c61cbc3eb867317323dde67d8b9098ef01042e98c7716fa2e841b18f870e5e1cc458086c71f3a37c609b81390cae196416180850a861c8c0fa823c98ef01042e98849054631dc78b87831da2064c5bb8b5523aa0d8c39787310e461b1c7ce81f5239931de42482a30082174c63b8193241202d42368da70e5e01a41b28bc098ef2d541b1872f0e621c8c36381f518ee489a424c0410ba62e1459c836303261cc490486c7016a37c409c4147801e051c0a68848828f05340078f7706ea19e433a8146a273451c8668670828f4b3c0c992091da202fc8f481470b062a2a86ec0411672291c33a8c429eef05347bb884990922d227bbc04106262ce452386750cf2310a007c00f1eee48f41a586bb06ee09bc5f58a92a1b33f9c56f4f77801e01045518ab11eee2ae47bcc3111e330d7c78c87309eef003c54d8041154605347a4d2170da63c66363813702322b4a722ca0d153633341bb832d069e47ec90c400f9c8a03940a98cef001d39e6059825b0ed139de6ff904b1d653916007834b06ee09bc35d814d1c5e3f9c7224e51811e38f48af4e45a4a207760ee87469c37010470d4e2d9c5a38be0208b7d176e2c04912855302d23c62716c0410626386e57c901d172d003e020800f0ba6386c714cb7d1c4f2e841af87310d8e04dc08c8bb0894701042518b389c37010400785d312de064c00780410ba6386c7734e258596394270dc5d3037606e427d8497001a06347598dc11ab707547a04d5580822e141af873124de370436380e7027125be0208b3916aa0d7c4adc7310d8e1c3609b82cf82322daa09fc04321b1003e020813f001e2df45808b4918c24892007c13f001e03941678369053247841b480e505321c440a680e505321ee47a4887d03261c34773487d8c162daa167c377069e0d341678f0689472bb40b48f76827f003c09f814d00822df45a48a5309463d243058bb0894701045be8bb3215a1b4c21dc6c71f3a105e09b82c90cad04fe21d814d027e128c3058f0706d20a2420b92b712b62daa17ec12508f60bf486e8140882f182c5b581931dce451c0dd9145082d1c3672281ba894705340208b390326291c05f926e8877003c7a4813f80820c4c0a68b39148e064c05f813f00822ce405f92b8827f0a241b48c431722049409f400f8c02003c8b984a3001e1804020843b16fa2c049128169011e1b2c3648d7f0e021c4c2a98d55176e174c35dc27d06960dda21dc00f09461aec02085d30c021c34151887d161a10ec32b470d80821c3235dc60106960ddc13e8fe7029a494435d8313054625bc43ec16910fa457a4b7cb2d03bb4b340ee46bb80822e5c57c808f0aa635fa251c00f0c0201040728ccd0d760a542e984a31da225bc91287c1174125be020819316720a8c4b74ccd80822a8c5498a9b156230ee151922a8d77003c07286bb06d20a648f0800f0d760da407282990e22053461d4c6182d238a261dc00f008217e425187b9054618044ad896f95da489c0b4887da2721b223dcc0411672291c57c8d8b17311c460a691e1059e17e235dc00f00820ddc1a7834d094617e41678ed103262ce45768169011e3a6c8258e1a8bf3475c5a442cf80820c4c59c8a4715f22e6405f81f70d75003e072800f02a633bc0078601008203942fc829d0f722a8c55c8ab106220d7c151872f0e621c8c363871103ea462c09c82cf0ad246223dcc041001e128c30087b88f9704dc08c8bd08f7301042e9877912b643dc5d044a38376128c24b86128ef343dc5aa470da1ee2e122fcc00f008217e42fdc0410ba63c1a2fccaa31572)) (q (ReplayFast.packedGroup 6 0x1ed48af86c50e8e1b2c3ae87010fae3e54047838c87b7069c2cd8cba871b2fac147834905c61ed42968679197e0ddc1918cff146e2de46c188cb119e25bc23e80b701760c6c0a0871f0612185432f8b710af2047c2f685e70d061034215854316ca2d741c683da92df039451b8b7908fa0c1418486150cbe15e42f685e7081a10ac2a180af16ca2d7464b8dfb1bfa0ea41ed47479d7649448f9921104ea0d4471787468f6b05345f5896f0f6940a60fb824d0df606441508c8a9c3b19cc956496f808225bc5c28c3b9f0e2be24b7ce1d12de30ec779cb0106222c3261dd15f0d8e1b3c39887d51d0a0d949738c3a90931b1c4244c3b974230ec5aa496f9c3a25bc398907902721b3c3ea83671de640a474292e716a941e61af91e6a05307dc1af92291ef30a8c5d04f49856233fa70ec52d12de1cc48f58e1c9de70d945864e1d86ca38724b7c6c712dd38765868b5522be1b14382835303ee48a4150923b19151ed60a68beb1c363bcc7a48e1d054607743da4f49a4220c4470e4ef386a63bcc241862d0ed219c48a7830b016a48442bc819121353bce0728e1b24220d9439886c71f3a04dc32b82c919de0a6c78b4e8d8d8a1b2c39187011d193b5e1838191049d3a3618e82bb042932fe0fb8cbf0429067e0468111033d388633a8fe69b43044408a868e997f059c0f944678e56119a63bc62d197d2fae0728beb0bf6054a5f5ca9322be1b1c39886cb0e021b1404780411546053455c8cef153607dc1af913b042917ee167800f1c422a4c63b83490bf6368413e8bea9b432834549915f0d8a2a6c9298da103ee09422fdca9322be1b147ca834906ee0c8c1928e8d17d628341a485fb21b13a365498a9b24a607dc9704e21829a0104551870d04de3d2454d470d941a0d0c1a483771d1a355433a8ade859f053416746d583660982167c6d506ea1c34167800f069238849288ed70cea1d1a76bce1b1c5e1b148ed8ec98f92442480e8b1e9c431b5433a8e209ca316a48d14e21859e1b541ba8373001e01047288a471d9219643e986991c413b260208a470a863f2c04281391cef1b3c3ea910914f939461a480411aaa379e5cc8de70fa61a64719ce291809379e5cc8ccda2123012454c1691bf2412c75246d58e1a0b3c00783491c6609bc7f3800f24a2386c12186d5115233340b48e50999b2cb471f871504aa43ca454c0411152023c73b81691c3522a605b804116562be445388a3165a333494081388dab22a436a81d11ca22cb46f38e539f2a469a454c8a922be1b3c3ea8e1b203a442460148a9816e02ec0208b2b15f2229c4518b2d1bce22a46668d890af604dc1508111022a3b3c3914e338e1a0b3c007834906ee0c8c19283431e0e003c7f392511c661b540e88e51165a36246f34e51a2be394436285531f2a469c60646d58daa3e546f34e33816a099c2bc88a99bce22a43a3470d8cf2003c167827d1e0e1c3433b8fe68e1b19e43864e2f9f2a1f5c6c483331ff9379e02086c50f92457c09b865705922be26aac1ff05a21f6c3698ffc8e1b09f41a48377064a0d0c3868069244201a43628f95257602d453591a717d91c36251870d026e4a4c16492bb016a1b543698f9d0cb6150c3bc470d8d8a3e5495e86d58daa469c6f38b2c8dab1b5477c44a380822be45238b9922be1b14236cf950bf50b3e0a6800f069211b41ba91d3001e0d24167846d06ea128c072829904161c347178d551c5229f49578c049c5f2a24606921f0da638b63638e2918051c3646588cf146e2ddc5bc870d0d8a33347ca80b7234d333636286cf0fae36243ea913d0542196432b857f0af61c8c2a686051d91128e0208b39148e474c621446d829a0b3c007846d09463aec33a84a31d760d241bb8531864649ea251caed0946154c5bb446d801e0d241a18377059e11b429886751aaa04dc09c80851c4e33345458a8915064aac3ed8f9d0cb2195c2a182c3047a07d437d4e278da61b647ce86590cae150c161823d03ea0c7a6aac6c51f2a33345458d55151138867148a7c9aab1b143eb92ab15053336856887da43e30222c6cf95215a3022298c00f059e11b41a4834306ee28dc33a8b790a6202142c6870c8a6321f4298458d8d8a1b3c6c487d506663bcc32c446d86920d0c86e837685ab16c432c42cf85aa0a241ba800f069205348f082ce8713150c1f442cf87120b3c2368b2d0b1a2122630c1d11c4111b6630915e859f0e249138aed0d961b240b4808f0e021c4c10a831d059e21f4169438980822ce457c87b9148e0e248af42d5829a11b4007867906920ddc19191e10f720b546668b2d20522a2c0fb86c5017e4b82666c58d12df457c424ce29163d163636286cb1f2a1c0494b816924590b563dc88cd11a22bb425181690a860b5421585eb0bde0c242c685270c5d11b61a1800f028f0d2471c400f828e003c5588ab900823de4551419f8c0a1824918400f828e0104551800f064a0c841a1837306de2a4c666808f033e2b742a98d7f1ca20b2c1638e52833f2a4c8af86c51f2a067c56f85fb029a28320a3c46d01ca054c67781468e230bec3108bd688db003c1b783730686051c192832108da1c4458081691c5e39442a1855b175e1de62cd8ed68e23003c1908325028e0d0c1b9836f0e2211b20cfc98d0b32067c65d45fba57a469a236c04101ca2be4047915f0d8a) (ReplayFast.packedGroup 6 0x7e65186270f060d6c32681311f9a0cfc00f8c1b02fa1ee629581ee81e301641ad81990bf601040788b39170a0d9439787310e0a1b1c7ce81390cb202142a1862d222615e43dc872303ea08fc0f0830a81e301640cc82850bf60d6c31691130af215743b4830b061202d40c881e106660ac4159859d01e233fc36286cf0e0a1f54129865916ee15445b24cff968647f47fb8bc881e30d6c32681311f9a33fc24e856b01e137ee95680589aab0d0c14083768bf705346aa85fa9bc3150c11d4d8398fe2e5a6aac059033234261a182811c6d33fe4a8847f0966440c2d18670997f0644939479985a21cc202cc0590e1b01046f340598e1a01640cc80e50f32054c5068c4384de0d2c1a18d548e1b1c343cc900292b709b40d388d186a24b023e5c453202917fe13681a706a23f4a21cc4390bfd1ed64b986648f4f184c325479999de016215bc64f056a0cfa00fc4af004a0ada008c01f002202aa386c05903320534386471f9f2a1f5c7fe470d84da0d0c1a580410e1a3554523470d84da0d0c1a58d550b1b157453e405980b216349298adf141a469c7ca872f0e1a0d9455c470d83320d0c5068a9b255e2b7414486790e1a3912308c4790c21163602c80e5232e016438f8b79151616340208e33173116362c686c48e3f01640cc80410e3e2e145238b3906860a0490f8c430da638e43638b4302722e340428c468e3f01640cc871f0aba2daa38fc0e502a60a041a1855d0f3204e409b80851c4e1c7a3ccc6c51f2a1c7e90f8a7c80b301640cfc041154615745694059829a010402c819f16722de45a48b5506220d8c39787d719f62dc20cfc059029a01040cf8bb917322f7c388c31112b60d7a0cfc059033e01041b2872f0e621f5c3888f7716f91c463638e290fae2ec467d8bfc8d871b1c714419f80b205340cf4661a3122e122aece291fa244220cfcba11eda01045c282a3124224743ed87dd0d8e3e7437d843b0e3204e409b865703f207ec0cf871084bb0d947e28e2881e31ed411f4059829a010465f825d06a605340cc804100b219ec2968ccd01e22ce44688b55025625cc330855d0611198630a866308f22dc2078c0f10cf515761589222825705ec0f940f18a5a066407882e3008204ac2b083650e621b1c7ce843b168604e432c8b8d010a150c21583e9222208ea095c13d1cd63c042ae83650e5e1cc43eb86c71f3a199433081370cae11e427181090be21b0c095455d80822e142ae87db0d8e1f2a2aec66508f22f5a078c5790b0e161429681990aba010407883650e621b1c21d8b43171a10ac86440f186a60b8c0208b85123a248418d843b0e3e42c435a80b501e217a46f086090c0a1d0a078c40d085603c40488bc88abb14b41a981991e0216b410587a706ca1cc43638f9d1686195c32c84bf0a321e642ae47a79e0242c467f85e92192150c5e487a70cb133fe05a842b07ea2f045e48efd01220ec477c4561970a2f5c21d84792169016612e81990ac201624b9c7db0fc61d3621d87388ac314b4666835300821d342b489730ac133360af816103d525ce0728023002a250405580911bf11d362f7874b0bcd15862b085670c5e192c18482b30c251d2e1fc90b080b30d4c171814d0082016459c8b55073f0d9478b812f88761cc202cc14d027a010478b8e7312e6160c79390b1016a0ff41fc8f111e2a016420e874d04a61c243ef92ab073e1d2c097497392e62e5a12ec14d0082097465fcb9917be0d944adc7310d8e38ca12ec14d0082097459c8b5512b60d9212ec14d03320a14020825d170a2e5c1b2872f0fae2fae9558b9084bb05340cc828504ba25cc21d87db0e624aac1b28bd692e72f744b7c43b20d109760a68199050a19ec1a982e312de160c7a390b101ba0ff41fc8f351e7610743a68ee704ba07847a08eb30d1237024b7cbdd06ca212671687308f730c741508ed68f6b029c911474785620c222fbcf950fae469c89e80b50bed1b3610887228c6711ec60445f78af209aa2c5c34b1fb913e627c84b289471b341b24437881a150c90342bd858a0af485e821487b7449c1c6d20522f908268d392bd064a1aea0cdc6750cd906663da838d14460f6c0cc8b0d20a20d920ccc199071a1ed451183db1602388459692cd164906663da838d07b6010457c8aed03321ee40b58b0d1de618cc1b1419995da039410481531656288c05f804115f22c0415188a7114619d496e91b1164a1b4c36b86d90d8e3e7437d8709027204dc0fc81fb04a60234088819b03321a2c21b86090c0a1dca21bc65b0a9a1dcc30d84370bed0f6e3da80e5232e1ed41c68beb161a128c2c5867907b5162e5868275034e162c1a486750c5a385a2c5cb2b00822be43a38ec889470d243da838d0946162c3dcc04115f22cb494b88490da5128e1c687b50eba08221c6c7b5071a03948cb446d86aa474a1c6d15f0d8a3e543da8beb071a11b4251816b14be17e65d0903d17ad128e23690a31c4225cc8f9446d81ca25bc0a985f906960a3c8af86cf0faa1b1433c86bb064a128c3dc846d19991ee673b915e8bf3457c3628f950f7217e4151922b146e40f45b8496f9d7648448f9834b04ea457c362901d1a110e361c692a912dd32ee1998cfe92df48443aec3550c5a19d48e3438da2be1b147ca87b517d61d1c1c68a5f17be469c05a80bf16aa166c8ab438d97d6))) (q (q (ReplayFast.packedGroup 6 0x27dc4fc87b913960a8c2358c4308cd11ae00789cb132627dc4fc89b50b0611ac4f847b98f72003c18fc34906ee0c8c1a1831e8f73003c4fb89c10f7209bc233c9c1132626940b484668f73003c4c289f7102e206c4fc8785853226d41058583227a1f6c3f086c71f3a1b6409c8137206a469c03b81150222027406190d488cf154c233422d82a208b23a9c6c71f3a04e432c80851bc108b6116847f1fce003c4fb89b5225e272c4e0834f1aaa26940fb82a30aa61c8c89a86c50f92196c16581368e1b442c7e79034845b0544116800f13f2272c0a68985259a27c2116c22d001e42fc191834302a20c7a325cfcf0cb10c7e1a489f913ee26947dc87c91b1205344c2422d801e0a344fc814d130a11f414089a504ea26d40fb89f70b06270432589cb05460c7c39586fb0db21f8c383865f045a093a325c28d050209d4007814d130a27e44d289b503ee27dc2c18349227a1f6c3ef819f0e120a8496f824e8c6336746ae864a8ba7132c269864a8603132c7eb408181020c022b5ce170c6212ca298c4b3002a063a167c5d315622a8c1888ab881e33dfc71f400f81ca0b3c0078152803f3b442b58e9a801f03c4956801f0386003a167c2cf01e20d3c298834306ed199e77081c71b7918c607a802301c517f66bd81d718c117ee70f8e3b03aa35ea167c0f101ca007c0e182cf053a39e40a9456b838e369a2b0c2a305f90b3e00f81c3059d11ae310861120623d9a1fecfa519f50e7e37a9108857b442421a875282773a3415e813a81e31c34020853101e22e5c1cf8041148e01049578b3908fa23ac4738c43170a3e6c1b280bb016e1cbc3988f950fae1b1c7ce81411c9e44f409c81370cae196408485f10af615fc046854d22350e7e02080f1029a33bc5c283650e5e1f5c5cb8beb167103c61fe80e502a633bc23583fd01ca03c414e839f17b911ae00f83fd01ca03c414e80411e2e11ac18b85830ac114c602085310ad630ea2d2c3511c5d15ae29880f101ca0d7414f8223003d14c62988e1a88cf3d148988eb28577083416382bb08cd14c6078804101ca007c1fe829f161a479c45443fd803e0b3c078c1c301e108be1258eda845b0bdc0a042278a0617f20cfc1f70df504be36986d70df61c24150924d0499016602c8551237d01663188b2a803f17ec0978ab9033e283402c801f06ca1cbc7ca90cb156240f456c419f99de007a097c5fb01ca04bc0a9419985460d7c39982fa825f066402c801f03fe09b42d240f180b23f9c00fc19f0bf6039400f815280cf3e1409b401f80ce066400f85fb00b201040978b8506ca1cc43638f9d168619645c685430ce601045c283650e6a1a5c5c588e911da0c945cb841d01e21e0c11681f1044e07ba116c50b0a5616ec2bc8c22825f17ec033801f00b203c43c1812f23120d9439886c7087618fc8898f051da2016409b81110ed239ac3c2822c825f016400f85fb00ce06640788783044e46241b287310d8e3e7421d863f00b2444c09b865702220b2c7488eb10ed239743c283fd1d4d03c6190853080cf016400f832100ce03c463f80411716120c2a08b97083a1d2c78a40f1833201642fd801f00ce04bc078422d87fa3bf2078c321090615042bc80f1179231fc7ab8bdc81e34ab43c18321090619b448f89230642189c078822d0ad6306a116c627123e248c11d817d183503c6190823103d614ac60d4067803e0c8402c84830a8215e40cc85fb00820a141138067170a2e5c1b28b8b0e6a107434b85bb255a142c3c181ee80cf007c0cc8227050a17ec03380f106ca1cc4094c6c71f3a10ec82c40f197ba475c5e44067803e06641178227045a016419080f1255a1e0c9568129120a2404033412989061504188835f0e621b1c714874b07d20e044a6806681e3007c0cc822f044e01642fd8dfb0f06247c49180678f72357a032c17d03d5007e2fd80e502a6389c07881990082007c6f88dfc803f016471380f10bf6066471c804100ca2df459c81310c9a0d6c7e6801f06ca1cbc39887050d8e3e7409c86570cb20214043808d097e150c11e823b03ea080c0be8723054e0a9433988eb11ce23b45cb83030a8a444c9189026803f010403283650e621b1c09c8087011a007c6c1406580822ce402088ed026219341ad8fcd00ca0d9439787310e0a1b1c7ce81390cb202142a1823b02fa199c65f406580822e2c17188eb11ce04f41b287310d8e36d47398e550272019c03281090252021c82a4e399c4e03c40cc8df186ca1cc47ce86c71be21cba719c52d03e104be1b2812f1e0d38b626b856c9c4f17ec02086609c2f008400d80e29bfb49a45c64cbf8ed202d465f46678cce434c8814cbfa22632fc18540f18bf6039407881529b3718b43384cff83223fda078c199050a17ec02c804101e233fc47388eb16722e145be8b9706ca2e2c3988735083a1b1c7ce8697027204dc32c8657010e02342a68545003e18fc88985790b7614345c781130c0648c43b98ff7017a1a2a00fc041170a2df459c83650e623e7432c85450a9a1cbc38288eb11ce02cc2bc801f03ea1c8c12782a7054a48c267fc19900b217ec07887830aba33fc09c8137010a021c046811117a20d9439787311f3a10ec32c86570a86182430282c30e46056c0fa8537047e079c8e68b6b129e44445f392311dba3b841db8d9a99ff1b1c398836517a1) (ReplayFast.packedGroup 6 0x17f42fd468996260edc1d88f088b4306ec0dc84971ee510e60ea8688840f081c83e42b5856a10e219cc5a124e90c9e19c80010a860c9c11e46e18e161b826f8c47d22c51f3629287cc88bb103c24642b782660ada12fc77f19c5032e23a8e5f0911024e06585cd0b8a117404981f104be191431f878585560b6c38dc3210611024e22e80cb0d56024c06885cd0b8a1704217867318c219e4787871b1de6122238dc0d11e1e1c6c3c280851be11e161f48d871ce11c6e05a878488bb032c049814b0b9a024c21786731e1e12243bf86c7218a041a065c093019603e4049842f0f96032c13f82910516176433c86730c8a18fc22e92872139117620290fd02963c3c18584890efa1dfc3c38f950fae1b1c7ce869b08ba0d9470f445d8aee117481e871a88bb38e45cd40cb812610bc065845d1c6638f4068842f223e19cc64b9111218e02147878df09c3f29745268cfb14c511763248673012610bc2f4845d01a23c3c2a18c3a88bb024c2178f130bd1032e22e80cb0a5a165261dcec90911032e049845d068a10bc3228649241a17a478980d101a6033c06580b505b60cac9208eb123023184414445d812610bc70f852d1c66447c2f4817f091e422c21785e9205615d42558e6b080a3dec06780cb08ba30ea70fcedd091e174433c8093085e052c78980b501a6033c0de8c610f0b46043c28e1f140d3c4e08387911ce13b76049842f1db93bee3e081389da746748d34dad9b5a071c76a4da99b523b4c0e58efa9e1f11d423b8473150d3c2e23084029e0b0a8494f4efd817e460277cc47508ee2622779c77f1daf1b1c09c8085068a3aee8e7823c8127024c77c4e3b9c7625ea72ecb59259a2d4a71ecc970809372e23b916c9b73118423484069b6f005c00680a89b57141c2594cab9b6e0ea46dc4b139e160eac78749d19e5a0eac799499da0d63b021e3c4b304060f1a4c5cdaf1b520ea46d543fb892e401a049c09307f5220e7a187e08fdf32ac24543ff88ea198a1fdc64523be42c21fbc32b06420b621c3d07b21990a5623a8e82812719e404985cd0b8a0e1c2ca86ab18c217041a282950af219cc0a980d701ba0fec8ff920d07ed0fee3f7886b0836399c441429582be0a521fbd24105b50e1e33c81530cf2024c1ff83fb0b96170433983871dae39c21c3c3f7070d0fc62308469080101160c18044844b444411483e8812719e40498152843f3c944c5409381260514112842b043e10ac32490c8844b051404982250bc6087e7388481231e037406b815f0306087c1f89222844b024c1a282250bae38f406b8345030602ac11e8333120b191416d4225828a024c32485e91ce212048c780dd01ae04c40af8183044a478c1f8d2411b950a560b18238812719cc33c83f10bb2177c2f18153016a038414a863f0c8a0b740f0830b13a2024c1fbcb1313390fc633c8673120a103421583f707e2054c1c3c131016a0514237863f070e0c24049c48d0f0e1a6c3be87d7012622a48dc8e5c9153023c35c409386ca22a40498cfb1615262e6728c2119da267c67049058cf23bcc77e85d10a86054c1e0848108020ae431f8c9703e224146308ebb13153bf62f48ed725653bce76e8ef31df319e40a94ef3891e120406e8645200e0b747bd8ee189ae15d276ec6490bd13b5e88891ad07d127467d081ef207e44441f4499f809e3dba4cec9d1133e103c4ce49d19dae103c83789d09daf279c73b89d29627106c20a8b1317753b2680d877e9d77106c8dd8a8e9d6349c48a24e959dfe36b40e58ed49d1b133426882d891532f344ee88a91cf32f3404889dc9cef11d47434e73a2be289a657c475195d39c632282dc870f0ab419b82af070d39ae0af816103dd39764f089d31cab11cc7434e459d021232717c15f1c5d38fe24f84ad0ae9123e24b848e9c7b08ec11c902f0666482a71dc9ab207a26ca26ac05d09a938e68be8afe9c5f05840f44e278d8e45f270fce8720de248e2398a2089ab11fc86790b706aa19c2112c345044a060c491439589aa0e5270dc1251b2711dc3688140983f2bfc8b689c48ccf199c6fe8d930392075460f4dfd8cce075c0e68c1e9b27363c0e78e908ccf364c33381c503a2307a6c9ceab1d2a072c6c9421f82620d147e6821f030640ca6fdc4731be312246f0d1b50efd360e270851a9af73fcc3bf4d5f830a13346324cbf87360fa24c5d0e9131531866308e711da131866308daf039a369a630c1cf03963c02589cf87162530ee013810f855a043a611c05d25852fae2a190e8924746f419f49059e2636b476a878d1dfd22a620a86b88f7311dc7cd4093938a2bfc0498b9a8f4f27fc18a8a2a8127105404986b88e731ce43c34785956e280c23d91648e372c2c7428bc68c631f5c7ca81ff04e20d447fe45d39c521556842903c863f026c2aa8e3d22f90bf604d855507b508b618f8fe7045a11fc0a8800f132626d44e0834f0cda185434a8579225e272c18982a303263d9c38d870904a602d40a4898505460bf44f8431f82a20c7a250cd87226211ae82583e888cf10b4290431f845a003c4fc89c1132605344c284670626272c18f847d045a003c4e0846b04de1282254c55501360872250c00f1382264c4d2816913ee154c7dc87c90fae198c30a86311d96174c2b784a9094246543d3446b801e27dc40b881b0f09119e00789851382)) (q (ReplayFast.packedGroup 6 0xac0168c4082eb1e7c03a405b805603b4037400383861dec0f38003184a3304685804d09ce05d468a826900b6340c1ef84bb0a390f7e3ce830d07b9016e61281e71a1609a4026865108d20cf4230845902be0e0426e82271a0a41b47d084fd1a2211840af838108b21944234833d09ba089c6828043184a079c68582690386016c31d8d1280b7139c25c805b0a36341c2d790751a1d09a61db83b11a0634142818fa082eb000c6128cc1009a323c3bd81e71a16070c83086ed061a09a41db817484d3429463c4175a222340a038c3d72011000e3bd81e703861944327815f0006185437581751996013403a86e90dda0c342848d1f06f200c4038806b1f0a0ed41c18d3b0f1a0ae4298826902fa0f7c259426989e20564134818f1a9e12d426b85f11a961d0c29983f31a9914c601f8c5501ce0fd463445098386079c66580750dda0c3430a8fa10e9e0f7e0f38ccb009a070c1148c55005601ac07380ed18d234ec1fa83f90a1105d63bd80030dd60cdc19883050a6205d43bb83df199e12dc2d78bab076e444466143df82ea1ddc2bc84e30dd618540e1804d00ea1bb47d3830d0f2a2d043c682b907be0f7469143df8eee079c0e18fa10a12130c1148c5900560f7c03583b901ce34fc1fa8c6c82eb138c37581c30b5a0a143cd851f0a320ee41db84b702ea1d3c68e85e31a551d3e3a784c282eb331c6618175199d1e6e3ca879b0f3a3e9c3dd830d00ea322402582ef06320f7415c84c3198514c6001877b0dd60cdc19883050386321414285310f5733442e68cd88a633244271804d00ea1eac7d383b707621e5428c84b50a621d3e15c878c8a631944327815f0e9e130c29884ff1a4932166488777192612dc6428cce9927138c28c87951f4e2eac1dc8075192633425d5cbab19ab01343c74bab99120bbc5d54c9189c616b43bb8c85199e322466884b70b6a012c649851d0f2a1e747ff830d07460f746484c93876e0ec4648cc7519891dde3288776990b01340398fa70f2a1bb418684e30f1a0ae4642878f00e20f7c83884b50052063c115822918b1321602680730dda0c341ee83b907621d3c63a91111a4931d627f8fa11fb91d3e8888d1a8dd7079c6178c1d182a139c3a78c750f4230d427f8c2908961baa63ac1c320c23e9c3ca84e70a3212ec5d6d111184d1e8632885ad0b5e30cc3bbc22b1af91d3e0e190611f4e1e5427386510c9e057c7d08c2709763afc7b98519076630a461583830966135c61985af0dbf0fcc61a40038ef6079c19b8331060a070c327864d00061b7c31a8c388dbf193c32686df19aa18d628186348dbf01340d185031aa2327c84886ed061a0f748888d2887bb0edc83141a3809a0e0c328864f0c9a057c7d084b3096a068c36f863507ba327a36fc64f0c9a1b7a0d1c64f0c9a068c36fc6351aa1068e327864d076e1d3a001c77b03ce0cdc19883050386193c32680031f42068c31a8ffc86370ec41db8d1a83471b7c3d0831b185e307461382eb0976068a18dc7a10eee0c6a3d0c64f0c9a18d464f47778f421ddc8488d2e8f43193c32686ed061a01c4018874f8c6a34a218dcccb198a267c66140038dbe1dec0f381c309be000c6658c1d198a33541d8831b061a1e7483f863b19a50c6e1d88071005a31d2001c6df0ef6079c0e1800309fa354461c8c9f1a6e0ec484886ed061a01c40168c848007137c36f877b03ce0cdc19883050386142400182eb182a325464983b120da0c6a375c1c3182a3b0c60940038386137c3a78fa70f2a1bac3dd849703ce19447e78003048609b413c856f0f4232446178c3518662d0625b85af0a311e8626f81c30f4230bc8388c328f43125c26f87a116820c62001c1c309be1d3c7d387950dda0c3437587bb0d82125c0f3831b000616b41428bad192230bc7b983ad0a32309c61584b7008641d46194c9183860ec418c8f850572130a5d6c1c30a3e30bc18c807116830ae4014818e8637305464a83b120fe328431b8c9c800719345a08c91186a35341d8800306363b245d64c918c9a3fcc6488bac9fe7160c6488baa96832d04648c63f1aa60ec461e477b83e214943bd48fd9a560eac61e477b82be0cdc198830503e2134432086510c9e3e8425983830c8e19247f98ff71ffa34e447e83ab1922340c693844b0ef523f66128c1505da112c47e4ffd987234dc1d58d289fef307466283ab19853fce19b8331060a193447b89311272188468a8cd505d6327a7eec3f31a393f3e31f8d389f8b13fc67a4fa18ca2193c0af838109ba12ca7cdc4e509ce33127c2cd2f1a3e0eac6174f7f897612e46934f7b8cf21aea7bbc4130aa21ab27b9c4bb0752410a7b7c4e70a391836164860c87c3139c1f04f638b06399a7abc41f1e8f02fc34e4f4388ee3a0a79dc5530d591a7623b869c9e6711dc3564f2d86860b4278bc7370ebe12220cdc34f03351b9e37390409e273d8c0e581c51b2d3c260f38ef3845246ba76ec4f320453b2623c8eb1a2960d9274bcc970609367e0e28d9e9ce311dc2458e4b1c9d0fde1a083f706ed39ae7358d951b7e07146d14e6b9cd607440e58e969cd73ab40e38ee28fdf11d43f74db3868636ca72fc32d06ed38e608280ff07d135ee1a28179202112166bd84849c3f1dfc3638f9d02721964635c08507112c4e09b908502811c2e15783c918d517f62a990e88bf7) (q (ReplayFast.packedGroup 6 0x136c2e884e50c6a350c21f8acb0aa23eb231ad0af1f1a1bba2e8cd3b1a9e0f4421f8aca8a130e8c26080fb0076001c1f2837b0342000c328864f0c9a057c28485d11a760f44438886d15a24024567854509661cf42d884df1f4e35343c4901f09fa332c6a886192081174628483a3000e0f9400185d107a216d456745d18746130400381a10006174482e8c5300e23f8c3cb8f728ba3001c6744509874613042a180fb0076001c0d080030b5a1744272851b0a123eb43cb905d087e3f8c2f790af0c8a350a2e8c3a3000e0f940d080031a7616ce1e88abe8a131304272851b0f2e3f8c857807118a50e8e07d800707ca068432883a31a7e135c2b685ad0ba234ec2728fad087e350c3228d46874703ec00383e50342000c3a785090c6a000c1e98acb087e0e8c6a74509800e0f943a780fb000613943cd83d31f522b2c2d9843f19f2358c2848d588f3703ec3a781a1000618d631a843f15811d3e32286471aa63ebc6b080030f22317a377c4e50b6a3e4231ac0031ab21e4462d45dd8c92351a038c03700e117462e88d4689f315b42df83f089ef0e741f843a39a26000c43886510c9e0cc419b815f09a212cc27d84f7060e334c6b482ed155503ee07d8645190d03ee0d0800306520cdc64182db0051001e27c83a30342001c07d8c3d09ca41fc3ca8fff0bba34aa07dc00701f64b4a003c4f9000e18fc6948635133e30e231acd1503ae30e227cc00701f613e46a845cf8b9e0e3a277c229015d0e8e1d180fb1a9e001c31d8d5087470e8c25d863487470e8c3ca8fff09de349c61b85dd89ca3b02277c00709dd14167ff86510c9e21ac25985051c26330a277c6450c7635b21d1c4e503420e8c28e800709de18ec68a44ef83ae18ec61c43a38342344c28e81d7186d00a6560860b1541001e01480fb0006001c1d18d0b0c2a0cc419b8c950612112c1778aae874703ec79285e301f6354a014c029000e03ec1d184ef03ae1e6c79244ef9a32178c66e43a3834213bc2d68f910f2a3ffc1d18ec118790e8e0d085e3184213bc2d6899d1f2100a669580070bc63382003c029000e03ec20681a10006193433d83751e4a2b247338ac4871f1944326825705bd087e3d08c32805712ec25b86ee8053001c07d8d531ace34ac680802b1ac212ec0d086510c9a00a424b85ab07f2095c6388cd900aa1e3c68c40298342000c014905d18be0f5c276821f0e7900a60018029006e062c18dc22918bd00ae0168d00800f00ac003831b0b5e34040168d60863700ac00384ef034234ac25d85170f2a087e7ff83a31941001e01580fb000e125c32686450cf63dfc10f831b06ea0e3a2e3cd0f03ae30ca1c7c1a100063c94563431b8b5e171a10fc0fb03421944016856d07963c9482187971fc630841c78ce0805703ec6a980fb0c9a1772003c0fb00061944327815f000e12cc00a818b0f7600ac3228d52805713bc1bd81a10c9a00ac25b831a805703ec1ce821f0e9e00b41148d231a1e00ac25d91008f77000c0af864f0ca212cc00a818d0f5f0ca419b82da8e9f30cc016821e8c1b352c0168cec800f03ec32684d7000e171c2d78d530bbb12d467645c78c9a33c46b084b586ea19ea003c0fb09b6135c25a84ef0342001c6a58d231ab2145c3cb8fe30e9e3202003c4db096a185407d81a1000e183468540078a6613bc1bd85170f2a3ffc1d180070f1217c464e400789de145c3ca8fff000e429a18dc5af0a661f9c4bb89610c2e416a03ac1cb00e903ee07d85c70636000c26884dd03420cec198864d0bba19bc131927915922b1c2c18a948bbb177468045c78006134426e8cf501f60c6e2f0831b086503ee07d85c68f4300b461045c788c20e7400184d109ba4b52278c6491a71137627a85c686370f94001846908b200b477983ec83430c6c0d091110c9213c21f2c00308d211641f3879107c90c6e18d81a122223e1218dc1a122220c6c61483a9184d0fee8078c2b076234b20d0c3fb09ba0f7c0d091111a3d13760d083b90ef6075c0e78d0302be13741208cc08ef7444468e877b192e330a3bdc4e707e634943d087951f4e39ec3bd47a196821bbe691802d19c118d67bf86451a550fee5d681a182be193c328838307f612cc27f84df048218d41d983b71856307461a83f51822092c0298c210f4200b461985330b121ebc37781a10f3f0734612479b8bc630f21fdc63507660edc61581a589b6135c25d837906620cdc1fa83fb008e018460a8c1d186630dc60884e707e630d4299824b034a30e418281e6834b05642f882f7092a1bbc0d2463587be18d461743df82be13441ef4635876a00c469d85319a160cc419b8c950096325c665830503960bac0f38d5100ea1bb4186806b0a62072c001878d05722ab4872860b1a9d079e327864d0c69000e0018c9703cd1e4e2e58d3887bb012c1ee477b87ea319a306cd4f1a3e354463e85f10c19079e0f3800303c233923bbc031215d0906328864f070636aa0f3c00303c2308400181e103c633b400181e10386194432784e507621ddc1c084dd203e079c838851f0b5a1dec3288cf1048233a23bdc5b319e91dde3bb84bb0062070c3c9477780060784670474f87520e42375cf8d1edd14262e1877689f318fc6a944f191fa34e21efc6510c9e0e0c27c4269807e08a4056c0f70159079e1d8804f20d900b62ed87768057) (ReplayFast.packedGroup 6 0xdec672402b805210341f2802b18660dec6104227870600a420683e50ca2193c0af84d706f63f14259421f9a4606961bd8ce08347352c1bd8cec82071f14063c2551b7100ae0158543070600a420683e50342000c328864f02be30bc61a8c270b6a13fc1e884b309b630dc06390930f2e3f8c1c88c12818f30bc27384e3183a30e403087c51e4a2b3c31f85ee805700a40d080030b6230bc61384e1184200ac6078fa90fb21d043b280c718221e7c60e825521f9031e2d883a2805700a42bc840d07ca09a46dc4029800e00ac0148c2f006f0f7c61440298056001c0148d2f005b001c278402980560f7c68f802907be00c4298402b800e00b40158d1b18ea3492015c02d005200ac00386df185100ae0168029000e00dc69a802b000e34140eb8d350f2606840018ac6805700c401584b7000e0684328864d0b5a33942e78cc51f360134682878f1a6e13f487a85aa80e3073c02683e0806f00b4014802b096e0fcc28581a100060cc419b8d1103ae00dc64b83051936334455482ef034500de283850319a233546b2402d805200ac25b850b034216bc270802d19c23084792851b0f3a0c341ee8c8c805b00a401b84e1005616bc25b81a10006040c0638fe3005a075c56385e30ef600c403884ed0ab60c6c547402d805612dc0d08d03006201c4276802d1899031e27085af0a6612dc0d080030f2e1ea428d8fbf03ae031c6604103805612dc0d081030f2e145a081cc27005612dc0d080031fc601c460781a520b9031e84790fc80ab3efc65e40378056001c68d8ce5185200c427085af096e068468281d71f221e5c7f1807109da3144016c3cb020613ba015c007005634cc0168ce480570f7c30683f30342000c1988337006e00b40158d231aae0de402a821f1ab2089c0638e9703cd089e3268ac910ce13841f185f10f2a1e246b0857b0bc62b1a10fc02d0c8a358202ac02d0b8d00de001833b066200dc02a8cbd039e087a01bc03719c102b61ee8c98806f00dc25d81a119ea138428e40378342000c3cb8fe319e21e44624803709da0f2c07d85d71a0101567f690fc80530f9401484251a7d00a60148d1d000e34b41ef8d3b0976068402a8d41015a115a02acd07000e34b41ef8d3b0052347425d81a10ca2193427f825b00aa16b42d58ce90452095c6298cc70dd601c202ac0071a5a0f7c69d8d0704b601546a18d1d0342147c3cb8fe3072231ea056c7971fc601c41ce8c5280ab001c69683df1a760e0c68e865108d2193c19e846108b2057c26d8241044e12cc26f84ff1a8216bc6a28cc70976341c0e68175185500a668e80071a5a0f7c69d84bb07ca0684001815f00aa314c0568d3f07ae01c47f187970052350c26d838f04822a4466385531f7e30aa014cd1d09760de401440ad8ca23b8202ac0071a5a0f7c69d8003007e062c26d8d430f2234fc68e84bb06f20f940d08029871e351c014863f1a8900a61f185f109c61e540148a9110a615243c440298a96156c4368788800f001c0148055015a0e3c69d442586f633a21cec22919d10e3e683825b83ae30aa056c007073a0fc402a8007073a02b42e28d46815b194427a846908c219342d5840304b633a202ac055000e0f941ce80030ca211a432784610c9a057c27b80ad09a213d4259801521be0e3c21285ab08061aac12d80e119e20cc432683d1128e4b0441f44258b921714680438f8ca216fc2b640ad80aa000c05683d107a60e3c6a5879118a90e3e24884f700aa02b41e88029000e0f941ce800308d211841bd850909f2352a056c4f700aa001c1f280ad0a0a33b407d8d4b098206841c78ccb084a09a42e08c548a0b02b400383e503422f9427b80ad09220e3c00383e501f600a42da84f9999e073c6194491800e16cc27b40ad89ee001c1f2800309f202b43c8837b18aa12442828c3e815b13dc05685cd19da13dc05685cd000e16ce1ce846908c2100c282c0030d5632f42d98028815b13e427b8029000e0f941ce800308d211842f78509015a12442828269188a073c607450598c6073c6084491873a11a42308490815b0e74234846118aa00fc11480ad080513e62d684f700aa001c1ce81a1000611a423084f90a1214146a58ccb0982170639f80708a0b01540d085048b67073c61044f989ee170427c450589ca12ec8cf44f9800e0f941bd8d0081f719447164055800e0f941ce865100aa347c26880fb09f2348a07dc0551a3e001c68e839d0ca211a4230864d01f616b42d88d2519c213d42d5825b080503ee07d84f7873a001c1f840fb8a86015468f84d1000e34741f280030ca20cec327832902be13d42598015031603ec627823d07aa17244a240fb8006015468f84d101f510961ce84691e150e8e1ea80e908490dee32884d7045615d202ac0291a06075c613403b80aa429a014c00700760f9432880291a46135c2b684f70b8234aa014c007007634741f281a100061944327864d02be150c1d18d1f09ca12dc2da851b0f2a21ac55f8ac70ab60f545478c4f045217a40148505203e34a41bd8cc28053068400184db030a00a469345098d56100a1bdcfff1f4e0dec0ac90411dba186c31087890a922b421d1c0070342000c0af84d1073a1944327886b096613d41f840fba0ba338201dc00707ca068400183a30b6600ec00385dc80770e8c07d803b000e0f940d080030a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10340378029091a1df43bf87871f2a1b1c7ce869b026e04e432b8659010a18042a1880f22be227c00e8955002a21d46bd88e30592015406880e706ce469c48a814d108903461c18381195619246de405587060e0479a8f310756370200ac40d00460344246877f0d8e04e47ce8659026e0e0432b8029101e457c25f80330f0e1a6c1e5806f094a12741c181c300d200546e48dcf00aa0ea43a08dd90f4a14bc26e85ad2112377a00ac0150d8e203c8af889f1f3a19642a186570c0204e40428137093a068c471818d05920b2c6c7401d881a008c068848d0efe1b1c09c80851f3a19642a18137070200a4407915f113e0e141f684530f0e1a6c3c086970d6e01bc07180fb10ea01a443a84a5003a19cc897923f11f63fd446281931b4903ee32c85430cae0e0c1c0927f11c60b24339852d1e6a3cc41d48f4081c7203c32c85430cae1804206806f12a6038c43a8d7b11c60b2468483671229038e28a80690b7603cc2bc80b51111034601480231276203c5a1840d020501c67ce81a10cb100a6011840d029605444228f43122900960ad815d0df5008e2068071004a12343bf86c71f3a04dc32b843d004610bc082840d029610b47ce86590d8e04e4014894510a20f3c23b872880533e7432c854301f63ee40688ed71131008e2068025091a1dfc7ce86590a86195c30086c7027202143c086970efa3e54038855d07020694219915b08a6087c011802901c6457c7dc882081c712741c18015070a223c0a68341105e0b746f8818b115e09d471b4023844e0d047ce86570c021b1c25584a5070600741c28023029a038c16e8d0d08160aac2bc85ab04d2096c40087eb207a205212dc06f22be096a134c8b9106640f4464425b8702096c4288675017e390212dc5bb0a2a3d5c41781791051089e3fe88f1116605347ab8836843f06942068025091a1dfc7ce86590cae1b1c09c87870d3601c42ae821f06ca237210fc15319de054c2a18381086602148ad84530c02089c16d8321068a0a6c10f8f0c844f12941c1801d07020cac1558ff5044e3d3c7988ee91cfa372417581cb0dcd089e0a9821f8cf618fc3a58670834b1034012848d0efe3e7432b86010d8e15740d2842b08de087c0a9813109021ebc7e0421f9f3a19642a18227101246e410f87f4844f3e7432c85430d8e2d0c8af8899043f0a2476b41a58ffa2d0c21580d0818f0d047bd402580e2157403784ab094a127425780c711da0404082842d004a10bc4b44025802a0094011801d25b612ac252849d095e0e042d685510ada087c70081a5013625aa10fc49d094a0e0c1c0852f005501c62ae840d00de0e2c038877f091a031c2168940834b0a0c0bc823a834735ec1a28ed71a1a21d41ba82ab122a332447d41a18a863b5a081c6c71fe103ee7bb90350aa2113c39640d19276157447040c7903a010447640ad8d8e3e74952813880e31b1c7ce8137087e195a037c93100de24b4038893509121dfc3638f9d027219641e78729086a24ba038c06f125a01c4498847107060e1423d8479107a24e420084030b2e034449b91d7100901c6037892d126a1034246877f0d8e3e745a19035100a10bc49b406f80e202b420680c7107a01bc49a40c788ee24d2056c47107060e0449a847708ea20f449c84090ae603442bc8597016a201449b841f0b7231ac35c407180e20e0449a8e1f091101c649a840d091a12143be86011f2a24bc2ae88df126201c441e903d11ee0aac16d83410aee242a038c40d00df12343c3869b029a0d944854055887e0e4a016c04b005e2bd2015c689131500a61378f2c800f01044c94003a222000c014840d000e015487e80610206001c1ef8ced000e00b41ef802b005206842da8ce10eee3f8c3cb8f250a3d01560378ce1005200b40d0802b000e0f7c0378ced0b6a1ddc7f1879700a901be016800707be00ac01481a100e2347c665803109820f4402690090e8a1a9c056806f0396342a056c00707be00ac014840d07ca03ac0768c6904d23152038c02d005600a420683e50342000c328864d0b6a12dc0568cc3039e3efc038879504863e9c06383d5189e4174134849718ce39ec69285ab0b9a34aa063c029081a0f940d08003157d02b6014802d0b6a00ac0d087771fc61e5c7df80ad03ae3302056c1a1005600b401485b50eee3f8c3cb8fbf07a210341f28003159e3e4427087aa805b001c1ef8383005600a420683e503421944327815f005a02b46918d4b00620f4c62c80c71aae13fc25984db1ab203ec66781cf009a33c41348c6d01d601bc3508fe30722320207dc0ad000e031c6ab800300c21f1467840c7815a33c40568029000e03ec667800321fa15e420680c681f702b4014802d1a460f4c62c800707be352c0158031081a0f940d081cf21e231b41348cf0815b00b4014840d07ca000c3c8837b015a0f4c62440ad805210341f281a4805b00a420683e5043e001c1ef8029081a0f940d1802b0062001c014840d07ca068425d8e890e8a3f8c3538797005a02b407d82270b5a360a056c02d015a00aa016c02b005210341f2802d03ae0dec687402d800e0f7c015815f19da33c40e784d7048232f2003c029081a0f94003802d04b634ca016c0071a3600b46978029081a00ac1f281a100060f4455f81d71a0900de2d89088805700ac00380368057001c0158c2884b7) (ReplayFast.packedGroup 6 0x5600a870a878f00541e343f3802a49021f8c0150a210f2600a83c8874300542cf4331802a3faa187c01518350c3600a922281bf005406f4305802a478a06ac01501a90c0e00a90b285bf00542c842c5802a4a22132c0152205095e00a830283df005467b41e5802a460a0dbc0150d2106c600a9118835b00542c74175802a18ba07ac01522f1028e00a80a280e700542594027802a009a01dc27f04c900e61d68429007500b601c863f058a00b412b803901ea01cc61083b919d101ce12b802d058a01cc0ba8c1d07620fd466241758072095c01682c500e603d419b8331060e06b40ba8c2507620fd468241ad805a0b1461c83b107ea34da0bac0030a1607ac0db82ed0c8a079207ac64d035a03d466383b9183903d632280f5036e193427384b50b5a14643ca8fa702ea34548488c9e82eb06dc8308c8f0c9a12d42d684e701ea000c19b832905b206dc285817503de06c461b82c7183101ce0168257036e142c01c800306620cdc31f8645060e0b7c0f58cbd19ba000c19b832905b20c140398a9c860b0bb467e42df88d2118432681ad096a173420342c584ae00b4285800303de00b412b81b7158a19340168257036e2b24198833708ea12243be87d7058a18541838aa919f62b0a162c64d005a095c0db8caf1591099e23a8c3a84af099c016850b000607cc12b8039192e194423484610662193419b824100ba102c20185cb05bd099e01c8c9708d2118432681ad096a1734200425784ce095c01c8c970c9a12d42f183f084cf0b1464b82670af200e400183370652191416c802d0a161934792830515422a9c551900f1ccd0c16322807284cf00b428580390c8a0cec19882671e4a02d41628003066e0ca416c80e100e628048c08aa2858b00b4285800303e5090685b83090371079e2a98cf0836f000c0f381b71959079e00181d3039a32920f2c003066e0ca416c8075153906de0e981c9198106c661c8003183230941988337183a0c1c0e2830e805b00b4324803880eb000c66e8ca9058e33e2039c00300e632b465a82c918e501ce80682c7059631e2025ca3f007b1574533402d99da000c6588d0b007230bc0e8802f005a332c026803d1aa201cc3748e0d21fe19146a7403d9996000c658802f1a16074464a82eb0c6e124c6a7402d802a000c6588c2f005e342c0e886510c9e19340b08c95009601d401686a10d3e3f8c7068fff035a43fc69d8d4f007a09042598d2f09be0e8201ec003196213642698d1f007a352a03acc970c9a06b403a405b9cc2405c02d41ad8bc612d20abc19f0e6103d600184bd097232d203ac3fb1a7630bc1d78d2e807330f40ab81ad1aa600e40f38003087232e201cc003197206b46a98c3d007203d421c8d38807306b46b68d531a32000c65c8c3d19b201d43748e0d0072321a07ac0f50f7d06b60d686411ad906b600a815701ea34640018cb9187a07440178651066e11943238d6b21fe1b747d3807519b2058427d87cd037d055e2528157192e34e20abc015094a0584328864f02ae354c27d84b30362079468041579a32000c65c8c3d03a200bc1d884bd194200b43508e0d058a05da07ac331066e055c18281571a32000c65c8c3d03a200bc328864f08c20cc402e81ad00c206dc0d98c71029234e407a81b11aa60ec42728a95212e28120d8cd19000632e461e81d106520cdc26684cf1d1a35ac47e82c71541055e68c8003197230f40e886510c9e055c0308d3919420c346b682ef08962abc5d381b111fa0ec407a84cf1aa50c360308d39187a000c65c86410872354a0abc1571ada0c340f3c1e71a710c3666c84f302ae35b468c8003197230f40e8802f0c7635ac87f86dd1f4e439c65041579a32000c65c8c3d03a200bc66c804700e61ba470690ff1ad61bb418682ed194200b403583f302ae34e21f9cfab11f9055e6508cd9008e000c65c802f02ae0cec230833100be31c40a480eb1a8e0fcc6b3826b049622dc5158b47023e02dc34544a586620cdc18242c5800632e41628c86893b0d947cb921e8923107c741446f802a08f411c807f1ff104d600a835103fe0aac75a920f026a0c9c905802718461b5222bc333064a0b5a221c169043910ce00a84d72305012600a80490ae110961558d8887db1ce467543e5883e12321f1c1ff04e2099a1f0c47522150f7e20f8f62845f38d41178f2687bb0d2c1378fd2875311d402a43a3851e42fa1cec173038e0754778439183ae074c6cb438f88ee1c7c7fd438581a609921bcc33b06f1038e1d680e2870736b41d243818c9644f21bdce4b19c50de60018238863745647aa42698622487212dc34106ed089e8b38e28843f104c7a141a5816618fc88941a3876237120d0ce290eda110a081c10313a236f20c6c3412209062e155927c820732ac1d883b71e5503ee7a983d71c0901be361877e80ab1054245402384de3f6200ac06f0706008c00a83b500a90056011801500de0e0c1c080e71eb603ec1d586491ba503ee00a83830c923d72073c3b70ee103460bc834524b63f0a011c381002a008c7a983831e9601bc6e283b10c923d42011c06f07060e0401180d11e9a038e1dc8dc281a30e0c1c080230c923d3a011c06f07020ebc6e4806f075a0ebc1c0802280ab0e9c1d98dcf0c923732011c6491b8d0056011801512a100a66168136803b0d1488240158046)) (q (ReplayFast.packedGroup 6 0x4e409b8363234e01dc084803306320144833443386a209c48bb81ff04c20f8c0db8ca7154e157456b437986a209c48bb81ff04c20f8c0db827103fe329c500835107c615e488a8a1112e6199423c8a0a826704fc1f440a386a20f8c2cd835104e245dc0ff8261036613b419480a302660cfc1a18231014a02141f181b70af2329c21983790ed20c240a4861508e21d4c61887db0cbe2b842a88ad086f3283c1bc8a06886710cc61884f10aa215dc56644f1954a157456a443395762acc1bcc55118610ca619483510c9e10cc042827106f213be2a18c3089db0d4419182b10566028c21941b7868a06da073c3b301cd0e1e355838689d7000c86d44db8516136a180c5bf060108861a1822086070cb4181437986520de2273c56321a513960018cb88577084c15d44e3849613aa0acc1592461138639b86e083330c440cc43f186a20fc21e3c331078d089611582248677132c6af430386760c0a16fc67305bd137e2d2872e89bb1ce424444db814a49da26cc16302ca19341a7833e83d707ac1b144cf806a1c7474544cd899200c2260c58303263bda25ecfa5227d03a623b8f4306ca03a47cc43d981220f6225cc093008112ce8af88aa892b08d46fc426582c2058c13243d988c202fc7e3421f90c621fc413887b043e21ba122c05711b508be0b0834306ea0da466c8cd71f99065e30486050929055615c8057893e12c430984b900ae0d9439b875f19c6239202bc55d00ae10ec3bf8ce31291015e2ae819710e612f41af855d0fca05840aa816502be1cbc39886c71f3a04dc09c86570cb2045408886090c0a0b0c02b814b1916203447c915f010e227439184b30a6e09b491888c2832f0c5c25e83d9062e15743f2816102aa05940af81150222130475782c306ce1cbc39886c71f3a04e432c80570296322c40688f922be021c3918537032d015e7ca87e502aa210c23b822f02861c8c02b824500ee084437844c1862e0b2c87b44bd82c2057c7488e251dc9065e0c981971d9d12e6474855d12990e0e0af836d99b640da1a6c87f203a1fb219ac16502be42620d0c43503410bde3108ec883d71cbc7ca87d703d50bbe3d48588845f11dc90d419f8262067a0f5d1a7203244f20f3c24b1da9067e326835b1f9903b663f88ac81b320b445288ab01b2225a03ac2f705de3b4200cc01900ea0c8425b40199c5e01d41a5834f03d603b4456888700322152076c1eb1c5e01d41a5834f01da23cc46a819f110103b60f58e2f01da01d41a581e71162215c151816906263f5432b41e783d6079c00cc19302c2006476d41e783d638bc0f3885a803307ac076807506960d3c25684a70cf216ac00c41eb9c5e03b403a834902c2057c44888d710be05a47528ea30c8635da00cc4ad093e15bc0f5801911de0cd478e41eb83d622ac2c18f270c863c8a0f3c0ed00330a8c0fb8018833f05840af819302d23a3a076c1e700ea0d2c1a4834f070603b447988ad121223540fb82a30df61b4c2308151104903b61b680750696004c01080ed110e05443fc80a9228103b61c1836d00ea0d2c1a6816101da44f40cf81511c2d067e2bc822e81db0e0c3f086d9243e12e43f086d9243e01d41a480ed02a21ffa076c7e10db2487c3ed82a3033e03b21c1c075069a20d4305884286db0db403a41e780ea0d2c1a488a51202233447481f705461c8c362915f02a22062076c1510fe501d625e80ed065212b424f83770cf215bc03a8383199a079c0f54075895a127c2b78643098201d419a8cf0898301d444644bd81da0ca425bc16502be0b5a0f3c1e710fd0e0e0b0815f19da32a40e48cbc86e719942d8848a83d705840af81ea81db03b41b98e2f02c2057c1c18db110a90e0e717801300420e0c25e84b702a202a225ec16102be084c25e44b782c2057c6f78d71038e37a21c1c16102c621ec0a885530fda457c43f86c51f2a053441384772326464442b437382c605941b9833f02a212da076c0011f9a03b41a083830972057c0b081510fe605a425ecd8d1d36072c74744b982a21fea1c1c16102be07a40a887ec81db00047e684ad093e12e42b78e3f0856004c01080e501520d040b0815f1c5e03b46f48def1bea071442d82c71afd03b6717816102be08d41c180ed0977369c6c681c51b3112e61b98f20896f004c00d8021015215c225ac31106cd12ce3a986ae895f05840b292c6894b38a448943379a323f3219ac55311dd09961a8826a846b023c42a4185862215820c1c2650e41005600a834b06820cd4482837681b311dc7bb401581b20d2c19b8fb506823f340ff81831f1e061401f80148307036411a82dd0c02150c7f740d9866e3ad41a58fb503fe0d047e18237030612941f980d90a0112ae02089de894b0d040ff823706960cdc87084d723423f341e48e7f00ba0f7219bc341066e000c16b41eb83d635dc42a41b7855604d4327800306f206dc16c4017802e00340554493a3da464a234c42d1d25119620d848c88c311dc8c9444b811e49ac8af44398d264422214c1ff085110ce0ff83e304e210a61308fcb086608da1ecd28f06c50e2e1c583d88843150c13341a182320682205c5a30b3a01ca02dc3b500b50bbe17782eb1db1101e0078818875b0eb42108761214d00c601883b5009a4612201c53d09fe01ca1fdc70f03f90fd61f484c30749046e09b811b0271) (ReplayFast.packedGroup 6 0x11a432c8085208d03661ba8245033e02c400d80d90506087a06cc2650162006c33d80d9028a08d44a185fd121d08d611a825908263d0c837882c84b341bc4554235846a249a0a2c0d3028908d644a82fd117908be0848033064d067e0b0815f0cce19240cf41a982c2057c0aacf131dce0554759419f893e02c40e184a702be0584297802c81c305840d440b1816203fc00d40b181620a7c11a822f003610bc0b0815f01c200b423485c90f9502c6010801b0516004c058819f053e08d40b0815f1be637b40e28dfe833f006c145827f033e221c04d88be833f008400d828b002602c414f8235045e006c217827f02c2057c070802d057617240cf8259038e0744773429f8bbe057c11a81610ccd099625684a7093e12c448f896b20de24fa12cc16102be388c74c8165049622fa122c14b003508d600d82930522218c754823500360a44117825900360a4411a87d7048a31fc4408cfb10ed091611a848100360a4414988630516215411785cd22c2091212cd07b10bd08d600d8291051621541498863085e08bc11a85cd0f96176407f8469048908d600d8291104e0a4c431827f10ae0a2c42a822f085e05840af80ff06ca1cbc7ca87d7046a096444091a70186092c6d28e991dda37cc109919b1dea1754778425990c613dc122d06f10dd08d611a8855095a127c0af8ecd1c1644f410988811ee213dc2ba42358af2165c89e8880845f03e400d41a99dea3bb46f9821307aa225a0cfc16102be3bdc76681c71bbd05ce742855b1e3d05961d28ded07aa3b2a070c16102be17642ea802d873a05cc74c81cf1d8d006e0b08163003600b413e827301c2166c0b2819f1076200c44a8929035209642fb92148353059441d826511ea4b3448c416582c2058c1ab868081c300b400d827d02a603840a2c16102c60d64426402d803605840b1819f035200b40a28165100620943f4836904de17dc3f987c91f710596016815302ca067c0d48145045e006c256849f02c2004c0af802106ea09bc19b856f01523c4c11a4145805a06a40cf801b02c2058c40f892712ea213c1b4826f0bee1b14259402d833e0514016814d124d00b60b281a9033e107c117814d00360d5c09881650352067c0b0867b1252218c23a848b0efe09147e684e5005a3362122c29f035219ec0af834502520912117c01b04da09d444a892908ea13ca0d4c22f033e006c1a3880306ea0dbc26c826f03510d1e0cf834702ca006c1c1826d04ea225441d847709e50e0e0cf834702a6006c256849f02c2004c0af802106ea0dbc26c826f066e32dc66b856f0152071411a43478036249c176c3751fcd08be677801a833f006c1ae91c482cb006c2038375238905560e38dc0805b071c61e401b8036067c1ba8407005a067c1408375095a129c00d81550b560594117833705da2354440819312110bb61a382ed05d6414c0a684c1109d0cde1ba8d17066d0d1e3ff88b507be241a0cfc01b02aa19ec203819f1cee20944ba849108e6258a0cfc01b02aa24a4493880307be22f20aac347005a0e0c0cf8345048a05541a38383005a067c1a282450aba244a1c1c153068f006c016816102be0dd41b7828109b2101c0cf868d0fda0d1c42b4165895e05921a3c87f1eae209a0b2c16102ca492200dc01b253a00b41448152857705840af81731b4a36142e4824b1bbd015e1a28056803700b4144801b12520a6e1b287311f3a0a6a00dc02d05760a241a3801b02a50d1e401890f16861b1c3bf83a9123d006e144801b0fb61b1c7ce86570c020cd425288da8037247c21584a7003611d43328579200e102215dc3650e623e74016829b8cae180419a805681db116422d8fcc805b12b4253849f02c212c4076856b05360dd41b4836f068e00b43fc81a909b20cdc7e6882519b2138c25787fe83531fcc009815f004232dc68b80a918ba12dc15d87fa805b0a6c1b7836906ea004c010802d03523f3405483ef18b906a644384ad093e058466c84e51a32071442b828f0ade06a4469402d81da12c424f84ad094e15ac14d837506d20dbc1a380bf070600b47e64383905a004c01080a9011e31721a3cc6f18e23f3214dc15301db03b40a28013004202a424f814d053622548dc91bb121e150c2158cbe828b053440140ed86ba0a6c1a381451cee03b463f882481db0d1c1ae829b028a39dc7c380ec868f20647c388a4828b004c01080a921860dd414d85cd0bb2178c0a28347070620321a3c375053617342ec85e3028a12e402b4145890246644018895117a412448791611d26051422c8fcd09720d1a27bc59724ad0cde1ba836906de0cda279c41f1e7513c67ca846087673cbc79f83b31e7108d642a82350aa63822260c1611072209c260883087070d943988f9d22120e0c3fd44ed8fae43cc72744eb82fa3c0a219d0cd228e19a21ddc51500d20eea1bcc52d221d0ca608480510cf90c9e02880770d61018603084ea863318a4159830884c309cc7e540a38296028a0dbc4750f69028e1a8827122ee07fc13081b309da0ca40518327067e0d0c1f18579194e090c0db8a03222a2af407e8abd156e11f4432886101ca048c08f83090c2a197c3ed87e10d8e1b6409c8137234e01dc82f41b786f24454138835122ee07fc13083e3036e06cc2768579194e10cc17180fd227a36243f089730d8a1cbc36c885910ba))) (q (q (ReplayFast.packedGroup 6 0x204433b89f321823e540a181410186030480582a98d8e3e741a34081821a0aa41cd40538b32014c1ac82731fa6468c4c6864d06863554040923e85530dc4117810d069e3554408820b074227cc7bb82a90a8639d4086834f08fe19b44c88243045e0f1c4e492b703263b9c06c83131f6626fa1e3c46d02190aa614f8c310cb21f243e98f950d32050c0a0813700a2030415443a1821a04f41cec16b02a50e6e7f389b2845f268c11789d7073217f44f991b913c204341b2872f1f2a32cc27b422f934608bc1ccc47713e108be11789f313e20dce3498fb8845f05ac086c81106e6082c08689f313ea08bc4d983838b0603f489f87db0d8e3e743f086d9234e030c0608347853e04dc09c90350553042401990ec821b27d411789b308fa20441a389d706ca34f439787311f2a1f5c85491a70cc6199406184e90492161417a86fb021a17cc14f86570cb20cec25f82a8868f0dcc1448343045e26cc4fa847d068e3e543eb91a70cca09240a382f513910d1e1b982890d8a1f241a3437393ea08bc4d989a303ee0dcc4eb83650e5e3e5439182f52152469c08680c301820a7c1b287310d8e204491a908702721afc04a868286ff1c8c1508d8886fb154c325913e85eb3e543eb82f50e450dce4d1822f136607dc4fa847d06e63e543eb872305ea0a844e483491b110dce3be848913e10dbe1a082df8556343416f4347868604e432c80850a8608f433c8e5e86770a7c1b287310d8e40dc8748139026e14cc03b8da1032d08be4fa8347137e090c23e88110676275c91a8365206e1cc416486c71da63bec117921a8677090c4088c4313460cec4f9827d069619e435d8f07064a1c7c36287c9082d06c60d88364868f27c44fa83471346090c408836f13e60cee14f8fb90aa61f243e98c311f2a1a6404a90a9234e0cec09b436f93ea11f41b7827d06e33a1c4eb436f93ea11f474389d7069633ac3be85a5038227221b5c0c702a50d1e1218811002a275c1b2872f0e623e5436390a9234e08bc09c433b82120c9a117c29f045e04da00ac26f00290cde77d911702710c161908d8885bf1f6c7278615213d0aee1448146853f0cec15d834712560cdc14f42bb860a0d1c15d82df08e60d9448d430d8d8a1df43e48139254a122a182c72f060a0aec1bf837d0eaa11cc94e8305068e0aec48d895f02960c34409434d82f2447a1a3c14d060b0aec1bf837d217611cc182884685bf0b7c15d4305860a0aea19dc2bb06fe0df423a90ba866f0aec239847512c90cd6216908c85770cd4490829f057625c423c8958866b054440d833706fa0dfc15d8971066a1d543628139010a457c453834312b2114436d921f234e40f446780b512060d2c1378e7f063210a219ac2bb12e211f419b43318326076a15dc2bb10360104475855d129d0aee0a5884b06620aec14f892085770dfc1be89590576212c23d87290da6256433a846d06690aee33a816b029e0aea19bc14d10950cd681e8902866311ec4ac432f881e122a18dc6d320790c3e3b58444861b3a041f2430586fe0df423b90ba85bf0df41bf90ba858b19ec00742bb801e206a14fc37f06fa3484228414986824082013c2ab258a009c87c40d581aa052214dcf411bb2072c778426183fe0c8c158823904c200fc00c426586a2069c65d826284b30ea412bcfdf1685017e02f87bc848b09b465342038a4a05e47c7833b18ca080c307801a847f11d423b8a80846b084425140238ad2008a10fc4ab171507be5ad8cfb16bd06c639b875f0e5e1f5c23a837321d1060e2a890e88027004c0c141ad8026100a0d4c013081504d60098134833f004c237417580260f1a0b2c01307e1058e00983c882c3004c1d0415f80260cc20a2c013061d03ee009830c81bf004c06f40f580260c1206ac01301a903b600982de81c3004c16240d98026095a054c01303dd01ce00981b080b7004c0d64027802605d2010c01301e9006e00980728033009c009c01900360584009815f0c9235da00cc1a90027006c717805b02960064431829b0fda0364440801b0026008442a80a9069a19cc24a40d98032218c73b887a8163104c7b1405b904e0064431857710f5006600d816302be006402d8343010a13bc11c405b8036058c0af87490031015e8aa80571dde071c6ea405783aa07246d14053865e118c2a0403181360f6a00dc01b095a127c058819f00ae041407f80f901b20a34141827701f615bc00d80e502c2057c1f480ed00b6250c4878897117e0d94397870500623bd40298eca806307dc2a785b1049e03841098d9700623ae2070cded1af21334701405b87d2057c0b280e100a60f541e88e0280a739246ee8e091eb2014c02d40fb893e004c1cd40ed9c0a0e947218f531ed201dc264821301f6133a06cc01b020a015c0cf80b1094e127c00980d9073214bc4348f5506363d941db8dd281b3067c058801b020a015c253849f02be03641d28d9710d20ee42978ec681b3067c00d80ff016212b424f80d906ca218c1b4836f050e03b42b7846881b321fc3988f9d0d8e3ee4033865710aa216c300833480af03640cf801b028a087c141886300ae150c874886280af02940b1815f00ae08fa10fc01b01b2127c25680b10ade10b407f849f002632fa0a2c0d9033e02c400d84ad093e09ec146828706e20dac43f885510ae15bc076855303ee) (ReplayFast.packedGroup 6 0x5142068415029a07fc1a1827d045215a40118239014e166c7db8e1107b908a6539816b18862fd20a2c34304fa05340a28403091505162388f0f0cee453205cc081028a003c6038675181202e40a68c43150505160408145029a08a420f8a851b962c9a12bc70f095508a67108f0f0732122c3be877f1f2a1f5c3638f9d22be04e409b86590cae22845938b29010e02342a685451ce2469c854913d0be213a405d810903df127c2554145868609bc110814d0cea3c3c168877f0916107c5428c43181503c68e280368167095c2454037875200dc05980810cf203c45b8814d150602fc0a28b2503ee457c3628f9505e2464c90f8bb308e244bc6044145868615a414483771b020cb46048131847a125490f40f18102053407881ef02622bac8b4841b16b504c60a2841b026107be0b58f0e828b29a423086d30d8e457c58a4131891645a43be84f1144103c633c83430ad20a2415d8d8106ee3c3c196823d010a04e436286c71f2a1f5c3bf848b083629a45d3846103dd02ce0408b5317ae02cc77e8a5c816700dc1d480b301010196142806481672f5c94e916f016645b458540b3979e15745c180b3004f0d1409882ab06a648dc01340b397ae4a745ed8b5308562e7c0788145156e4a840c980b31dd905165cf8bd7253a2f6c2158b5301e22adc9508193028a02cc76a414597ae4a748b7842b0902177c2e69161016a02cc2458eeb1dbe1e040eb92c881e315a4215852d050a17a42bc8e670167106c5df4037875202cc0a6808101e20f441f8803716e24abc60340378102053407883f107a211f401b840b07b62dcc4ae80bf08c207dc38a86d30dae3e8c37d8f9d0e12161c2c285f30cb209342ac82f3098100de0a680f101020fc41e883cb0416051401b834906de355411483c707932e4c2ae8bfe878f11f420f92af1e66399c2458b370b5e1df43bf878109da1b1c7ce843b0de6064403381da828b082c1e58081218600dc1b781451dfa2dca0a2c3cb041600dc23e841f255e3ccc733848b166e16bc3be877f087613b43a9866f1e0100de23e814516e625745da80bf08c21c543698f950db2187c30c8f9d0efa1f8432b86590916199425f80370a660ca20a2c47d083e4abc7998e670d3a39c424588c7168e15342a2857f016e18643be82f50dee12b2078c0810cea003c0788144845311bc56d4145878e0f6c23b8b73164e464c842915e81e319d41a7847f0cda0514320913308da0d0c6848377086602040788b73176a2b6c0c98fb31dce0c4c5c940f188de08a407883f9044a0552114c229005903c614d80f1023b075c08e40b397b22f5c040840714ba10a41e4835b01022f5c20f83d91e2a1d2c05943d981022d4c80e8b0b07b22adc63b8b9f0f062efc03487b287b30d6c231862d20f60c6418480dd01ae0f64158812b0031118e3c18bcf0aba441c5c143c997ae02042038a5d0852480c14e81c317b2020420f83c909190f6631e852b0352444a1e4c0811f02021c0468bd9203a2c2c5a989170efe1e043638f9d0d6e1a5c09b86570cb203cc30085430a8a00241e48b83096e04440cb84b90b0214342dd43a981020f64231814d07522dc45f88a8316861b147ca816b10f90ea6040816b07522d8c77e8a7289b34a345a143a9882a095c1d48a8716ea024405f8f80899f02440478b1a88c702045eb8b53178e10542318f4714b9118e5eb808116861b1c3bf83a9253a2f6a1ecc08108c6301c5ec8b7317e610540a683d91509118e04084cf029a118c8eb8bf088df2b6454c8f5714150fc61f88a8287a330241e88a8688c711bc7ab8462899f475c5e344cd896e065a264c64f20091306312877509490ca63d284ac853f0a7c1944327853e0c9a0cbc29f032d046e14f811a89730a7c73744b7853e36820acc29f02b112ce14f868480170a7c00544b1853e1a3a257c29f0cf912b614f875689570a7c3b944a7853e1d0a252c29f0eb1128e14f8788893f0a7c3454495a36e1b4a15dc343057511be5b991d716c5118e54291d714e5116e305865a88b30a246c04451853e10545b18bf5127a0d9423a903721d21cbc25f87d70cca198c2c38585006e17c43d144458efe1d343c3442997b62d4c1ef8bd8882f0a8c7b3440b8816107c593440b96522bac7b18b26881302d427b410d8ce60432203cb531eae2f62074c0e90945100e168877e87e328d454283df150d0fbe0b58c0887b711dc7ab84f315d50f465ba8f5718150f1e542841f0732288423885530d2a15e42dc420d841a3aca1ccca2109e62a12097d21f017e07dc38a8615025d0d1e37a8fb884c301cc13040318ab600c20bac47f02890206040898319de05d44eb839913460d1c1b2873121d2150c81b8601078e0f263638139010a0d146bd829d1d750516336862702890f1e4df855d13d10d1e1a38081253a260a1ccc17513ae02044c1834706b617f494d89f2868f0d1c4fa847513e10dc67c5910a868f27c40ba8370845f45c41f04175810205344c1408187320202086d0250b2e189c625807302ea149c2f2408193e208bc1a389b303fe04341ac83c713ae02044f991ed1eee050c4f080b508fe394486585a904da1ec21e3c347136608bc1a1826f05a2402a1a3c22f041620441a389d7010227cc8f683651efa050c39883a180a20e6e06082a881030204339810c868f0204117820b021a)) (q (ReplayFast.packedGroup 6 0xe1613f859b070914a61488de488d7130c235451d818603040f745198a0a2d92289caa305462ac227ec125256a40f227cc3750459137e3e787de897b09a459243d782d228321eac109022e0c9a1c5c47d0c650e061348bb8825b044c096433588fe034c2d48334866f10441c5424b980a12f45b541eb84fe14b48bd41d989be0d8a0b7c1691561025e0a58a4681170e941ea8eac80f70a44719401d80f6022c04b801d175e2f241b2872f1f2a40f45f8401d97920d9439890370d8e18040b7801d171905be7148bee812f2f245fb85fd1639022e0a58a7480f701ec045814b14bd022e294807b17ba40d43e487d70aa211f41c0870d0af22d54069808b07c60d447b68ba0811701ec5ee90350fa61a648be8b0c80f7052c03d8183151101ee294808b0a3a082c0ff82710306259c0b7895b176e0cdc82b80850cb2195c7e1854900f62e5a045c5290296197433d80e50a32025c0c189670115025e14180971a7a47bc32b8659027204dc300854307ae02148ec823b172e1b941648f30812f11f407284fd1196154481a8c310f921f4c04b8f950d3242a427c814282df2b748378b2b0a6e09c407081eb062e2e5a045cb7715ba01b623e836523de1cbc3988735027204dc7ca87d70de6022c04b90a9028644f4727810900a20a7c2c385850492092c24f800b0d3e1bec17a85f309561be40b7831703b60764289806c8a6f2edc9668c068a3314dc29d8519165514ee1b8847d05fa288a29bc51915d905f6295817d03e5080e14182028a63283418a8a528a5f0d546cd420384061652286c1f70a1914a6294852f17bd0be615181110c0a0b2430486fb05f207ec0ac452f97ba052c52f90350f923e542fc818b0cc114a62948183181914a60a581831512301c2948bb723da40f2294cc030aba062c5cb451f9f3a40d228ec05921d10806100911c81a30a0c06843bd877a15f42a381fb0a75146e2aa917c82bb026c586415b82b6057439145198a3241bc5aa451985fa41bc5ee45179b8e074475b45118df2002a0d7c1af1d0914360b9913b0f9114262cc898d0c5646ca272ce7501b10b060fb82c0898f1e641b1421989ca40f20f5c631252905de900872f19910266282855b03ee1b4c7ca86d90dfe3e7437d872f09c2086410b9125054a0d7c06180c10132131c24f83150dc605da0ccce29062e1f020c2c621030901ee1218311096a07ac39781911f2a0bd40cc91a700f6187c3438196821b10bc086450586220a8c0abc15706bd140e87e8501816a47e227fc2711f9513f623e837089f310cc09b411b8212046a27ac433234d0fc61f889ae89e3160c89442d588ea1b1436386cf0fae1dfc3ea913d05aa122a277ccaf0e56185c30e837888b30d0c22c44e58db21f8430842af8ce61664157904d247d138e81e8afe89ab3ddc58744a581f21da21bcc6f909490cf60d38378846b188465741359d52415c17a82350cb10386070833d0269133e20c848c80c310645dd403b84fe034c2cd84051f6e018401d427984f2491a25cc27f01a612e2066c0c9019a0062024c0030091130619082d0897310bc7c1449b81a6166c7c143f7882610544db42c18ab645f404d86c50d9635fc39187010581086e3658d7f0e02180410d816707ed125609c808505b646a411e446f8d4a17a20f3c1e71c61118e7428a12883b29dc20c8a64877710741dd40758c2a01d20d6d07303590f262b383c882570a14095414986920522122c1ff048901866988060826b0d1409a44518cae17c409c8659012e022c2a4855703dd10ce084832688533a1457f41b98372199a205c9e513ce160c4d741ada07606b2024c1ff0091101e8e8877e87f30754752433f8b06032a159c3911bb1098629e84f50b7e16aa0d9c0bb016e127a024c1b304c2012419f4261856606d4130429b8d5613520e4c3a5039236ec0e38ede839307446cf411d853604746e081cf1dcd07161d281c903a6071477541c99e6e072476f43f1883e10545b340658a5a01921f7ce7902710f961a28fbc87bb15e42d343db97aa38a45c443d988761dfa1e8c3c1085610021e4c2850a5217a21e3cbd50aba2e221ccc39913dd0ea68d3925522790e662ae89c286af05ec1d2433b83fe09b411b411d823a0a6a0d1cf5b01ce068c7a540d586ae035217dc61909550bc694c921e825b04b4360800a855f06ac2cc83590a5a19cc83b866b0c4e01ca095c52d025508a625f80b8828b1b44230405588c23e543be847700a9014e24d904e8047014c1ae802281e313a419d405382a633bc029808100822e442ae8bfc80a7008c0298153010203c41b28f871e2e11d494e8b2881e30204078929d06ca051439b875f19d630020a2c55d1e2e11d45ca40f1841649a4874854306ca1cc494e80f1206e18041a286c7027202147d9920d1a1a0ab41578c1702be03d421587ca81e3114407840b986524222029c0230102014c1b287370ebe3e1c1f28b2680a7008c02980b9004503c614a8bf4817302041b287370ebe0f941e440a782b20bea029c365006f47943984023810200dc07880b90046014c592915f0d8a3e5413e834b1ef60c940a68a83257a469c1f74053804602e40a68a8300a6310c60440538cee014a011c0b9004609f40a28081083619e405387790a8646ec58a414584fa19e478a842b014f020405784cf1bf1008e05c8081002a) (q (ReplayFast.packedGroup 6 0x5345c483dd170508d60a689bc81f745b45794093890243f41c383d08013052c0a68009046a024a079c41f07c9024e07d802280130534049839f046a008c239800913360dcc4ed40098ed202d4004841f08362f0a004c473090e22a43be877f0f02224c58784d516121c1436386b724be3e0421a813701e642ec04680870226002429d4235a53a024e0a5809281f708d46714093829a0e7c04980fb13ba2f8420f901d162245bc1f2c48b046b3ec43bf40fb81f6008c0138475046a08bc4ed423587be08d45d140fb81f6266c4ed83e10f8e1f6a07dc47507be45b45874093873e024c1fa8023068a338c3bf86c71a1a0fbc1958333055a15a41f280fa87eb2c444ee8187a2be1b1c3bf818681270e7c049802700460f7411a89c487bb16b41d2ccaf0196185c30e85850749024e1cf809313360e8401140938126008c1ee847522e232bc67d86151fb62bfa1eec47522be0f740fb9169086e112a1d6c4291735055e2bc815687530d148e543a588ea12243bf86c722da2d0c114c47509121dfc7ce80cb04ce195c0128228874307dc67180cb195e099c3be877f0f0e161431085590e461b1c01284ef021604da1cfc14b03950e5e038877e872b2dec67d8b4a858f02941458106857f188467d876f1ebd0af618a83fc853745c467d4263a2da2bc2125c17906d9084e2038ce2839f3ecc0ba41cb9caa008a0c4cfb301d9061e671802282af02d48954133886202942b4813309b505561818262829f3aa487786cd1df504ee21884a0820744c46ae85e680270e5400940f1874a44c41fa40138026198201cc3550c5a1d1a00ec2a3032640f40928de28027052c009801d172e239c0728a470072082c1388b391722025e23d808b86ca1cbc3988f9502860e840a04039803a004c5cb85fd15f100760a58013003a0a0c1b28731087600e44248366803b0074045896f04e20e7c0098c03049629f2045c96f002600741b2872f0fae3e543988025007230345448ed32152393c89e805101e100e61b287311f3a44241a38b1e803b00e4009801d06ca1cc47ce91090d8e1cbc382820b079603940128c030cb2195c09c81370a8a1534302803302220b0c3918079013a1aa425784a30cfe06742c08253018629f201cc013003a0cd414b40138072004c09e8096802700e45c28013173200745238beb086247bc7548139009f3e543eb808508be0ea201cc14b002609fc00e843105220a2c2d683cb01ca013c586891d16aa2f7c55c8a5f02d207dc23e808b08d60e9421387630072040c09d854b01122f5c39282bd17a100e600e8013009e0a4455c828b161a05a421880e50796247413f8b5517be022c2358038811707dc2d685430b86176489882171d9a1c042c285870fa2022a027c291009e25bc78c4103a26a0afc07b404f862e0a2c1cf804f163d022e2a191310caa0e943028609084e1d94256404f862e0a2c1b08731003a10c4148901b0a8611ac0b48317003a10c401cceb30bbe00e2009c673003a004c13f8b3908120a2c57c8291254e07dc5c28aa3059e2df41af81932291004e148801304fe2a6c1458a9325522ae4167851302ad004e13f801d08620a4414584a5009e2c345aa816903ee004c2358103011503de822821681174a9c14882cf0115004e2a185c30bb215942af913500263de2027c01d08620a44145804f08d603dc081c5df04fe00742188291053503de953804f062e0a2c148808b02d20f5c25e8b00811700742188291051611ac759404f862e0d848408730803b073c027808b003a09ec1468acd15362b7456f870d08fa053c506408b809e073c045801d050e09ec58e8aed16562cb4386847d029e288a00ec04f0039022e02781cf0416126402c801d04f6022c07b8b8d16722e5c5cc84f11d0903de1058059093205a41ba8eca8117070c3e18d5d0395013e13f829105260a2c02785df0baa35740458a9315462b3454d84f91d0a156c0fb87c922763b2a045c28b0522013c6ae85c90bbe178413f81551fca47d2027c27f05220a4c145804f01162a4c5518acd15361434742408b8116059c0e981d11bfa376487e85d903aa178c0e881d31b9a37640b38dd109ca0e9c28b86451bae0e5c1638d7504262be2045c547062e2be45c684d31671013e13f829105260a2c24784f90a9e013c04585e3023a1f0c759408b85160a4413f8293091e13e42a7804f0072130c0c48187092e0034803810309c9013e0b4839f163d00e6148827f0cce43f42d680e51d663aac6c783a500723a9c2ec85fb009e03dc6f5808b0759153e58681690a8f2c342a38bc88a93017420244f995262ae46a48acc872b0a4c27c41cf872a0dd42a741cb839e072c0e681d71b45072e77781cb1ba907562a481d503a2074c6ea41d59b7e075479e454f872a0a4c11645499d5a3b140eb8d948537199c2cb829a872b0e5400e41cf9e7a36fc0e78ee287af0f5c51144e5962e2d740188be2872b15242ef83950a4e13948124549820a0e542cb86730bc90a6e87e829b080900e601c83a48a8f2d54269c1f702e5123e57c8b8d1a922e121d9ca2307ae291a1cac3950516007201cceab00723a9a1cac49904fe170c148848f209a0b3c0dd839509a6454c2ba439589320a4489885d50bb60e543338aa315a62b1430583b2807710bc01d453d853e43aa29dc727096514de09286210899) (ReplayFast.packedGroup 6 0x40f45ed427986b21664339912304f214221fdc3f906d733bc1b543f9853611dc244877f1f3a3ee42bb83f913da05445e943f988ee12243bf86c71f3a19642bb8137027208447428fb90efa0ae408983f902a22f2c19a8be1195e032c213820487f3276c1a0921287ef0cd453943c386820fda14dccef01ca0dac1fc83c308ee12243bf877d01ca03a41fd802308020aac14d83511b122c42200c47709121df47ca903d0efe3e746f08b051606024420f86ad0cae12fc03e43fb878603a41fc847709121df47ca80e5004640f471090cb15fd0fe66e583c381ca33bc8e280c7078645b480e84751c422a321e1c0c719de287c4158a2523ae107c246877f0f021b1c7ce8751027204dc32b8659010e10fc21e84bf0c0615141fc83c3144e032c2bf825722e90fe64fe83bb14350e468548327234d06ce0d981fc85670e441598dc087230e446ad8eb2872307441c88ec687ef19dc35d43c5979a33ec5cd407d89121df47ca877f019632bc8d390a9004a14cc2748617088e12b485d807d0e4d0de62cd84b8840b13a47ce86570be203267ce86590cae009439184bf0a660de2050ce731311020e10280c9078a028404143f580060b621f7d0950efd0f0e33a83c2841f083c0b243e19e360fe46da43c38682162a1cacfb922be261a04cc099207904b6096815100450bee380914282bf057c01042df8a4617242ea83c3003500862f585ed0a460082096c00905be04b4011839505f615dc1f043e58b2e17b21f0d06f14420f761a2828b23b90e5652e8bc708ee008c8dc8b0b068a0a2c8e8900a85f704b40048a730aee2f1a096c2df01e60bec2bb812c858f19cc21883c109ee165c23f90251896033c20086270f7a0e52096c917004610c423b8bcf0da2050c0a080b5018613dc5ed82c7161611dc2448427025a1dfa1cfc1f722590e5601085e486db02d48c042fb85be00240118a5d08620d9487487310a861b1c09c808507d244441b642df80120b7c5ec857715090b7e079800905f615dc01180e505bd0bee52e83650e6e1d7c2678a6885bf245c0c4c4771b264604244805101821dfc7ce818884c717f4045423588ee364c131918083133ee4154406188260182079c009017a28a40798189166208d417d815105bd0bee22c82bb167a4b3459742df817a26a459d82df23ae2cca16fc0bd13522cec20f8235001228a423b848b0efe0b7c394843516690b7e00480bd145211dc4d48b3b083e03cc0c48b3109161dfc3638139010e1ab42a282350efa3e5481e8b2f06920f2c105875d167a0fec1bf4235817a2cda079c0bd03122cc457180f302a226a20c4c0bd001215dc514412d8d8e04b2079c0bd0012372c51440bd801203cc1a083f5017a06240a883e08313054411a81890682008c17d82df259a2d1217dc475086a338c8b89181019632bc13390bb0efa1dfc1c384e90c2e14d403e8f950d8e009471d83951686153412b42358312054423a8341004608d4245877d0efe1f5c67d91cb1455062651d8b7b02a211dc01189b9083e122c3be83871f2a40f45a640bd83120bec0a880bc85f7054450983dd12f645a420d8a2e8313101c0c483ef15d106260a8834107ca11dc8b88189227a393c2748885132a2bbc20f82d50af6122c34e8f33027204dc1c3854d0066044c1cf81b305f50fc61fb83f0880f284c51d8a3908ea13cc0a8897a87eb03cc1a78675039e03cc33a834f04b6054494d8187830e0a621cfcae5135640745a54187830205d2079c009030e03cc1cf857701e600240c38407073f28b48ae83451cba2cfc1b3d1cb2015084e18a921c81e700240c383670aee0d9c1a280f3073e0a2c1098b52873f039445d820b16ae062c59f812188ee12246c991810efe048436382a900ee04e2079c36700460fd40798673073e2d42079c367135a11dc0794367945a102451a8ce30efe1e1c7ce869b0cae1964300854318ae0d9a204ca2d068a28d4671877f0f0e3e7434d86590a863ec410189ff23963324515439f873e28b21fac12507e9061e0048187081215dc5ac8b5115ce22ec23b8b5319c610d41338caf23021df43aa855b0ab2152c30b861d00fa095a213c47704ce12243be877f05ea1b1c212c211027110260048187145a101e73b8a3a830f061c2bb8b5319c61df47ca903d07eb062c59f4187945a061c50985fd147219cc51a8ce30efe1e1c7ce869b0cb2118c2a18a31086214a41b3c18b0f4e0d9a0c3ca13030e25ea1eac4770efa1dfc7ca86c7246a3df40a183d502710fbe1a083e588ee12243bf86c71f3a343409c8f050cb10f86144821300450f7623a816b1475098e8b5811b80a2046c09b40bd88ee12243be8f95017a098c23b8e3b22da2bac81e8ae4873f4964226412d8272022409b803302590e1e3bf829b8682472a131c349084908d64bd841f147106264dc8af109e62dea05ec263137100260a58009073e02f40a68b30817b05344d680bd16b211d48b68ae7004e008c14d8b3e817b26b405e8023031211cc079c0f316ad02f64d68ae7203a4a745ab4009829600241cf823500120e7c0118387029a2e1c239841f09161dfc7ce86c70efa1c1446c91d70d5a04dc09c86570a8a15340198087170210d439481130c061c3c39384ab0966160405e819d833a094a1c3d29d00120e7c1c3814d170e2e248b7841f11060f821c3c009073e))))) (q (q (q (ReplayFast.packedGroup 6 0x30429e42bf88ee0dca12ec2bf0529025607d803b012a097419f847709121dfc3638326867f28f41b386c70efe338c52e4327864e2c247148af2864f45f409b8bc502322dfa12ec577012a03ec084825d143e46e45384109807628548378a40812b025427b810901f600ec17a847709121dfc3638f9d064e38a45e98fb916110c9e23b84890efe3e7401d8b871f722bca17aca3d0aba296a084c577021203ec7408ce304ba29ea084c57701e303ec01d8e8119c6291204ac0fb0076025420680f122ba12243be877f0fae1b1c1ed810906ce44f42bc8139010a0f043e5842107d504267ca80e5007628f45c08af311b2469c85481370272042408b832703ee2e0c17a83c481e303c42bb8228857f447c296846e845303ec114825d1501072619f839081e303ec2bb82be812b00ec04a8431091a1dfc36381c91c8a38a409c808501e20a56148810681e32c2455a816901e1072601d80fb012a12343bf86c70efa1f5c2188295147a2e2489e81390af20214083827f052204ec54f91f503910afe01d8e771495025607280fb007612343be877f1f2a1f5c36382bf1c8a0f6c1b38e29027204dc0128bd316120254088913f07210d9e7148a5a857f12343bf86c70efa1f5c7ca80e501f600ec14a8a3d17122e1c57988d9215244fc09b8139012a13d214ac0fb00763d0c14a8a4a845333ac1ec83ec83f7107c14a41e1829a2d6207dc14b01f611cc01140fb83c20afc114814b01f6078415f81fb09e6053494e8bd2857f078407d814b004611cc15f89a109224a7459042bf9f0e4a742fe89ec8453053458441e18aba08a207dc0fb029a0afc0f084751cee45b458441e183c22f5215fc14d01f6052c4f78e7713a907ee0a689d483c33e1c59140fb829607840fd8475087203ec0fd422999de002207dc475029a00ec07d89bc83f700ec2ae814d17110786677825d0011063667d8f890969046e1fa92b08143049415f403b83f6078405082b90076063408d812d08e60024244877f0f0e3e7434d83651d0a3ee452c82c714c107ee050818d02360ae401d812d001202f423982b909121e1c34d83650742298a0f0c2b9007600240a980a182a20ae401d812d014200240c6811b08e612243bf86c71f3a05ac1ca40a1857200ec096847309121dfc363818d0236002405e83a10141063615c803b023600240c6815114323954096418d857200ec004815302360ae401d800912f20d040c68a270cea0d3c71582b90076002408d812d08e602f4244877f0d8e3e7432b8d0d239604e409b86590c0212fc1508a17011a021c16e86fb03f6078450f8603087e044c0ac91111dd107860f092b6831b0ae401d812d017a0f7c1d2411b831a046c1c382b9007604b42398d93091204943bf878703163e7434d83f706ca08a416383ac831b0ae408d8151070e00ec09684731b261224092877f031605ac0c6411b870e0ae401d80bd025a0d9c171811a84cf099c2ac807c823711cc244877f1f3a1b1c3be8d93023e460406081f70272046c04a86570c06101a1e2cd93023e460406083d486cf0d9c1c382b9007604b405e84731b26122409287870d360d941d08ba486cf00ec1e28341057204b42398366878b0e1c15c803b017a04b477e8d93024a05441d089ce870f0f140c583c5070e0ae401d812d08e61224743877f0efa0aac5888305860a472a1c3c2b9007604b41c38ce2878b0ae401d812d078a11cc6c98489024a1e1c6908afe878b0ae401d80bd025a05441e243f788e612246c98787024a1a6c1b28c1e87ab32bc30b8406878b3bf46c9812513310f0e1e28bc685371f243e98f950d32050408dcf950286056c08d42298efa1dfc7ca8f9d1f7208165d1903d17b106367ce86c722be3ee44e6417f9c362e92090ccfb14a900ee677829b0076048450f817f0b5a43ec513847522e2199433184e908ea45c4332848904ce1dfc29986c71f3a04dc09c8657087a180c8ba83cf045105fe677897902a22864512817f0362289a0bfccef144a248c67789791eee0cd450e4121824205fc01d829b04860ae40c684770786054458891710da2393c30a90e304090f0e063899a824315dc14d803b02fe11dc12184890efa1dfc7ca86c71f3a04dc09c86570066180409081511622224c584836b82260e420bfc03b053605fc15c83c30486063423b86d1224608162718b0a83d714ac815417f8536090c15c817f031b11dc24491811b261dfc363802507aa046a0bfc47700760a6c244877f1f3a195c300812102a2135419a8b068243269c3f8899b024206344cc403b83d633bc10291b906d60fdc01d8e8119d629e424484710782448201dc3f7040a0dac0a891b903d633bc52c8a6322ba10c413384890a861dfc3638f9d0272195c042860107d20b746c3817f00750fde87d820486d70dac102c1eb053633bc8dc820502a20fe41fb90691f3a3ee473b8a8c87ef33bc0f591b9053608141fd847307ed0fee67791b909121dfc7ce8fb9066a29da1fcca6114b2154c133833514c508164c38fb90fa61d7c671808083d70fe423b84890efe3e74363877d1f2a0ae409c813722fa021432b86590c02150c108857707f6054413f82dd238609e420081eb195e032c8548109040907ae5e68ba5086207ac841440788ee12243bf877d1b264604012872300a21442200c477091215dc3be8f95084e) (ReplayFast.packedGroup 6 0x29c17c8623024e07ba0cac41f088a122a09fc06f13a904a6028806382a60076710814d007a00740288023009603cc03780bd08e602cc33a8d09032a107c24586ad0efe1e042a2854d0d8e3e7421d81290de604e409b865700ce04fc0468087022218147988393152e230439e84a3095e143c03181de832b05ac0fc404b81e601bc02889b0803b007423f8051007a008c239816b069e19d42368d090336073c95b8641028a042c20f848b0efe1e04379804b023a06540378a00828b11cc0a2401d80a200f4011801d05ea0bcc4be42f580a201bc4c0401d80a200f40118473003a19d423681cf13761b4481e401d80a201bc33a846d1a120072179c675039f0d3c0e7425fa07a1b4c3638f9d0929091e123825e803b26c44e3801d131d0b7e1a1828906ed097e15184fc846b09cc7e9420586461c6a00ec3130039079e2cd838501a638f20edc16722220e2410b417f9f2a1f5c1bf8143049244f2030c4830a5d01460a8804d807a014413880d305ea00f40288271027644540ed804d08ee0e2c01e806103fe11dc245838f09821dfa056c0f30aba2d42028c0510796076c0268477025a039424484770efa1dfc7ca86c7021204dc09c803302b605041938142812b3e543eb84ed234e140c89e405180a2076c01e80ad00c2043404a8bcc815b013423b81db21823e54028803d01ca02b40bf810d05be0812056c05103b6013407282df007a01340ed847709161dfc0568be1072a062c5c340ad8516043403883c680a319740ed804d08ee014420690c10fae08fc1e18095881e02b412f8bbe80a301340ed8477007a0394245869d0fde399c3be877f016a13a47ca86c71f3a42a40848051046a079c5e58925012a2f620f3c579051610bc71e81e680c301845e5840f17850b7e23b806109161dfc7ce9035169e24340c4423f9f2a1f5c2768143227a325c280423588ee122c3bf86c70efa1f5c89f80f311762d4c09b8139023e04540e4422f99c6111411a41f981e615745b641db8aee01320e2c0f30aba2dba026c04d029600f40ed823f05060a2c530827105e63ddc52c842d038a106452b41c594b600f45018a2d044e28f40c58a4d2542064c7768649044a07120edc14b007a08fc145804d14c209c45168a6322ba08ba026c14b007a08fc1388283051601320cacf9d0d8e290c53f8a0914a210ec0338515066101361b287370ebe39140268ce306d901361d083650e6a1bcc3989235023229fc4208a0921d240dc2da854508760b0c16586fb03b6077c0fc804d032a133211fc03d05be034c17a823f007a052c52c82df222a457409d8a6114ae0cbc28f877e847f00f416f80d3047e0bd60528107885a041a11fc03d05be04ec88a814b05ea113c23a823f14f22a34537845d0efe1b1c3ad81391c520cdc042922f14950bd616f803d0276052c1cb8e828277034c0ff842f22a2166c09d42df82960e9401e82df05e90e960a58e8708e603ec1d2855d14890e960a58a7a874303cc2ae8a32872f1074207841314d90e561138bd287172f847bb8bcc86db03ec52242df81f60e5c67142bf88e6338c1ec84dc84bb292c12e847301f509767438a6282770d4409d911f02f20972133c52705bd04ee13f849a8127490c0494133826604ea100c477071506ce0798b38825b082c01e40fb857204b205ec2b90179027e04f8200812b047c228403d812a00f413381b302d62c8c133803d06da268412c8b19036603ec50f8095057e3bf457442bf8cf20d2c7bd827d0ef20c942a1871f04f31f2432c41b3807a03ec1338a1f06da268423b803b012a2c8420f8f5709163ccc3be877f0a8a2bdc7ce86570d8e2ba44d0889b027204dc046808702220b0c0d98e21164506ce7ca91a703661c8a0e4c47709121df47ca81c884cf00f413382bf06da0dcc23b80950076265c368846101e60d2c7bd827d064a12243be877f0e3e3e7457e86590a8609e215fc267007a0dcc23b80950076222c57d8f770da205444cb8f57083e03cc2458f330efe15143638f9d027204dc32b808d010e044c21e90bb057e388457e42bfa34e0efc05d84b084cf00f407d803b0aba2852044ccf30f9100f6044836d012a03ec01d82671b96290c1ca915f0d8e05ac3bf823f0916106c01e426793020afc4f691b90046099c0b5839884cf11dc133439594fe13cc2398a7a870f1a648af437382320d9a108ca2f14de0f7c536408986da008c1b680fb007611cc671877d0efe3e543638f9d22da38a409b813912fa044c08b8089207a196432b86030422101a1b6c15101290d9e23b83ef09110bce239847714b908a60378bd282ff05fc5ed414f8b4a1f22085ca7f00de2922078c5390b121c3c3d6406f80de338a04ac0f1012a03ec01d836d05e904260798e2916a103c607d8153012a02d43dc80f1021603ec1148108821703c407d814f021103c607882c7021603ec01d8a150453157450f410b86ce03ec04a80b50452042a0a7c14f20d1042e01d8a4b01e611d40fb8365246a3e8c39787310b0e1f5c382872307fe093417985f3021603221b3c0d30129053e36381371f3a10ec0a7865681e303ec01d80f1142a48d408c8a1e81e303ec07883650e621b1c7ce8e291f7229fa132d13d0af20992010c673086209fc2cc898d0c4e0082059c4150165025607d809502a5053e161814e867f0a8c951903c864f)) (q (ReplayFast.packedGroup 6 0x44f4331857901460f8c19084c706222ec2051c00925da2c02025c00900962a0a03ec00900fa080401e83710cc62dc43108b48814316b433d800912e615742fe80a101a60d4405680b1165a088c05140b180120764132831701462a4a056c00915062a2c51184790cca15e41f140a1801217f4072807d040202844b6808b16f10286004837116d501f60048a8315164aac51b403d80120e04604402b8056002401e8b96805700240a5802b0ce601f44738b91148e04342368fe7058e2be45be81b301322e3203ec02b02960024339807d01422ff453e826908da2ec2050c0090ce63864086846d164a288c2e98b0080fb0024339810d08da3f9c1638b1d0a322eba015c0090056052c0508b9917222e345cb8a4708f210c403e80668143002401e80091bce0024217814b0aba2ff453e8479030a2ec403ec23f1d5100f62ae8c02805700240158c07172e30346018479007900ae0a580091bce002400980e5005601f48dc855d163e29f44a58ad3027601b45b5407d8012004c07288e71546291c03691b9036604ec57c402b80120f2c009911f00f614b43728c9700fa00ac039407d801200ac5c54073801215745f3406f812a1cba033c0091722291c9668b7c80c7182c0d0403d823210d488487c90fa61d5434c803d1c0d015600483b280a336442a48ff48093002402489c0809b00245588adf035e2b32025ca8b031a294a020c0090081012688489ea8073002401c403d8c160f341e7830f08b500ee23d8492807305bc580400980a200e4004803d00c609bc1a1840319c500e68e28008803b07fc1a884c900b609cc0ff8351099208d40da804900e608e2004c0630072012c0a6801d007a11cc01d803909020134004825900de2d445b0818d036e25cc2158b450af2198c1a983d109ce185418c830b0a0e006c1e48092803b013401c8009003a01bc5b7403b8076015403380e5014201f401140a1809a11d420f848b0efe1b1c0fd810880fb013401c800900de2db2033c055009a01444db81b11359018e0288022809701340254055809a00745bd801d009a00e40048051004626e4239819503c1013601d805501ca008c72a805500c60f2c02683df00720024072802300de04b423a891100ce11945de4063809a00e400480e5004601bc03140678efa1dfc3eb8f9d0cca198c32b86590b0e161430b86090171018e12c8bc480ab00e4004805500a2008c01c82bf00110156028813f0045013601c814d00a2008c01c8009057e007401c800900a2008c0378bd48077053401cc051007600e402a803d0046018c0338569009a0d0c144867906ee0cb411e80851bf501362398e5519c645c43bf8cfb0099019e2398ce30efa1dfc3c387d70d3633ec1b2804d057602cc527404d809a0ea45264063804611cc4c08ce300de45c43bf897d19f60d148e5897e80ab00ec00e8a81007a008c01d8039003a338c037877f04ba292c1448070809b28f40378a5a804b3e7436381390cae1964012804c807700e401d805500c6019c07480ad007a008c1a18289259a051c5a2406786e603ca031c01d0389015677e803a809b021c25f8256807700ec079855d136100ee01d8039009a202c01e8023259a271c15d822f13a9013601d802319c602843be877f2302364c65780cb023e187430b824900de032201dc477003a0e6401d834501f61b44671903d0efe472c4e74039807200740268a8d08ea00f40118ce3021645c43bf834523960482026c023009a00e402a80bd07be00ec239841f003a2a04671877f0f021e1c36387510d360d945318071090a04dc140843f14220eec1084055809a00e402a83df01e601bc519405588e6107c00e8a81044e292a026c0230072007477c898712f601544c44039807202f407d8145009a00e407d801d13f64b344e682ab19c61df43c38d890d360d241b289da809b00e405e8f5701f602f423b804d00ab0dec885404d803a02f44118188807300e4026805500c6019c01183cb16da11dc21a8caf2302032c85d861d016e03c2033c023009a018c02a80390796107c079847709161fbc34e8e670efa1dfc05d80b70af63e5485484470eaa0efc3638137004a12da031c055003a01345bd8b6f01e6107c23b822680ab3bf4026c04d136e00744dc87f701e60b5409c8137022a04440e4404d804601349668055139a15dc4ed834908ee122406591810efa09241bf405588ee442c2c1837d0fb603f40128062809b00e400e89c3004604b400e88230796338c8c08d9306ce1dfc0608115053e1b1c354809d027100e623b8039009a03cc1f8802309161dfc7ce86570cb2182430280550fde399c01284e90a6601f42538f7705dd015600e8b691eee2dea026c4611f2a1df402a804d255e338c5f9404d80aa00747ab8bfa807311dc01c89b71eee26ba01cc477009a020400e812d007227942058807221603f43ed8063a302048c1cd4039810200e423b804d259a02c44e6834902fe0c32026c01d13ce3ddc4fd40398aee00744ee89db13a602c44d6401d803a33bc094401d80a200740048062803b04a494e8039003a01340e5403982520074026803d004611cc677806f045204fc0568911083e122c356877d0efe15342a287170d8e3e7421d81370272019c32b811502220b0c04386050072066c5ce403986b631dc030876900721d2c1ab80f48337) (q (ReplayFast.packedGroup 6 0x62c0dd4107820e0c04899410785660512080c0e1058e034c05980d102d60a62070c375050e0a2400782ce81a7034c070855301bd038606980d105260b3c04782cf01c203ee1c3870281c30b3c0a682bf22be01040d980e1023208ba070c6c50d921c4c02081b3028a05a410a831d059a0c4c2ad825d01d210ac04a40d381a6037c1448293059e46ec16340d386ea16b40078151059d034613a828f051a01d416740cb892e0b82052c5510aa62872045c5531f3e3ee203ac375001d01360b7804d027d01b60a881cb0082019e03381e080b70b74042908280870d9439787310e0a255c814402d8086052c0a8802d01ca082c02d9115021a062c036807523da022c0ff81830421022e23d903d05e6030c045825c80db077c0e28247040e01b418d4075814a0762036cf9d00e240d414581b480b701d40a5804302a200b4036805b014a0f740ec406d805a01d405c806d030602ea036c07507ba010a02dc04307ba11f4016804301ca016c8f7837102720a7c065808500da034407d405b80860d1401692351cc63ecc15c80e5020e150c02d820304e2034c27f80e102c604047c1410788fa196461887c9053600cc7ca815b06d501d60a58151005a03940ef81c5018211f403a81b50aa21c3404f407582a2052c0ef8043051610bc09d834d00e21f6c3698e4f227a42a48d386150af202d420290fd061601d412340cf82a2006a052c1df030607d204fd035005230c43e480331f2a056c0a08433028501ce0ec903503e9016e06f855101d10116039805a805b00b4021c151009500b6052802d068a011404f804308ae08da04fc09f014a041c067834507e6444416b4045813e02940168107085a033c1e083e708aa0114087402d829600b407c81e4805b029421681a9005a08ac23480f90f9500b60d4828704e20a2c14180a50296082c87e842d01ca03e484687cb08e211fc233867b0d7a00b20d4c013014a06a492e842d0449043e0878018835309c41458013035206b20f2c28704e20a2c14180a5085a039410585730f6e1014238847f08be339c33d907304c208ac0f2802d805a048407d812d02f6022c0a241a9868a3ecc73181a8861f095c18a80fc861b081c81e8246804b00943aa400980120f5a009c00900250c1e004853082bb00240ae42c580120b1217ac0091bcd087e004821e800f0024003422d801208b2007c009001d0166004805885e7002447f42ef8012228a16ac009102d0b4600489ca859f00244da42c780122bb215fc009146d0ade0048422856b00244b6429f8012259a140c00913ed09b600489d884d300244f1426580122ff212ec009169109660048b7c84af00245d7424980122ea2123c009174109160048bb8847f00244f5423b80122fba11ac00914f908ce0048bb0846300245e8422f80122daa114c0091809089e0048b24844700245f4421180122fc2103c00917ad07fe0048c0683f7002460441f9801229aa0fac00914e907be0048a5283c3002452341df8012297a0ecc0091511072e00489848393002448e41c580122f220dbc009178106d60048bdc8363002457c41af80122e320d5c0091381069e0048b8e834300245c2419f80122e620cec0091349066e0048b00832b0024511418980122c720c2c009161905fe0048b2a82fb002458f417b801221e20b7c00915b105160048a9a827f0024549412d80122832094c009156104860048ab88217002456f410980122b4a07ec009159903ee0048adc81e700244c940f180122b12074c00916c9037e0048b76819b00245aa40cb80122fda064c0091805030e0048bb6818300245ef40bd80122a2a05dc009181902e60048bf8816f00244fc40b380122de2058c009165902b60048bec8157002449940a380122f8a03fc00913bd016e0048b8a803b00245ae401780122c5a008c009172d000600082451e92037a000c5ff000209b400881a702f6028c11d4001800208c413681a703d100462cd85fe8003091403f826d0bfe07fc1a88011000208e4275803f00b602ac15b80cc8003150c2b380010039004613685ff048a069c0ff80d3002e0044816819f02f6028e75e84cb03d9028666d8440813b00244ec89cb06222702041c32121ad01f60048bb90e222e6203cc621067e091c10c404b803600f60048660803700240a5803d0056004c072807d0096239c5c88a4716fa11ec2fe921d011640f457c82cf03661b4c0d5817d1f3a0b443a990350cae08cc723817b171a180410380830036036415a8018809701f40a5803d005603940259115001201e418885fd160101e6004834700f2288a025c14b00560394025820b01ca019c04bc96f00f30d8c77d90f721de1cbc39886050c1215142a8870502b61b1c09b8111022a0b0c3918079013a1aa4257867f0946030c2c0819c80fb0024015814b007a039403e88e71722291c23d85fd01162be488a81b280fb002401e814b0056004c07290cb009611fc297857906aa18b4072806712de082c1b18efb21ee43bc3978731010a150c2a285510e0a056c363813702220454161872303ea01e411e809d06461aa418384af0cfe0644061825280cf00242c6404b801217f45118b2515da228c04b403d801200ac0a5803d17322e4452384790bfa019c1b88af9036618c4754403d801200ac0a58013014225cc2ae85fd00fa034c0258201007a) (ReplayFast.packedGroup 6 0xa8c0f7921f04b900de0a685430ad200dc01fc151002900de020802700c608d426c823a804f078426c81ae802b00540a6802705a200dc00a826d007e02dc0298049035606340404049816e0124079834500c20b3c0bc8f0324720cea024c26d062a0122030c26d002202dc05d837080a700dc013826d05a2014c04e831501e614b47e44053802a00dc013803f016e0b44136804986c6010e39787d700f100fe13682d1007e0abc07686730f06019465180f30c2a0c547d980d0807f120c136803f21ee0d8c30087311f3a01241a2920d23b2343403882ad01aa0a7201fc2d104da027418a824b01e5009e021826d006e005401381ab00c202dc01f8097050a014c079409784da02ec04b8010807f010c03080b7006e005413680bb004e06ac1a989730cc61854184832320f62fac01f409786e233bc1674061808609b400a90d10c5a1da403082cf061602d42bc8cfe8087053400a4037806e00440ce8015029a17f41364037833a005401b8cdf09060d6c07686731c3a0b3c33682d10c2a0534136850503561da405a818102ee03ca01bc015016e00dc0a6826d00860cf404080971fb61854764409781e606ac029c199047d010e05b8015029a09b416882f7010100de00a803704d2053405b82cf033a07dc05d826d00860b4403c87db0fba1f7c3f186fb0e321c2434d836105d20b9c172805302ae036a03cccfb0045014e26f865e806f00541e5814d012d00560298153006e02dc00a826903960b5406f828100f20a24018819c80f3005413481cb006e02dc0a9805301520b5406f82810cf20ddc195832d00f2031c0ce809b22fa07dc2ad821a818f072c05b80a905aa037c140814705a2097c040407982a60b540e58053006e02dc06f8281002a09a4054814705a206ac03c808081530d0c1a0819d058206aa029c153039600dc05b801504d20b3c02982810cf2031c11081ab033a386411f409784da09a4837819c806f0054134803702a6090c33a834f012e067422c810d01ed025e17e91e1050100de00a826903960b3c01b90cb05a100de01b80110a3e1b4c0974037855e448c040819d0a360b4200ac015073a00540548097006e043633a834f04b6073c0c34037802209b42fe8365006e067204bc1cb0356025c07bc6750459025e008826d0bfa025a054c0151c42054a031ce291fa2116a00ac015035608fc0318022802b00541678153039602dc16a834101be0a0433c80f706920aac15d83a3033a07dc215810d0da6469c05a909f2586090405490fd1b6e117c968410d8d8e043409c8543010a47c41f440f785a2072c05b823f0a6e008a07ac42b02bd00560a980b70396090c1a5800301ea031c00a8011033a3ee41b787c903820b4207ac1530486000c05b81cb021e03dc00880f51886154c0ce40f78486000c05b81cb03563dec07b832506460d2c23e8f950fae469c05a8309250a395a087c1cb05a2043c7ca812fa07a008a087c1ab01ef1b14714823e81cf05b4303855901ed037e1be8382819305740e240c3a1de0ff42ad80b0807300e412c401b81ca006a05dc4790101006e04880e70311004605d80df0036030c0da804100220a8c18881dd0191037e05d81b50502052c0ec83650036030c06f872e820f0d640b0815481bf3e5481e81fe8177037c05d8675001d02ee00d80c3017607fc083828119f61f8c34d810f0036030c0da8041096a0042087c0bb03fe053400d80c3259a0762083c151020d04367ce86ff0cb6498410b4107817607fc23c801b0186188475881b481bf0544140401b81be04340a980df020e006a06fc1510502003c1a4810d03b2041c008829f0cea02ec08780df0006169462186c522be05fa087d21f017e04bc26c86d31f263e742c285870cb2195c25f90890c0a0ca2086c107002205340da83650e621b1c71480c88037006c0da410780820a040a881b50556041c0ec8f8b031602ec727861521f20c848fb41078082052c140410584e63fa2080ccfb018103fe020803c81eb053c32c40e7811e026c134403f86660ac411c823d007e03d2071c1b31c5208ba070cb43026e06bc08c823a81a7071407491c904ad034613681ab059e0b440798cc90e66105a029c09f08fa014a062c3af056d022604481a301ce038a04fc47d0e1902260d18089076a0e9c6e640899b8e0ebc7a64075800e0d9200cc7470031014e2a8809e800f0aac39783050e61000e069827d00ea0344069837504f6014c0798007018a09f40018fe7016e08b407082d1029a072c044865881c30d2c1a082ab041e0b62065c3412171014e1ba805304fa08b2029c00306820b5c15082dd0c0209ec003826f033a0dd46bf865b0f920834391400784f609bc0ce827d000d000e13e807504de09f413d8003033a001e2a982808007000c13d81ab04de367489883751e8a39641648f74800709ec020827d050209bc0ce80f30006361c0b385530cb21f443808697043a12a4042826907d210342de851500fd000e13d8041000605340e54003808209ec17680b70a86001c062827d04de44dc00684d700060d2c02980cb2496038418182550bee09e2070c34b00a6032c181826b029206fa069c0d106d20dd407082c701a602cc080810501fe0a4c00980df020e059c6c3831f01d238e49258d7d0a8214fc22983e6820f037c1638553028a041c0ea8e6b09f6)))) (q (q (ReplayFast.packedGroup 6 0xa60cd8315027d005e0168007003a005c00890ef005200d42ad819b253a030c1134035805a00740038017002200a414880fd04ae4a7405c82bd042100a60fa8d490329005e0a580a521dd001e016801d000a001c00b80290092016400881c500ae1962014c007002e090c002801d005a0a4401481c50063156c74280cf0fa100a60148031061d00a61218d4901fa095c0c9842f25423b9c33981350179005e0038005003a005c148827f028a0334074825d062a352200bc007000a004400b82770bfa033200bc01d005a016400880050052071409086590fa21a5c03f801680530124003c02d000a001c0088291027a02da003c02d030a00740c18188800b0074003802d051a000c149801100b2052c02d80050052062404f80b0805300a41be80b8805307dc1c6837d1d0a05cc7dd810b056a091407387c9225200d438283bd0e461604014405b802201cc0fa819500af0bec3e84005805a007413d828d0526016424c834f0006001409f819b032611fc89c86751de90016001802d003a09ec14682930022016424c80130cb21f443808005228603f2002c00303ee004432c87d10e0248cc0b387c90e460a841a78005068244a42bc847f227219c402b8639023500a61cf82a5054e147200ec02d00520044149843104fe0a44009801d019a0b1c87483650e621b1c212805a803b004c016800700520044149829104fe02ec00e80d5029610c40c580d103be03041038435012a1b143b387c9027204dc32c8657010a10fc2a183e91b0e0282068c02d002600a400882910862034405d40d583ee10c402d8246803b02ec0fb802d00520044148801301aa00a400882910526048400982e3005a10c413f801d0fb603646c380db01d6175478483e881d704743398101040d036e87e8ddb00c10366148827f002610c422b82dd0c1e099c06c90650cce43f403040d9801a06e206ac43101a1007637f8f9d0cae180416e801d010a076a068c1f700b743a41b290370a861cc4300805b003902ee009802d005200441498291030a04fc041819b062a052c0634083830a062c0a580b100ea0652014c02d017600a42a98082805302ec0168029010705440c24029805219643e887012466059c34b87c90e0a1f5c05d815103ee090c0a585ad0106077c89f80c108fe10b407c908d0af216dc732824e817700a40a5802d01ca17f41778079032900a601680030052052c0ca855321d2077a014c02d002600a41b290e90bfa40dc3988543058e1804363827702720214216928707d100a6003802d000606147dc87c91f2a154c0148c310226045c06681c901ca0cd41c880c0802f005c2de4007805a001c148828d0175033e38080cd0192449a063c1850336089c90e8194818b04fc2fe8120817b02c48dc80b8800f0544003802d017708c400885fd02f9001e00982930176052c118818b06ca08a4003823481770a4c0a58231046a08cc084821304c902de09f81850336089c1098194802f145400b40b3876e005a034c069002d02b61da801681570ec400b40a9875e005a051c3ab002d02761d3801681370ee400b401986a6006204cc0eb0189025e21781e6811344440304083852e00b414e4081801e005203fc411002d002e005814b0329002e0058077001601fc13b81eb0ce60cd470a84990672036203fc2ef01ca0b1c03b8673002201e6131847b044d01de05892cd044d002e1ae800b0cf602c4148852d1a7a47bc32c81390a8602142178295257e17a2005c6730022002c1134071805a0052036c16b033d01960b282dc80c3022400b4045832a00860168036803b1bfc9224017804206dc0a8801700fe007401dd01d002100760a8807f002e023c00e91b50da5007601d8679008a03c4147814d03f2054403f921f003a0d2c1044045808a054410f807f002e05a404781390d961c0422182ff24da150c00e87790145014e17882fe808b005c0a8821f02d201fc047814d03f2000c1b490c305fe07dc05f86fd1f2a094490f80ac807705ac0564017804e005a010c02100fe010402240218042004401685fd002d0086067814b004209240fc83652552001c05640218446052c0fc80cf0156014c3698f950db21bfc7ce872f0042007466480f1069a447c00b81670132138417f80a3016a0214218829480434b340568021055e028c74280168067067c08c8228801711ec933818306ca48d487490370e5e1cc42a28f9502b61b1c0a081390246047c03b803300160aa424f84b3007607f439386fb0e5217d416186f880a740f40fc40498bfa0042013c05300920184013806383661574117402780c6009c0a88015029a012433c8011255e019a031c04905e9018602482f5029a310c03640538cea009a024c151006f010400a4027807e003c0b5802706863dec01b80b2804f0d0c14490bf029a05ac01381ef048a487c26c82df0da6095c363856902720214041402782d601040a682df0092014c0f0819f243e009c36991b7188d014e0a68037017a07ec2e98228809305ac0248037021501261a18289217e090c02080490b42376c1f0404983260a2476d403786860a240a68151002a0104029804903c23dec16f80370365014e0a683430512054400a82351ef60b7c1178037865a00dc098404986860a2485f814d1c52018c08c860b0d8a1b242a18f950e263dec6d9816705a6) (ReplayFast.packedGroup 6 0x6c000800f0cf6004400a802d000a07cc64b84fb0a5600642168021004a154c0118fd72072461c02840258006065403b819a804737747b480a91ec1006624c80591c1e0062009c01b0002005400281e90025006e000800f0cf60054002801b002607c400fc0010cf600540168005003e10b402d401f89a2000400a802d000a007c261818f0042017c809401f8002005400282b91b6a3b6c783878d0c823ca2009c001001e19ec00a80051cd2004a00dc001002a00b40028017003a078c8d791872541005e0008015085a325c24c80590dca0062007c001002a0014217800f1c66447c296801c801f000400a842f000a0de4950800f0012004c25d81d1003d004e001812d0252042c966816e801f000400a8379085e4a840168003000a003c0098c61025a04a4090810b026a04fa009c001002a04cc6c3842f000a149c32486410c8e46bc07a91c108aa1482007cd8700020054002804d1b523a540698c61015a0f4c8d78d708007015c000c001029a003c0728023004a00040b580170082000c01380130af2006c004805500720864027401b801e000433c8025002e010400191312096357401a85ef0856006a009c00f000219e401280170082000c0818031002601540044031801e00040018025002e010433c81030bd6150c007802701ca008c000802502d6005c02080030012015401c8201024a40f458986d30d8e3e748af865b059606c2013c00f000219e401280170082000c01381030012015400986790bda051c3208204804f003c0008003002e010407280250b36164c01386ab037a1f0c6db80091bee004c02a4027869219e42624025801e000400180250a5a00c2012c001029a003c0098017032a10ac8dc81f4802f009c000c00f01ca0002007c011001e005c013855d203a05f2007c00f01fd005e020800f0342009c01d81b0801f003c00880e506ba19ec0a980370082005c12c8365206e43a439787310a9a151438286c7026e04e40468087034e180c0898cef01c60564012920304a500962bc81a4802f0d74072804102a600dc00b80e506220d7c39886c71f3a1cbc38b801124d20a8c01186570cb2407409b813902b61bec2a281150222021c01281fd0d0e127c0cb81270c461cea012c6c70272021c09b8111022a3e7432b86090c0a1c5c15180a705f211243118447004900ce33d805a804300840194013885e10ac0098043002a009c00d80af0069004e215842f002a004c021c42f215500de01b814d029600f433d8080806f015c072814d0003000401b802b00a6067c0d0825900860d92029c01501fe000401b802b00fa1574119818d0045000601b801500c6014c0d08f87000206c2031c2311f0e00040be40539c521b1c398836501fe0052015c16b00564a740a9402b805619cc81291e100a60cac190863905b500ae0b5929d0b5a00f4015824703be08c410385d30341014e002842f07c9013e058810b02d2067a019c0531ea50086010809d01523722010cdcf015a3d3a00ccddd1ec2028c7ac4001800200640a58036803300640a5801506ca1cc436380e0803300f40a5801500460b1483d80d701ba0bd4764861506160064095809280030004038803d0042019c162856908560d9491a872f0e621b1c09c804f006500060328001007a0084031835100e20b142cd810506ca49a405a872f1ca602e2000c06503ea0afc000812d0042078418b802d21420052032c06503ea49a40384065807a01c4934849d017100f6032818b007901960328037219618b40a9876922260c2c05a857903220d9439787310e0a1b1c12980e280cb062c025405b89320164790405782960052029cdd301463d7201ac6791bf100c60f881f3003b325c044401784b21574119400980123a8400b8e9f0156363200bc0171d3a325c00481ed1aee3a3c7508e4d1cb63a6c3c582eb1d4604a47d591a50615005e0048ea101663632004c6491d49000e0018009003a0a240018017029a00d40ca4009851e014c144813f002e05340048003017e07dc1ba836900624852029c14d051e0a2400b800902d2000c01ac16b0162487c36986c71c5205f2018cf9504a2469c085401d811e03ec17f401780060a2414980370362457c3628f9500da487c0a681e08027053400b82890026024414980af218637b4147827d05120a4c05780130122005c001801d006e1f0c6ae80691ade35cc0e68d74803b134c09f401782d6005c144828f000604fc0968d8b0215005e1448013051e000c0208055017e005c0e3801d16861b140b58f95243e02c200ec1f7049a389c383401780060a24147804100aa02fc009809101de1acc35a8f950d8e487c0b5917d0161004e0018289051e01040c480fd035e05a40b580b90036053402981f4800f01bc1b24005802600140a58017000e0074018855b031607d403a80b8806343a40034017800e0d740028013005a020a003c013000a0aac00e802d000e01640a58017030a06541a0800303160044058913f0fb63e747b58652802f00b400e800700b2004400980050cb21f4438080172466449c0b380cb0191005e0098005005a007400380590cb21f44380849900060334064821d02ce0ce40324007803a00b4149827f038a00c40c24005800a001c00b814b03bd005e003801d005a005c0a581f5032a0c1c742829104ee1f4400882fb057d)) (q (ReplayFast.packedGroup 4 0x1924003801100020054002805b1b6a3c4471a83cb005e01ac35086a31c1a1d940b880990115000e00d8003003300640c24003800e004400185fd0051000e001800700220d1c0634013800e00f433d400d802600840038001002a001401e867b1cd2003400f81e8801b00f400380110006000400a8005018a042c00688d10259004e01080130047000400a804b0006001c0088019008a006c163818505de01e2009c0210002005400c801300950066003801100063ee43e48f9500320c340ef4019800e0122009c021001e000400a911500060d640028185018e00a42958525001639b4083400d800e00440018001025a05ec0a280df0215001e0008015005a001c0128021004600ac00780190002005421780050026003463082ab231a19041909000801b361c87e806121be00348bf4013800e000400a80050012004c0e981d11b5e0084015800f004f009432086470f09001e01080230056003c00c8001002a10bc0018121025a001c08540138002005400280131b4e000400a842f000a3bfc324809b1e010096010800100960052011c001012e005200cc00100320052010c001007d006e0008070803310bc296807b003a447a009c001002a0014783400f8002003c33d8015005a0014009801900663f842168db51e2a02a478840198026) (q (ReplayFast.packedGroup 2 0x400a81510046008400080150096000c0008015000a00242ca8021001e0d6400c8001002a00140f580090b2a001c00885fd001605d2001c001002a05440014009804e000400a8151001e00247f38009001e18f470a4009801a000c0f181c3003613ec2858001002a00146c88ff5008e0174004804b0572) (ReplayFast.packedGroup 1 0x480070002005400280030042004c00d800b03e207cc00b801c8017002400380110002005400280c51e0e3c6c0eb8db48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32916 : (runProg 6 (evenMask 217) (s32916,get4 s32916 0) p32916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h64 h76 h80 h103 h108 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5195,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2024 103),(R (R Z5842 u106 106) u107 107),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2946,Z6996,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),Z4310,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R Z5297 u106 106),Z1238,Z1238⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6216 u74 74),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3319,(R Z7364 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z394 80),(R Z4494 u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1401,(R Z5449 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2614 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3531,(R (R Z7637 u24 24) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z924,(R Z4777 u106 106),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2794,(R (R Z6737 u68 68) u92 92),Z2794,Z2794⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R Z5216 u107 107),Z1124,Z1124⟩,⟨(R Z2051 u39 39),(R (R Z5984 u24 24) u68 68),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨Z277,(R Z4345 u107 107),Z277,Z277⟩,⟨Z1254,(R Z5342 u100 100),Z1254,Z1254⟩,⟨(R u113 Z2511 113),(R (R Z6292 u64 64) u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7506 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z529,(R Z4535 u112 112),Z529,Z529⟩,⟨(R u93 Z1484 93),(R Z5490 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2654 u60 60),Z6550,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3585,(R (R Z7681 u24 24) u64 64),Z3585,Z3585⟩⟩,⟨⟨Z959,(R Z4806 u106 106),Z959,Z959⟩,⟨(R Z1788 u39 39),(R Z5658 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2829 103),(R Z6812 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4225 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z5238,Z1147,Z1147⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6036 u74 74),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7136 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z314,(R Z4393 u106 106),Z314,Z314⟩,⟨Z1316,(R (R Z5375 u100 100) u106 106),Z1316,Z1316⟩,⟨(R u49 Z2528 49),(R Z6408 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,Z7544,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z4604 u112 112),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1527 93),(R Z5522 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2731,Z6616,Z2731,Z2731⟩,⟨Z3635,(R (R Z7722 u64 64) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z988,(R Z4833 u112 112),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5712 u100 100) u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2868,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2868,Z2868⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4269,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7312 u75 75),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4436,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5414,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u49 Z2576 49),(R Z6456 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R Z7582 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4680 u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R Z5552 u106 106),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2764,(R Z6688 u64 64),Z2764,Z2764⟩,⟨Z3689,(R Z7790 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z1016,(R Z4870 u107 107),Z1016,Z1016⟩,⟨Z1966,Z5749,Z1966,Z1966⟩,⟨Z2885,(R (R Z6883 u64 64) u68 68),Z2885,Z2885⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4016,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,(R Z5201 u106 106),Z1091,Z1091⟩,⟨(R u103 Z2028 103),(R (R Z5856 u107 107) u112 112),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2964 62),(R Z7030 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u14 Z255 14),Z4316,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1242,(R Z5303 u112 112),Z1242,Z1242⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6244 u75 75),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3324,(R Z7371 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z408 1),Z4510,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5457 u106 106),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨Z2626,(R Z6510 u92 92),Z2626,Z2626⟩,⟨Z3540,(R Z7643 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z931,Z4783,Z931,Z931⟩,⟨Z1712,Z5607,Z1712,Z1712⟩,⟨(R Z2810 u39 39),(R (R Z6770 u68 68) u75 75),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3765⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨Z1133,Z5222,Z1133,Z1133⟩,⟨(R Z2055 u39 39),(R Z5996 u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u124 Z3029 124),Z7099,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4352 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R Z5353 u100 100),Z1278,Z1278⟩,⟨(R u113 Z2515 113),(R Z6356 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R Z7514 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z533 u12 12),Z4550,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5498 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2667,Z6564,Z2667,Z2667⟩,⟨Z3595,(R (R Z7687 u24 24) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z968,Z4813,Z968,Z968⟩,⟨Z1821,(R (R Z5667 u100 100) u112 112),Z1821,Z1821⟩,⟨(R u103 Z2833 103),(R (R Z6819 u24 24) u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4234 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,Z5243,Z1164,Z1164⟩,⟨Z2208,(R Z6056 u24 24),Z2208,Z2208⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7166 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z329,(R Z4400 u107 107),Z329,Z329⟩,⟨Z1323,(R Z5381 u100 100),Z1323,Z1323⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,Z7559,Z3454,Z3454⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4650 u106 106) u107 107),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1580 93),(R Z5527 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2742 62),Z6654,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3644,(R (R Z7731 u64 64) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z993,(R Z4843 u107 107),Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5720 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2873,(R (R Z6847 u64 64) u68 68),Z2873,Z2873⟩,Z3873⟩⟩,⟨⟨⟨Z160,(R Z4274 u100 100),Z160,Z160⟩,⟨Z1199,(R (R Z5271 u100 100) u107 107),Z1199,Z1199⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z7331 u64 64) u75 75),Z3258,Z3258⟩⟩,⟨⟨Z357,(R Z4450 u112 112),Z357,Z357⟩,⟨Z1364,(R Z5424 u106 106),Z1364,Z1364⟩,⟨(R u49 Z2586 49),(R Z6464 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,(R Z7596 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z894,(R Z4694 u112 112),Z894,Z894⟩,⟨(R u80 Z1640 80),Z5558,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2776,Z6704,Z2776,Z2776⟩,⟨Z3708,(R Z7811 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R (R Z4883 u106 106) u107 107),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1973,(R (R (R Z5774 u100 100) u107 107) u112 112),Z1973,Z1973⟩,⟨Z2889,(R Z6947 u24 24),Z2889,Z2889⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨Z2042,(R Z5960 u68 68),Z2042,Z2042⟩,⟨(R u124 Z2987 124),(R (R Z7056 u24 24) u75 75),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u14 Z262 14),Z4322,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1246,Z5318,Z1246,Z1246⟩,⟨(R u49 Z2497 49),(R Z6256 u75 75),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R Z7490 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z465 14),(R Z4525 u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1414,Z5463,Z1414,Z1414⟩,⟨Z2640,(R Z6520 u92 92),Z2640,Z2640⟩,⟨Z3564,(R (R Z7659 u24 24) u64 64),Z3564,Z3564⟩⟩,⟨⟨Z936,(R Z4793 u107 107),Z936,Z936⟩,⟨Z1736,(R (R Z5638 u107 107) u112 112),Z1736,Z1736⟩,⟨Z2818,(R Z6798 u68 68),Z2818,Z2818⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4198,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z5226,Z1138,Z1138⟩,⟨Z2072,(R Z6010 u68 68),Z2072,Z2072⟩,⟨Z3038,(R Z7110 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R Z298 u78 78),Z4370,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5358 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2519 113),Z6380,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,(R Z7520 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4568 u100 100) u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2681,Z6582,Z2681,Z2681⟩,⟨Z3615,(R (R Z7696 u64 64) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z972,(R Z4819 u106 106),Z972,Z972⟩,⟨Z1828,(R (R Z5688 u106 106) u112 112),Z1828,Z1828⟩,⟨Z2843,(R (R Z6825 u24 24) u68 68),Z2843,Z2843⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4240,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5251 u106 106),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6068,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7216 u74 74) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4404 u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1330 u30 30),Z5389,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R (R Z7567 u24 24) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4656 u106 106) u112 112),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5535 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 Z2748 62),Z6668,(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3656,Z7742,Z3656,Z3656⟩⟩,⟨⟨Z1003,(R Z4849 u100 100),Z1003,Z1003⟩,⟨Z1936,(R (R Z5733 u106 106) u112 112),Z1936,Z1936⟩,⟨Z2877,(R Z6857 u68 68),Z2877,Z2877⟩,Z3877⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4280,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1230,(R Z5278 u106 106),Z1230,Z1230⟩,⟨Z2382,(R Z6168 u64 64),Z2382,Z2382⟩,⟨Z3263,(R (R Z7339 u24 24) u75 75),Z3263,Z3263⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4456,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1374,Z5430,Z1374,Z1374⟩,⟨(R u49 Z2590 49),(R Z6476 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3508,(R Z7622 u64 64),Z3508,Z3508⟩⟩,⟨⟨Z904,(R Z4707 u112 112),Z904,Z904⟩,⟨Z1647,(R (R Z5572 u107 107) u112 112),Z1647,Z1647⟩,⟨Z2783,(R (R Z6719 u24 24) u68 68),Z2783,Z2783⟩,⟨Z3722,(R Z7845 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R (R Z4889 u107 107) u112 112),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u103 Z2007 103),(R (R Z5802 u107 107) u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2895 49),Z6961,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5211,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2047,(R Z5976 u68 68),Z2047,Z2047⟩,⟨Z3012,(R Z7064 u75 75),Z3012,Z3012⟩⟩,⟨⟨Z266,Z4336,Z266,Z266⟩,⟨Z1250,(R Z5334 u107 107),Z1250,Z1250⟩,⟨(R u113 Z2507 113),(R Z6276 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7500 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z478 14),(R Z4530 u107 107),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5474 u106 106),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2650 u60 60),(R (R Z6532 u64 64) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3575,(R Z7676 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z953,Z4801,Z953,Z953⟩,⟨(R Z1761 u100 100),(R Z5646 u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2822,(R (R Z6806 u24 24) u68 68),Z2822,Z2822⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1143,Z5231,Z1143,Z1143⟩,⟨(R u109 Z2128 109),(R Z6024 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3080 124),(R Z7120 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z303,Z4376,Z303,Z303⟩,⟨Z1307,(R Z5368 u112 112),Z1307,Z1307⟩,⟨(R u49 Z2524 49),(R Z6400 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7530 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R Z4588 u100 100),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1496 93),(R Z5516 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2693 49),(R Z6600 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3619,(R Z7709 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z983,Z4825,Z983,Z983⟩,⟨Z1837,(R Z5701 u112 112),Z1837,Z1837⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6830 u68 68) u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4261,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7286 u64 64) u74 74),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4425,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1355 u92 92),(R (R Z5403 u107 107) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2556 113),(R Z6448 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,(R Z7576 u24 24),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4675 u107 107) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5541,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u62 Z2752 62),Z6680,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3670,(R Z7762 u64 64),Z3670,Z3670⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4854 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1945 u46 46),(R Z5739 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2881,(R (R Z6873 u64 64) u68 68),Z2881,Z2881⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4293 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1234,Z5284,Z1234,Z1234⟩,⟨(R u45 Z2394 45),(R (R Z6192 u74 74) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3308 124),(R (R (R Z7352 u64 64) u75 75) u92 92),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4486 u106 106),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1381 u31 31),(R Z5438 u112 112),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u113 Z2604 113),(R Z6484 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3524,(R Z7632 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z920,Z4769,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5580 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,(R (R Z6730 u64 64) u68 68),Z2787,Z2787⟩,⟨Z3741,(R Z7851 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4897 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2013 103),(R Z5810 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),Z5197,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2025 103),(R (R Z5843 u106 106) u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2952 62),(R Z7000 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z244,Z4312,Z244,Z244⟩,⟨Z1239,(R (R Z5298 u107 107) u112 112),Z1239,Z1239⟩,⟨(R u109 Z2424 109),(R Z6224 u74 74),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,(R Z7365 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z395,(R Z4495 u112 112),Z395,Z395⟩,⟨Z1404,Z5450,Z1404,Z1404⟩,⟨(R u113 Z2615 113),(R Z6496 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3533,(R (R Z7639 u24 24) u92 92),Z3533,Z3533⟩⟩,⟨⟨Z926,(R Z4778 u107 107),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5602 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2796,(R Z6742 u68 68),Z2796,Z2796⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4045,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z5217 u112 112),Z1125,Z1125⟩,⟨(R Z2052 u39 39),(R (R Z5986 u68 68) u92 92),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3019,(R Z7094 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z285,(R Z4349 u112 112),Z285,Z285⟩,⟨(R u29 Z1255 29),(R Z5347 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,(R Z7509 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z530,(R Z4536 u112 112),Z530,Z530⟩,⟨(R u93 Z1485 93),(R Z5493 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2659 124),Z6552,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3589,(R Z7682 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z960,(R Z4807 u107 107),Z960,Z960⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,⟨(R u103 Z2830 103),(R Z6813 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4226 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5240 u106 106),Z1148,Z1148⟩,⟨(R (R Z2159 u44 44) u46 46),Z6046,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3089 124),(R Z7151 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z317,(R Z4394 u106 106),Z317,Z317⟩,⟨Z1317,(R (R Z5376 u100 100) u107 107),Z1317,Z1317⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3430,(R Z7545 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4606,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1528 93),Z5523,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2734,Z6620,Z2734,Z2734⟩,⟨Z3639,(R Z7725 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z989,Z4837,Z989,Z989⟩,⟨(R u109 Z1905 109),(R Z5713 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2870,(R Z6839 u68 68),Z2870,Z2870⟩,Z3861⟩⟩,⟨⟨⟨Z147,Z4270,Z147,Z147⟩,⟨Z1196,Z5267,Z1196,Z1196⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z7320 u24 24) u75 75),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z347,(R Z4444 u106 106),Z347,Z347⟩,⟨Z1360,Z5418,Z1360,Z1360⟩,⟨(R u49 Z2577 49),(R Z6458 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R Z7583 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4690 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R Z5553 u107 107),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2770,Z6692,Z2770,Z2770⟩,⟨Z3690,(R Z7796 u64 64),Z3690,Z3690⟩⟩,⟨⟨Z1019,(R Z4871 u112 112),Z1019,Z1019⟩,⟨Z1969,(R (R Z5756 u100 100) u112 112),Z1969,Z1969⟩,⟨Z2886,Z6888,Z2886,Z2886⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4021 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z5202 u107 107),Z1095,Z1095⟩,⟨(R u103 Z2029 103),(R Z5859 u107 107),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2965 62),(R Z7033 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u14 Z256 14),Z4317,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1243,(R Z5306 u112 112),Z1243,Z1243⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6246 u24 24) u75 75),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3325,(R Z7373 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z414 1),(R Z4516 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5458 u107 107),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨Z2628,(R Z6512 u92 92),Z2628,Z2628⟩,⟨Z3542,(R Z7646 u24 24),Z3542,Z3542⟩⟩,⟨⟨Z932,Z4788,Z932,Z932⟩,⟨Z1723,(R (R Z5612 u100 100) u112 112),Z1723,Z1723⟩,⟨Z2815,(R Z6793 u68 68),Z2815,Z2815⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4193,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,Z5223,Z1134,Z1134⟩,⟨(R u103 Z2059 103),(R Z6000 u68 68),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 Z3030 124),Z7101,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4354,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z5354,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2516 113),(R Z6358 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R Z7516 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z535 u12 12),Z4551,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),(R Z5499 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2669 124),(R Z6568 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3596,(R Z7688 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z969,Z4814,Z969,Z969⟩,⟨Z1822,(R Z5668 u100 100),Z1822,Z1822⟩,⟨Z2835,(R (R Z6820 u24 24) u68 68),Z2835,Z2835⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4235 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨Z2209,(R Z6058 u92 92),Z2209,Z2209⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7180 u74 74) u75 75),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4401 u112 112),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1327,(R Z5383 u106 106),Z1327,Z1327⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R Z7560 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4653 u106 106) u112 112),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1581 93),Z5528,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2743 62),Z6656,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩,⟨⟨Z997,(R Z4844 u112 112),Z997,Z997⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2874,(R Z6848 u68 68),Z2874,Z2874⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4276 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1200,(R (R Z5272 u100 100) u112 112),Z1200,Z1200⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3259,Z3259⟩⟩,⟨⟨Z360,(R Z4451 u112 112),Z360,Z360⟩,⟨Z1368,(R Z5425 u107 107),Z1368,Z1368⟩,⟨(R u49 Z2587 49),(R Z6470 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3503,Z7606,Z3503,Z3503⟩⟩,⟨⟨Z895,(R Z4696 u112 112),Z895,Z895⟩,⟨Z1641,(R (R Z5567 u106 106) u112 112),Z1641,Z1641⟩,⟨Z2779,(R Z6708 u64 64),Z2779,Z2779⟩,⟨Z3710,Z7835,Z3710,Z3710⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4884 u106 106) u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1974,(R (R Z5779 u100 100) u112 112),Z1974,Z1974⟩,⟨Z2890,(R Z6948 u92 92),Z2890,Z2890⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5208,Z1114,Z1114⟩,⟨Z2044,(R (R Z5964 u68 68) u74 74),Z2044,Z2044⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7059 u75 75),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z263,Z4325,Z263,Z263⟩,⟨Z1247,(R Z5322 u112 112),Z1247,Z1247⟩,⟨(R u49 Z2498 49),(R Z6260 u75 75),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,Z7493,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z466 14),(R Z4526 u106 106),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1415,(R Z5464 u100 100),Z1415,Z1415⟩,⟨Z2644,(R Z6524 u92 92),Z2644,Z2644⟩,⟨Z3566,(R Z7665 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z941,(R Z4794 u112 112),Z941,Z941⟩,⟨Z1737,(R Z5639 u107 107),Z1737,Z1737⟩,⟨(R u103 Z2819 103),(R Z6800 u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z5228 u106 106),Z1139,Z1139⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z6012 u68 68),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3043,(R Z7112 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R Z299 u78 78),Z4372,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),Z5364,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,(R (R Z7521 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4569 u100 100) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3616,(R Z7699 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z979,(R Z4820 u107 107),Z979,Z979⟩,⟨Z1830,(R (R Z5693 u107 107) u112 112),Z1830,Z1830⟩,⟨Z2846,(R (R Z6827 u24 24) u68 68),Z2846,Z2846⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4253,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5253 u112 112),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u109 Z2313 109),Z6072,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z7227 u24 24) u74 74) u92 92),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4406,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1332 u30 30),(R (R Z5398 u106 106) u112 112),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z7568 u24 24),Z3462,Z3462⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u112 112),(R Z4660 u106 106),(R (R u80 (R Z827 u78 78) 80) u112 112),(R (R u80 (R Z827 u78 78) 80) u112 112)⟩,⟨(R u93 Z1591 93),(R Z5536 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 Z2749 62),(R Z6672 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3663,(R Z7747 u64 64),Z3663,Z3663⟩⟩,⟨⟨Z1004,Z4850,Z1004,Z1004⟩,⟨Z1937,(R Z5734 u106 106),Z1937,Z1937⟩,⟨Z2878,(R (R Z6862 u64 64) u68 68),Z2878,Z2878⟩,Z3878⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4286 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1231,(R Z5279 u107 107),Z1231,Z1231⟩,⟨(R u45 Z2383 45),(R Z6180 u74 74),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3295 124),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4466,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨(R u49 Z2591 49),(R Z6478 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,Z7625,Z3512,Z3512⟩⟩,⟨⟨Z905,(R Z4708 u112 112),Z905,Z905⟩,⟨(R u80 Z1648 80),(R Z5573 u107 107),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2784 u126 126),(R (R Z6720 u68 68) u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3733,Z7846,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4890 u107 107),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2009 103),(R Z5803 u107 107),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2908 49),(R Z6970 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1120 u30 30),(R Z5212 u100 100),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2048,(R Z5978 u68 68),Z2048,Z2048⟩,⟨Z3015,Z7082,Z3015,Z3015⟩⟩,⟨⟨(R u14 Z267 14),(R Z4341 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1251,(R Z5335 u112 112),Z1251,Z1251⟩,⟨(R u113 Z2508 113),(R Z6280 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R (R Z7501 u24 24) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z483 u12 12),(R Z4531 u107 107),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5475 u107 107),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2651,Z6536,Z2651,Z2651⟩,⟨Z3577,(R (R Z7677 u24 24) u64 64),Z3577,Z3577⟩⟩,⟨⟨Z954,Z4802,Z954,Z954⟩,⟨(R (R Z1762 u100 100) u106 106),Z5654,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u103 Z2823 103),(R (R Z6807 u68 68) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1144,Z5234,Z1144,Z1144⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6026 u64 64) u68 68),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7122 u92 92),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z305,Z4377,Z305,Z305⟩,⟨Z1309,Z5369,Z1309,Z1309⟩,⟨(R u49 Z2525 49),(R Z6402 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,Z7531,Z3417,Z3417⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R Z4596 u106 106),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u93 Z1497 93),Z5517,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2705 u61 61),Z6608,(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3620,(R (R Z7711 u64 64) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z984,Z4826,Z984,Z984⟩,⟨(R Z1844 u44 44),(R Z5708 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6831 u68 68) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,(R Z5261 u106 106),Z1184,Z1184⟩,⟨(R u109 Z2317 109),Z6092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7308 u24 24) u75 75),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5404 u107 107),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u113 Z2557 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R (R Z7577 u24 24) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4676 u107 107) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5545 u100 100) u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u62 Z2754 62),Z6682,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3672,Z7770,Z3672,Z3672⟩⟩,⟨⟨(R Z1011 u24 24),Z4855,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1950 u46 46),(R Z5742 u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2882,(R Z6876 u68 68),Z2882,Z2882⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4294 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,(R (R Z5292 u106 106) u107 107),Z1235,Z1235⟩,⟨(R u45 Z2395 45),(R Z6204 u74 74),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7353 u75 75),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4488 u106 106),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1382 u31 31),Z5439,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u113 Z2605 113),(R Z6486 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3525,(R (R Z7633 u24 24) u92 92),Z3525,Z3525⟩⟩,⟨⟨Z921,Z4770,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5583,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2789,(R Z6734 u68 68),Z2789,Z2789⟩,Z3756⟩,⟨⟨(R u29 Z1057 29),Z4900,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2019 103),Z5813,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),(R Z6983 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4012 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R Z5198 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2026 103),(R (R Z5846 u106 106) u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2953 62),(R Z7015 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z247,Z4313,Z247,Z247⟩,⟨Z1240,(R Z5299 u107 107),Z1240,Z1240⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6228 u74 74),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3321,(R Z7366 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z399 80),(R Z4496 u112 112),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5453,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2616 113),(R Z6500 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,(R (R Z7641 u24 24) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z927,(R Z4779 u112 112),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5603 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2802,(R (R Z6747 u64 64) u68 68),Z2802,Z2802⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R Z2053 u39 39),(R (R Z5988 u68 68) u92 92),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3023 u60 60),(R Z7095 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z289,(R Z4350 u112 112),Z289,Z289⟩,⟨(R u29 Z1266 29),Z5348,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u113 Z2513 113),Z6352,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R (R Z7511 u24 24) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z531,Z4537,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R Z5494 u107 107) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2663 124),Z6556,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3591,(R Z7683 u24 24),Z3591,Z3591⟩⟩,⟨⟨Z962,(R Z4808 u112 112),Z962,Z962⟩,⟨(R (R Z1815 u100 100) u107 107),Z5662,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2831,(R (R Z6817 u64 64) u68 68),Z2831,Z2831⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4228 u106 106),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1160,(R Z5241 u107 107),Z1160,Z1160⟩,⟨(R Z2161 u46 46),Z6052,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7162 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4396 u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1321,(R (R Z5377 u100 100) u112 112),Z1321,Z1321⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,Z7552,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z758 80),Z4608,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R Z5525 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 Z2736 62),Z6624,(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3641,(R (R Z7726 u64 64) u92 92),Z3641,Z3641⟩⟩,⟨⟨Z991,Z4838,Z991,Z991⟩,⟨(R u109 Z1906 109),(R Z5718 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2871,(R Z6840 u68 68),Z2871,Z2871⟩,Z3866⟩⟩,⟨⟨⟨Z148,Z4271,Z148,Z148⟩,⟨Z1197,(R Z5268 u100 100),Z1197,Z1197⟩,⟨(R u109 Z2323 109),(R Z6122 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7323 u75 75),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z353,(R Z4446 u107 107),Z353,Z353⟩,⟨Z1362,Z5419,Z1362,Z1362⟩,⟨(R u49 Z2578 49),(R Z6460 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,(R Z7585 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4691 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R Z5554 u112 112),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2772,Z6696,Z2772,Z2772⟩,⟨Z3691,(R Z7807 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z1022,Z4872,Z1022,Z1022⟩,⟨Z1971,(R Z5757 u100 100),Z1971,Z1971⟩,⟨Z2887,(R Z6889 u24 24),Z2887,Z2887⟩,(R Z3947 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R Z5203 u112 112),Z1101,Z1101⟩,⟨Z2030,(R Z5865 u112 112),Z2030,Z2030⟩,⟨(R Z2970 u60 60),(R Z7054 u75 75),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u14 Z258 14),Z4318,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1244,Z5309,Z1244,Z1244⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6248 u24 24) u75 75),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3326,(R Z7390 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z420 1),Z4517,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5459 u112 112),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2634,(R Z6514 u92 92),Z2634,Z2634⟩,⟨Z3559,(R (R Z7651 u24 24) u64 64),Z3559,Z3559⟩⟩,⟨⟨Z933,Z4790,Z933,Z933⟩,⟨Z1725,(R Z5620 u112 112),Z1725,Z1725⟩,⟨(R u103 Z2816 103),(R (R Z6794 u24 24) u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4194,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1135,Z5224,Z1135,Z1135⟩,⟨(R u103 Z2060 103),(R Z6006 u68 68),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3032 124),(R Z7106 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z296,Z4366,Z296,Z296⟩,⟨(R u93 Z1286 93),(R Z5356 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2517 113),(R Z6360 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R Z7517 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z536 u12 12),(R Z4556 u100 100),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5502 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2672 124),Z6572,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3613,(R Z7691 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z970,Z4815,Z970,Z970⟩,⟨Z1824,(R Z5671 u100 100),Z1824,Z1824⟩,⟨Z2840,(R (R Z6821 u24 24) u68 68),Z2840,Z2840⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4236 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5247,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R Z2212 u44 44),(R Z6060 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7203 u24 24) u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z332,(R Z4402 u112 112),Z332,Z332⟩,⟨(R Z1328 u30 30),(R Z5385 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R Z7563 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4654 u106 106) u112 112),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1582 93),Z5531,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2745 62),Z6660,(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3649,Z7735,Z3649,Z3649⟩⟩,⟨⟨Z998,Z4845,Z998,Z998⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨Z2875,(R Z6850 u68 68),Z2875,Z2875⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4277,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1228,(R Z5273 u100 100),Z1228,Z1228⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(R (R Z7334 u24 24) u75 75),Z3260,Z3260⟩⟩,⟨⟨Z366,(R Z4452 u112 112),Z366,Z366⟩,⟨Z1369,(R Z5426 u112 112),Z1369,Z1369⟩,⟨(R u49 Z2588 49),(R Z6472 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,(R Z7611 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z896,(R Z4705 u112 112),Z896,Z896⟩,⟨(R u80 Z1642 80),(R Z5568 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2781 u126 126),(R Z6712 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3715,(R Z7842 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4885 u106 106),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1975,(R (R Z5782 u100 100) u112 112),Z1975,Z1975⟩,⟨Z2891,(R Z6958 u64 64),Z2891,Z2891⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5209,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2045,(R (R Z5968 u68 68) u75 75),Z2045,Z2045⟩,⟨Z2999,(R Z7060 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z264 14),Z4326,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1248,(R Z5330 u100 100),Z1248,Z1248⟩,⟨(R u49 Z2505 49),(R Z6272 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z476 14),(R Z4528 u106 106),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1418,(R (R Z5467 u100 100) u107 107),Z1418,Z1418⟩,⟨Z2647,(R Z6528 u92 92),Z2647,Z2647⟩,⟨Z3569,(R (R Z7666 u24 24) u64 64),Z3569,Z3569⟩⟩,⟨⟨Z943,Z4799,Z943,Z943⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5642 u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2820,(R Z6801 u68 68),Z2820,Z2820⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z5229 u107 107),Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R Z6016 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3051 u107 107),(R (R Z7117 u24 24) u64 64),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R u93 Z1299 93),(R Z5366 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2522,Z6392,Z2522,Z2522⟩,⟨Z3393,Z7523,Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4572 u100 100) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5514 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2687 49),Z6588,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3617,(R (R Z7704 u64 64) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z980,(R Z4821 u112 112),Z980,Z980⟩,⟨Z1831,(R Z5694 u107 107),Z1831,Z1831⟩,⟨Z2852,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2852,Z2852⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4254,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,Z5254,Z1180,Z1180⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R (R Z7237 u24 24) u64 64) u74 74),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z340,Z4418,Z340,Z340⟩,⟨Z1342,(R Z5399 u106 106),Z1342,Z1342⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,(R Z7570 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z830,(R Z4672 u106 106),Z830,Z830⟩,⟨(R u93 Z1592 93),(R Z5537 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2750,Z6674,Z2750,Z2750⟩,⟨Z3665,(R Z7758 u64 64),Z3665,Z3665⟩⟩,⟨⟨Z1005,(R Z4852 u106 106),Z1005,Z1005⟩,⟨Z1940,(R Z5737 u106 106),Z1940,Z1940⟩,⟨Z2879,(R Z6869 u68 68),Z2879,Z2879⟩,Z3879⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4288 u106 106),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1232,(R Z5280 u112 112),Z1232,Z1232⟩,⟨(R u45 Z2385 45),(R Z6184 u74 74),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3297 124),(R (R Z7344 u75 75) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u80 Z381 80),Z4470,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1376,Z5434,Z1376,Z1376⟩,⟨(R u113 Z2602 113),(R Z6480 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R Z7626 u64 64),Z3517,Z3517⟩⟩,⟨⟨Z906,Z4718,Z906,Z906⟩,⟨(R u80 Z1652 80),(R Z5576 u107 107),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2785 u126 126),(R Z6725 u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3735,(R Z7847 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1042,(R Z4893 u107 107),Z1042,Z1042⟩,⟨(R u103 Z2010 103),(R Z5806 u107 107),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2913 49),(R (R Z6971 u24 24) u92 92),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5213,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2049,(R Z5980 u68 68),Z2049,Z2049⟩,⟨Z3016,(R Z7083 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z270,(R Z4342 u106 106),Z270,Z270⟩,⟨Z1252,Z5340,Z1252,Z1252⟩,⟨(R u113 Z2509 113),(R Z6284 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,(R Z7502 u24 24),Z3341,Z3341⟩⟩,⟨⟨Z524,(R Z4533 u112 112),Z524,Z524⟩,⟨(R u29 Z1477 29),(R Z5476 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2652 u60 60),Z6540,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3581,(R Z7678 u24 24),Z3581,Z3581⟩⟩,⟨⟨Z955,(R Z4803 u100 100),Z955,Z955⟩,⟨Z1765,(R Z5656 u106 106),Z1765,Z1765⟩,⟨(R u103 Z2827 103),(R Z6809 u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4216 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1145,Z5236,Z1145,Z1145⟩,⟨Z2146,(R (R Z6028 u64 64) u68 68),Z2146,Z2146⟩,⟨(R u124 Z3083 124),(R Z7123 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z306,Z4378,Z306,Z306⟩,⟨Z1310,Z5372,Z1310,Z1310⟩,⟨(R u49 Z2526 49),(R Z6404 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3422,Z7540,Z3422,Z3422⟩⟩,⟨⟨Z724,(R Z4597 u107 107),Z724,Z724⟩,⟨(R u93 Z1498 93),Z5520,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2708 113),Z6610,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,(R Z7718 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z985,Z4827,Z985,Z985⟩,⟨(R u45 Z1879 45),(R (R Z5710 u100 100) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6833 u68 68) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4263,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z5262 u107 107),Z1186,Z1186⟩,⟨(R u109 Z2318 109),(R Z6098 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R (R Z7309 u75 75) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u103 Z344 103),Z4428,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5408 u112 112),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u113 Z2558 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,(R Z7578 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4677 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R (R Z5546 u100 100) u112 112),Z1606,Z1606⟩,⟨Z2757,Z6684,Z2757,Z2757⟩,⟨Z3675,(R Z7775 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z1012 u24 24),Z4858,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1962,(R Z5743 u112 112),Z1962,Z1962⟩,⟨Z2883,(R (R Z6877 u64 64) u68 68),Z2883,Z2883⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4296 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1236,(R (R Z5293 u106 106) u112 112),Z1236,Z1236⟩,⟨(R u45 Z2398 45),(R Z6212 u74 74),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,(R (R Z7361 u64 64) u75 75),Z3317,Z3317⟩⟩,⟨⟨Z389,(R Z4492 u107 107),Z389,Z389⟩,⟨(R Z1383 u31 31),Z5442,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2612 113),(R Z6488 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,(R (R Z7634 u24 24) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z922,Z4771,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2791,(R Z6735 u68 68),Z2791,Z2791⟩,Z3758⟩,⟨⟨Z1065,Z5193,Z1065,Z1065⟩,⟨(R u103 Z2022 103),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R Z6986 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4013,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2027 103),(R (R Z5853 u107 107) u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2963 62),Z7029,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u14 Z249 14),Z4314,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1241,(R Z5302 u107 107),Z1241,Z1241⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6232 u64 64) u74 74),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3323,(R (R Z7369 u64 64) u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z402 u68 68),Z4498,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R Z1408 u92 92),Z5455,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2617 113),(R Z6504 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3538,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3538,Z3538⟩⟩,⟨⟨Z930,Z4780,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2805,(R (R Z6766 u68 68) u75 75),Z2805,Z2805⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,Z5221,Z1132,Z1132⟩,⟨(R Z2054 u39 39),(R Z5992 u68 68),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u124 Z3026 124),(R Z7096 u92 92),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z292,(R Z4351 u112 112),Z292,Z292⟩,⟨(R u29 Z1267 29),Z5351,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u113 Z2514 113),(R Z6354 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7513 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z532,Z4538,Z532,Z532⟩,⟨(R u93 Z1487 93),(R Z5495 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2665 124),Z6560,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3594,(R (R Z7684 u24 24) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z967,Z4809,Z967,Z967⟩,⟨Z1819,(R (R Z5666 u100 100) u107 107),Z1819,Z1819⟩,⟨(R u103 Z2832 103),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3817⟩⟩,⟨⟨⟨Z88,(R Z4231 u107 107),Z88,Z88⟩,⟨Z1161,(R Z5242 u112 112),Z1161,Z1161⟩,⟨Z2205,(R Z6054 u24 24),Z2205,Z2205⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7165,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4397 u107 107),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,(R Z5378 u100 100),Z1322,Z1322⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z7556 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z760 80),Z4620,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1552 u78 78) u126 126),(R Z5526 u107 107),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨Z2737,(R Z6628 u64 64),Z2737,Z2737⟩,⟨Z3642,(R (R Z7729 u64 64) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z992,(R Z4842 u106 106),Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5719 u107 107),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2872,(R Z6842 u68 68),Z2872,Z2872⟩,Z3868⟩⟩,⟨⟨⟨Z154,(R Z4273 u100 100),Z154,Z154⟩,⟨Z1198,(R (R Z5270 u100 100) u106 106),Z1198,Z1198⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R Z7324 u75 75),Z3242,Z3242⟩⟩,⟨⟨Z354,(R Z4449 u112 112),Z354,Z354⟩,⟨Z1363,Z5420,Z1363,Z1363⟩,⟨(R u49 Z2579 49),(R Z6462 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R (R Z7587 u64 64) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z883,(R Z4693 u112 112),Z883,Z883⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5555,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2773,(R Z6700 u64 64),Z2773,Z2773⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩,⟨⟨Z1028,Z4875,Z1028,Z1028⟩,⟨Z1972,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1972,Z1972⟩,⟨Z2888,(R Z6890 u92 92),Z2888,Z2888⟩,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5204,Z1102,Z1102⟩,⟨Z2041,(R Z5956 u68 68),Z2041,Z2041⟩,⟨(R u124 Z2976 124),(R Z7055 u75 75),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u14 Z261 14),Z4320,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1245,(R Z5317 u100 100),Z1245,Z1245⟩,⟨(R u49 Z2490 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z7489 u24 24),Z3327,Z3327⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4518,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R Z1412 u75 75),Z5460,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2635,(R Z6516 u92 92),Z2635,Z2635⟩,⟨Z3561,(R Z7654 u24 24),Z3561,Z3561⟩⟩,⟨⟨Z934,(R Z4792 u106 106),Z934,Z934⟩,⟨Z1735,(R (R Z5633 u106 106) u112 112),Z1735,Z1735⟩,⟨Z2817,(R (R Z6795 u68 68) u92 92),Z2817,Z2817⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1136,(R Z5225 u100 100),Z1136,Z1136⟩,⟨(R u103 Z2066 103),(R Z6008 u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u124 Z3034 124),(R (R Z7107 u24 24) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4368,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5357 u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2518 113),Z6378,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,(R Z7519 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4564 u100 100) u106 106),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),Z5509,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2677 u100 100),Z6580,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3614,(R Z7694 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z971,Z4817,Z971,Z971⟩,⟨Z1825,(R Z5675 u112 112),Z1825,Z1825⟩,⟨Z2841,(R (R Z6823 u24 24) u68 68),Z2841,Z2841⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4238,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5249,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u45 Z2303 45),Z6064,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7207 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4403 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1329 u30 30),Z5386,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R Z7566 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4655 u106 106) u112 112),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1583 93),Z5533,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2747,Z6664,Z2747,Z2747⟩,⟨Z3651,(R Z7740 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z999,Z4848,Z999,Z999⟩,⟨Z1934,(R (R Z5732 u106 106) u107 107),Z1934,Z1934⟩,⟨Z2876,(R (R Z6855 u64 64) u68 68),Z2876,Z2876⟩,Z3876⟩⟩,⟨⟨⟨Z164,Z4278,Z164,Z164⟩,⟨Z1229,(R Z5276 u100 100),Z1229,Z1229⟩,⟨(R (R (R (R Z2381 u78 78) u106 106) u112 112) u126 126),(R Z6166 u64 64),(R (R (R (R Z2381 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3261,(R (R Z7335 u24 24) u75 75),Z3261,Z3261⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4454,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1370,Z5427,Z1370,Z1370⟩,⟨(R u49 Z2589 49),(R Z6474 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩,⟨⟨Z898,(R Z4706 u112 112),Z898,Z898⟩,⟨(R u80 Z1646 80),(R Z5571 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2782 u126 126),(R Z6718 u68 68),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3719,Z7844,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4888 u106 106),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1976,(R (R Z5797 u106 106) u112 112),Z1976,Z1976⟩,⟨Z2892,(R Z6959 u24 24),Z2892,Z2892⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5210,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2046,(R Z5974 u68 68),Z2046,Z2046⟩,⟨Z3011,(R Z7062 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z265 14),Z4334,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1249,(R Z5333 u106 106),Z1249,Z1249⟩,⟨(R u113 Z2506 113),(R Z6274 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z477 14),(R Z4529 u107 107),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1424,(R (R Z5468 u100 100) u112 112),Z1424,Z1424⟩,⟨(R Z2649 u60 60),(R (R Z6530 u64 64) u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3572,(R Z7674 u24 24),Z3572,Z3572⟩⟩,⟨⟨Z944,Z4800,Z944,Z944⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5643 u112 112),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u103 Z2821 103),(R (R Z6805 u64 64) u68 68),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4204,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z5230 u112 112),Z1142,Z1142⟩,⟨(R u45 Z2095 45),(R Z6020 u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3079 124),(R Z7118 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z302,Z4375,Z302,Z302⟩,⟨Z1304,(R Z5367 u107 107),Z1304,Z1304⟩,⟨(R u49 Z2523 49),(R Z6398 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,Z7525,Z3395,Z3395⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4576 u100 100),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1495 93),(R Z5515 u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2688 49),Z6596,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,(R Z7706 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z982,Z4822,Z982,Z982⟩,⟨Z1834,(R Z5698 u112 112),Z1834,Z1834⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6829 u68 68) u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4258,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R Z5258 u100 100),Z1181,Z1181⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z7285 u74 74),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4422,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5402 u106 106),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u113 Z2555 113),(R Z6446 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,(R Z7572 u24 24),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4674 u107 107) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5538,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u62 Z2751 62),Z6676,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3668,Z7761,Z3668,Z3668⟩⟩,⟨⟨Z1009,(R Z4853 u107 107),Z1009,Z1009⟩,⟨Z1943,(R (R Z5738 u107 107) u112 112),Z1943,Z1943⟩,⟨Z2880,(R Z6871 u68 68),Z2880,Z2880⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4290 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1233,Z5281,Z1233,Z1233⟩,⟨(R u45 Z2386 45),(R (R Z6186 u24 24) u74 74),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3299,(R (R Z7345 u75 75) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z382,(R Z4476 u100 100),Z382,Z382⟩,⟨Z1380,(R Z5436 u106 106),Z1380,Z1380⟩,⟨(R u113 Z2603 113),(R Z6482 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,(R Z7629 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z907,Z4720,Z907,Z907⟩,⟨(R Z1654 u92 92),(R Z5577 u112 112),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2786 u126 126),(R Z6729 u68 68),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3739,(R Z7848 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4894 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2012 103),(R Z5807 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2916 u61 61),(R Z6974 u24 24),(R Z2916 u61 61),(R Z2916 u61 61)⟩,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R Z5215 u106 106),Z1122,Z1122⟩,⟨Z2050,(R (R Z5982 u24 24) u68 68),Z2050,Z2050⟩,⟨Z3017,(R Z7084 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z276,(R Z4344 u106 106),Z276,Z276⟩,⟨Z1253,Z5341,Z1253,Z1253⟩,⟨(R u113 Z2510 113),(R Z6288 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z7503 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z525,(R Z4534 u112 112),Z525,Z525⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R Z5489 u106 106) u112 112),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2653 u60 60),Z6548,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3582,(R Z7680 u24 24),Z3582,Z3582⟩⟩,⟨⟨Z957,Z4804,Z957,Z957⟩,⟨(R Z1787 u39 39),(R Z5657 u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2828,(R Z6810 u68 68),Z2828,Z2828⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5237 u100 100),Z1146,Z1146⟩,⟨Z2156,Z6032,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7127 u64 64) u92 92),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z308,Z4386,Z308,Z308⟩,⟨Z1311,(R Z5373 u100 100),Z1311,Z1311⟩,⟨(R u49 Z2527 49),(R Z6406 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3424,Z7543,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z4602 u112 112),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1499 93),Z5521,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2713 113),Z6612,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3633,(R Z7720 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z986,(R Z4832 u107 107),Z986,Z986⟩,⟨(R Z1894 u39 39),(R (R Z5711 u100 100) u107 107),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2867,(R (R Z6834 u68 68) u92 92),Z2867,Z2867⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z5263 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2319 109),(R Z6100 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7311 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4432 u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1358 u74 74),(R Z5411 u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2575,(R Z6454 u24 24),Z2575,Z2575⟩,⟨Z3489,(R Z7580 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4679 u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R Z5550 u100 100),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨Z2763,(R Z6686 u64 64),Z2763,Z2763⟩,⟨Z3677,Z7789,Z3677,Z3677⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z4863 u100 100) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1963,(R Z5746 u112 112),Z1963,Z1963⟩,⟨Z2884,(R (R Z6880 u64 64) u68 68),Z2884,Z2884⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4298,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1237,(R Z5294 u106 106),Z1237,Z1237⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6214 u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3318,(R Z7362 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z393 80),(R Z4493 u112 112),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1386 u31 31),Z5443,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2613 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,(R (R Z7635 u24 24) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z923,Z4772,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2792,(R (R Z6736 u24 24) u68 68),Z2792,Z2792⟩,Z3759⟩,⟨⟨(R u93 Z1070 93),Z5194,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2023 103),(R (R Z5839 u106 106) u107 107),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,(R (R Z6991 u64 64) u92 92),Z2942,Z2942⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32916 ok32916)
