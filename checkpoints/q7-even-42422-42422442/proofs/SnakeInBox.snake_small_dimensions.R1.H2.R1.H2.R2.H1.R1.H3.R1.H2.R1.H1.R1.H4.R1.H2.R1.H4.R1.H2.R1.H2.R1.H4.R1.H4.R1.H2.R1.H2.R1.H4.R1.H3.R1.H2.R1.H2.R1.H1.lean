import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s39582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131113) (lf 8559964868217642598414) (lf 57349)) (node (lf 123158188507292) (lf 11544059948) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564827) (lf 7527172381168909221904) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 9298167925027583557696) (lf 8389369933) (lf 8389369933))) (node (node (lf 1188959098322862084) (lf 3514795) (lf 9076590800270807924758) (lf 1188959098322862084)) (node (lf 15772000427) (lf 864777994370547742) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 116560312827956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3522871) (lf 8707755012281399296048) (lf 9961448974183116652550)) (node (lf 62126769446959) (lf 1135006073083625524) (lf 62126769446959) (lf 62126769446959)) (node (lf 129757137707210) (lf 8264961085922410414108) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823949) (lf 1071947981182058534) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957683957892) (lf 3260777) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1008923970718318659) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 8264952088618760306734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662547) (lf 6493893499862860808200) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597575) (lf 136905641238745) (lf 7305739393590442262542) (lf 1597575)) (node (lf 12148121765) (lf 13691543628) (lf 12148121765) (lf 12148121765)) (node (lf 12953559221) (lf 109961632350236) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 9150593979034708475980) (lf 6376054815) (lf 6376054815))) (node (node (lf 5033287691) (lf 3457297) (lf 747687703466000420) (lf 5033287691)) (node (lf 90673421238059478307602444) (lf 864785690951942188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1098963530759962638) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3178821) (lf 9076861034940148318264) (lf 26939175854089)) (node (lf 11879702673) (lf 900825483422752832) (lf 11879702673) (lf 11879702673)) (node (lf 44535388905489) (lf 9150359766565317345310) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929839) (lf 891813891691561016) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851410) (lf 3252619) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107859607) (lf 1135039060579942512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 9150485876150976970798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576181) (lf 1044909887320522760) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630683653) (lf 139104664527037) (lf 1098956382189256718) (lf 4630683653)) (node (lf 15503581351) (lf 16644595832) (lf 15503581351) (lf 15503581351)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 96767426125872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3440927) (lf 1071946878650286116) (lf 42334217805837)) (node (lf 61026184060967) (lf 1116999921515298860) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 136353133035596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 792716001010737174) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731940489) (lf 3539277) (lf 1107994367903793222) (lf 9731940489)) (node (lf 3691405331) (lf 1135012670153392192) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 9150593953745941037086) (lf 14430134419) (lf 14430134419)) (node (lf 1958063) (lf 108862053679174) (lf 1958063) (lf 1958063))) (node (node (lf 85837127663780156267462668) (lf 13087408144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 131951059927056) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 8855301945472603127860) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298262528114529304756) (lf 8707529812508821061644) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764852231) (lf 8389533761) (lf 1098959680724041748) (lf 4764852231)) (node (lf 15637880997) (lf 918841536836894748) (lf 15637880997) (lf 15637880997)) (node (lf 12953559225) (lf 138550008840236) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1071941932593037320) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3375405) (lf 1062940778772955174) (lf 112711552835717)) (node (lf 96218744414351) (lf 1080959575597277230) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 138555109113976) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 891802896575283236) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 3359067) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661720085) (lf 1080976071694614604) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007239381) (lf 8855301941074556616748) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 1098997066737025112) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572064459407374) (lf 1080953530431176720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526453) (lf 8855211853688846254096) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 8855446061760190873654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440055) (lf 76971183210508) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 548871) (lf 66528306077753) (lf 8560027918612425900046) (lf 548871)) (node (lf 303139) (lf 11677491246) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 8855355968876922372112) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 7822338331533634011208) (lf 15101305037) (lf 15101305037))) (node (node (lf 1188989885118226438) (lf 3227913) (lf 82468741349398) (lf 1188989885118226438)) (node (lf 1417261) (lf 1008895937332641822) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 138550545711156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 698140415144149006) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3359035) (lf 8707836077074692112432) (lf 9731956871)) (node (lf 62125695672337) (lf 954863182198366262) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062970472097464460) (lf 7896125283639350624284) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 828759098861748272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371475) (lf 3244399) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 1080987066810892384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8264961095818015064110) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019665060905138) (lf 666607517010395144) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1335443) (lf 1121531563521933528) (lf 8707691943194918322190) (lf 1335443)) (node (lf 15369281669) (lf 14228676692) (lf 15369281669) (lf 15369281669)) (node (lf 12685058221) (lf 123155772080156) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 9298276018015710412876) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3162391) (lf 7969786163542802956324) (lf 11476787339)) (node (lf 103915728511117) (lf 918828892922937388) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 138551351017536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 747682760227078164) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3342661) (lf 118753162035268) (lf 44531361882121)) (node (lf 11879686289) (lf 918841539252813888) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 8264925058224903012382) (lf 62128917192777) (lf 62128917192777)) (node (lf 1648378493627318318) (lf 1062950677531951160) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 135801968418983) (lf 85771570872336) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 8265105211006091182126) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028021) (lf 972852292208951304) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11074084997) (lf 139104060407996) (lf 8707908115977032499214) (lf 11074084997)) (node (lf 11208532105) (lf 734173611149213724) (lf 11208532105) (lf 11208532105)) (node (lf 12953575583) (lf 138549069316126) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 698139315229851656) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 3178789) (lf 6789194543922755797030) (lf 86321394720907)) (node (lf 34637770711055) (lf 864786796906020910) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502125705) (lf 131955623329876) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835899593) (lf 85222218039318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792713258540826760) (lf 3391829) (lf 1062968266563715152) (lf 792713258540826760)) (node (lf 16308936883) (lf 918844286085726280) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 6715398563727063498796) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856913489) (lf 1071965573368102982) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684861581) (lf 878297594512916496) (lf 12684861581) (lf 12684861581)) (node (lf 66524816023605) (lf 6641530507245635469328) (lf 66524816023605) (lf 66524816023605)) (node (lf 136904298930377) (lf 8855337974269622157364) (lf 136904298930377) (lf 136904298930377)) (node (lf 13798705064518622167126) (lf 738667310071709708) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 9597689991) (lf 8120967233) (lf 9076861015148939018260) (lf 9597689991)) (node (lf 15637815433) (lf 1080949679992627228) (lf 15637815433) (lf 15637815433)) (node (lf 565315) (lf 109962840309806) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 698139315498287116) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 3359023) (lf 828759093828583472) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 1135002774548742190) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 8855148809891132719132) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1062939682415673380) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 3539291) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740197) (lf 1117004865827602499) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679573217428) (lf 8265060173910305767468) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 1099005862830047336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671595665) (lf 1116971880478695440) (lf 10671595665) (lf 10671595665)) (node (lf 1116998273120780468) (lf 7379481334988652527632) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 7896125303430559924288) (lf 1728715) (lf 1728715)) (node (lf 135805995245751) (lf 972854491232206860) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1106053) (lf 8120901689) (lf 6789194530728616263694) (lf 1106053)) (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 9298239956233342550032) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490004103) (lf 3195149) (lf 8781541974282720559126) (lf 13490004103)) (node (lf 59926672416805) (lf 1116979577060089886) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 117659958689846) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 828747553117241358) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 3506491) (lf 101160439021624) (lf 10671480967)) (node (lf 11216124826914795126800) (lf 1080963973643788342) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040681615) (lf 9150548916650155622428) (lf 16040681615) (lf 16040681615)) (node (lf 139104127393965) (lf 96767425773616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044239291965446) (lf 3457393) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424767508519) (lf 1117015860944044099) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 7896071250339426730030) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 828737102790721544) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 872488965) (lf 1121530463204868280) (lf 891790796914212878) (lf 872488965)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 94568603549726) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 9150666042126304673878) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3375389) (lf 891802890871013412) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 1008900885470511148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196226605860044900) (lf 85222083919892) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10035389090457605750792) (lf 3260743) (lf 1071975465952673860) (lf 10035389090457605750792)) (node (lf 132503030833297) (lf 1008911876090257472) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473473078755400) (lf 8264961087021922041886) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194343) (lf 108862053597252) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286299) (lf 3391869) (lf 1286299) (lf 1286299)) (node (lf 135802505322647) (lf 98965710602256) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 9150593962542034059310) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664461525) (lf 9076861008551869251592) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 738671712145571973) (lf 16510730430) (lf 738671708118220820) (lf 738671712145571973)) (node (lf 15637815463) (lf 783715955829489692) (lf 15637815463) (lf 15637815463)) (node (lf 1564855) (lf 105564659515436) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 792718755695558664) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3309861) (lf 9002803832771928522790) (lf 112710479093899)) (node (lf 91277957880799342247591950) (lf 918829992434565166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 118760746303624) (lf 131955757547606) (lf 118760746303624) (lf 118760746303624)) (node (lf 16712081641) (lf 1062934734277804054) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 3359063) (lf 1099005860212703312) (lf 10134659219)) (node (lf 1482805) (lf 1117002669690388552) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 8264925065921484406828) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856716849) (lf 127553751547984) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121506572181645) (lf 900809545336029200) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405189058732695606) (lf 7526983229984559317008) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1117015867454570696) (lf 9150539922645040398388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13798705064517816729654) (lf 7305703363693911605260) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 7305658333195195957270) (lf 10134610055)) (node (lf 1044931881714614408) (lf 1134996726765027356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 792718755963994124) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3178801) (lf 9002839867066505691184) (lf 1171471)) (node (lf 8781442908838841073806) (lf 954862087988478004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 8264916049926136627228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 792724804284579878) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3440993) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 1135019269370642508) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 8265105209906579554348) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 1108015258624950299) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15100797073) (lf 1135014318145765392) (lf 15100797073) (lf 15100797073)) (node (lf 417835) (lf 7527082309176361648144) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 8855392024062220468288) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 8707836057283482812428) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1597573) (lf 136905775554745) (lf 7969786151448175050766) (lf 1597573)) (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107765) (lf 95667980976156) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 8265096220299510841420) (lf 16980353181) (lf 16980353181))) (node (node (lf 900799099506311300) (lf 3244303) (lf 1062931982679932950) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 783720904101576748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 972862741193359374) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3473729) (lf 1044936275599687736) (lf 1187857)) (node (lf 106114751783085) (lf 1116999922186387510) (lf 106114751783085) (lf 106114751783085)) (node (lf 15973564558) (lf 9298239962830412316700) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007368015970476) (lf 1071953478740197424) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532423) (lf 3342709) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633159703) (lf 1117024657037197379) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270019068102) (lf 7527172397661583638574) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104933028083) (lf 9002839845076273135624) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 9076689875064563744782) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 16107044931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 105563719991326) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 9298240000213807661152) (lf 843843) (lf 843843))) (node (node (lf 42333143965709) (lf 3490077) (lf 7969885242734605287460) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1080958476085649452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166948361) (lf 116561923440716) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860028488) (lf 1098963531162615828) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 97316511015053) (lf 3391821) (lf 972886377069412422) (lf 97316511015053)) (node (lf 132504104607889) (lf 1080971125838446656) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 8855337962174994251806) (lf 14430150867) (lf 14430150867)) (node (lf 1958123) (lf 129752774836292) (lf 1958123) (lf 1958123))) (node (node (lf 1286173) (lf 3342721) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 112159850332176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 9298276001523035996206) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298276040563618513108) (lf 6493920523659648335884) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2617319431) (lf 8389599345) (lf 9002803822876323872788) (lf 2617319431)) (node (lf 12416589989) (lf 864780749122306076) (lf 12416589989) (lf 12416589989)) (node (lf 4362543153) (lf 117659287601196) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 85221278613512) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 3227943) (lf 972868784883269670) (lf 112710479126669)) (node (lf 97318524510351) (lf 1008901980485435427) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 792723704772952100) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3211609) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 33538930286629) (lf 963882476215304259) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 8855247897879028072492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 135250333057104) (lf 7584194609) (lf 7584194609))) (node (node (lf 52228882882575) (lf 918813493921603600) (lf 52228882882575) (lf 52228882882575)) (node (lf 136901614297269) (lf 7084324422609508073488) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007709) (lf 9298239976024551850036) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 7969822179145682452492) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13355901063) (lf 3293443) (lf 792716003158392854) (lf 13355901063)) (node (lf 1400875) (lf 783715955963707422) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 100067638165556) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 891797947766325260) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3391797) (lf 972874282441408560) (lf 25840603750411)) (node (lf 35737416622125) (lf 1080962874132160564) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 7896017197248293535772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 91269867634726) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810733704834072708) (lf 3309923) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 1117009266760155220) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9298167914032467279916) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506990739632) (lf 1108016360619688046) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 15101075613) (lf 13087506460) (lf 15101075613) (lf 15101075613)) (node (lf 1548459) (lf 7527091316375616405520) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 9150548936441364922432) (lf 6510321693) (lf 6510321693)) (node (lf 8121147449) (lf 9076861010750892507148) (lf 8121147449) (lf 8121147449)))))) (node (node (node (node (node (lf 155653) (lf 8121131097) (lf 6493992582353198022670) (lf 155653)) (node (lf 1008911880251736208) (lf 11543273516) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1466539) (lf 7896107262643771342864) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 9150666030031676768320) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205138888510980100) (lf 3547567) (lf 7305739397988488773654) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 918821190502998046) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 123157382692916) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196806) (lf 3178809) (lf 9002902917461288992816) (lf 9961448981879765196806)) (node (lf 62125695688721) (lf 864791188510081078) (lf 62125695688721) (lf 62125695688721)) (node (lf 120960038027404) (lf 7896071240443822080028) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057823917) (lf 1098969578946330662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087519248516) (lf 3309929) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759956) (lf 1080981565829988419) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 7379517380278345973806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 639585919246123016) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1204363) (lf 136905641238713) (lf 828740402130911246) (lf 1204363)) (node (lf 11611185285) (lf 13690830915) (lf 11611185285) (lf 11611185285)) (node (lf 12953559213) (lf 112160655638556) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 9298167931624653324364) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3358995) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 97318390292621) (lf 878307491996762156) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1107970730014720014) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3195205) (lf 108857020432452) (lf 44531361898505)) (node (lf 106114751783057) (lf 900827140743299136) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192781) (lf 7379481342685233922078) (lf 62128917192781) (lf 62128917192781)) (node (lf 1648379043718709350) (lf 101165472284728) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 963870385950048390) (lf 3277175) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 1135043456478969976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8265060175009817395246) (lf 1777753) (lf 1777753)) (node (lf 134706483601589) (lf 891787498379329544) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 139104597410012) (lf 1107963581578215438) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 129752774959212) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3473695) (lf 1098968476817162276) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 1135001675037114412) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 138552156323916) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 792718756635082774) (lf 15638257865) (lf 15638257865))) (node (node (lf 97316510998665) (lf 3178833) (lf 8560262136579375169606) (lf 97316510998665)) (node (lf 7717969971) (lf 1135012667535679552) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 9298167906335885885470) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 972886381565771846) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 774708755769425936) (lf 10537312397) (lf 10537312397)) (node (lf 35737953558581) (lf 136349106503696) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 9150449850652492824628) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040562678857908) (lf 8707538819708075819020) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2617434119) (lf 8389402689) (lf 891794095449096212) (lf 2617434119)) (node (lf 15637717129) (lf 1008895937198424092) (lf 15637717129) (lf 15637717129)) (node (lf 12953559217) (lf 98967723868206) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 1098963530357309448) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3391789) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 131403384971431) (lf 1080971124630487086) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 6641539521041959993372) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 90170356006948) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 3391835) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 1080976068271767619) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 7527172396562072010796) (lf 121510599237781) (lf 121510599237781)) (node (lf 7583965233) (lf 1108004265991782488) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546511) (lf 1080943082922860560) (lf 10671546511) (lf 10671546511)) (node (lf 136902151184565) (lf 9150359758868735950864) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 9298167919530025418806) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 1062926485121695756) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 155659) (lf 66528305946681) (lf 7305658328797149446158) (lf 155659)) (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 9150539902853831098384) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 8855355999663247949896) (lf 16980386013) (lf 16980386013))) (node (node (lf 1188989885118226436) (lf 3260681) (lf 972859988790247446) (lf 1188989885118226436)) (node (lf 26941055131661) (lf 1080953531370700830) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 105565330604086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671497359) (lf 3391803) (lf 9003074054247129382960) (lf 10671497359)) (node (lf 62126769446929) (lf 963870386754863158) (lf 62126769446929) (lf 62126769446929)) (node (lf 129757137707148) (lf 8265060165114212745244) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 828759096714264624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1080987063388209219) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 8855256906177794457646) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 738665111048454152) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 1121531563521933496) (lf 9002839848374808018958) (lf 1597587)) (node (lf 99517413499013) (lf 14362632278) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 131951865233436) (lf 12685058205) (lf 12685058205)) (node (lf 15101296856) (lf 9298167936022699835476) (lf 15101296856) (lf 15101296856))) (node (node (lf 13624270987) (lf 3211543) (lf 8707655926492527198244) (lf 13624270987)) (node (lf 130304007577741) (lf 918841537910636588) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 792718756500865044) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3162439) (lf 127550328799300) (lf 44533509398541)) (node (lf 16174686381) (lf 954868679756505152) (lf 16174686381) (lf 16174686381)) (node (lf 53331750363153) (lf 7822230222052832739358) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1071957876786708536) (lf 16175194347) (lf 16175194347))) (node (node (lf 237595) (lf 3187075) (lf 237595) (lf 237595)) (node (lf 135801968418967) (lf 86871082516496) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 8855401021365870575662) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641205973) (lf 1044909887320621064) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000375941) (lf 1139544861982818492) (lf 9003056021156922195982) (lf 10000375941)) (node (lf 15637733541) (lf 774708756574732316) (lf 15637733541) (lf 15637733541)) (node (lf 1581247) (lf 95669054717996) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 698140414741495816) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3195173) (lf 792724798446108710) (lf 95117487743115)) (node (lf 61026049777679) (lf 864786790463569966) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 136353669906516) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016101) (lf 891797948437413910) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3424597) (lf 1071975465952673872) (lf 1204243)) (node (lf 12282388627) (lf 918844288233209928) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7084333445201925619756) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913457) (lf 1098987171132375110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832345229) (lf 864780748316999696) (lf 14832345229) (lf 14832345229)) (node (lf 1405158271937331252) (lf 7379400270195359711248) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1008925627905638600) (lf 8265060178308352278580) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798705064518622167094) (lf 8707601870102859120652) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 10134560903) (lf 7584096321) (lf 7305649325995941199894) (lf 10134560903)) (node (lf 15637880969) (lf 1116982328255512604) (lf 15637880969) (lf 15637880969)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 698140415009931276) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 3408175) (lf 7969822198936891752496) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 819754099167117364) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 9150296715071022415900) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1071946881670430756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645083369476) (lf 3318163) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973740181) (lf 1117004870861127756) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 8855355984270085161004) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192074417) (lf 1108013062084804712) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12953313437) (lf 1116999919636250640) (lf 12953313437) (lf 12953313437)) (node (lf 499763) (lf 7527055287578597376016) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 8855355995265201438784) (lf 1728667) (lf 1728667)) (node (lf 16577781975) (lf 1062926485121794060) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 66527500640313) (lf 792711604306575374) (lf 1138821)) (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 9298275985030361579536) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 9298167929425630068808) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731907717) (lf 3244301) (lf 9076689879462610255894) (lf 9731907717)) (node (lf 59926672416781) (lf 1116999920575774750) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 123157516910646) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 85221681168398) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3350935) (lf 972878680487919672) (lf 11745222791)) (node (lf 11216124835161333678096) (lf 1080971125167358006) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040648847) (lf 8855446047466539712540) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167116) (lf 972874286937866288) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 1135030262339436640) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 8265006131814288850990) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 7305739390291907379208) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409359877) (lf 1024123) (lf 7969885230639977381902) (lf 1409359877)) (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 95668115193886) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 9298239994716249522262) (lf 827459) (lf 827459))) (node (node (lf 24740957888523) (lf 3391773) (lf 90165322743844) (lf 24740957888523)) (node (lf 8707655931444491223180) (lf 1008900880973979692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 1044920335634071572) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389090457605734408) (lf 3293511) (lf 1098997064119550020) (lf 10035389090457605734408)) (node (lf 12953460881) (lf 1008913531800387648) (lf 12953460881) (lf 12953460881)) (node (lf 12396716465226405969936) (lf 8855301933377975222302) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974511) (lf 10402529348) (lf 1974511) (lf 1974511))) (node (node (lf 1302683) (lf 3416479) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 100065222246416) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 9298167915131978907694) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664461493) (lf 6493893502061884063756) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1105927) (lf 2015422) (lf 9002749779680795328532) (lf 1105927)) (node (lf 12416508041) (lf 783712101566103580) (lf 12416508041) (lf 12416508041)) (node (lf 1564847) (lf 109962706092076) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 828747552714588168) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3326245) (lf 9076590809066900946982) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 918841538044854318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127556839325832) (lf 136353804124246) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175145161) (lf 1071941933532561430) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 3408215) (lf 1108013059601662032) (lf 12013707411)) (node (lf 31339638579221) (lf 1117002666804314179) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 8855220876281263800364) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 129752774836304) (lf 7584194665) (lf 7584194665))) (node (node (lf 8117414155484147122316) (lf 900799095143686160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1405189058732695604) (lf 6420241635954756255760) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1117015867454554312) (lf 8855446060660679245876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130803) (lf 792710505600253964) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 747680006884605974) (lf 11208351879)) (node (lf 1044936279761125512) (lf 1134992876326379548) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 792710508485935116) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226315) (lf 3211569) (lf 9076626843361478115376) (lf 25839664226315)) (node (lf 8781505959783715651726) (lf 954862082686738484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 9297933718055750565916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 828753601303609382) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626117) (lf 3473761) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859493557) (lf 963886874261880899) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 9150548925446248644652) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587504) (lf 1108015261108060268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15101075615) (lf 10469269532) (lf 15101075615) (lf 15101075615)) (node (lf 94905178124558540946620442) (lf 8855247882485865283600) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 9002983962463372509196) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138823) (lf 136905775456473) (lf 8560081961807954444302) (lf 1138823)) (node (lf 10773132750418740527108) (lf 13423108168) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 98966515908636) (lf 4094009373) (lf 4094009373)) (node (lf 9298167940976408625308) (lf 8855401037858544992332) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1138699) (lf 3260687) (lf 1071939182068891670) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 878297596391964716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1044920335231418382) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3506497) (lf 1062950674377605176) (lf 9346855575561)) (node (lf 97318524526737) (lf 1135007172595253302) (lf 97318524526737) (lf 97318524526737)) (node (lf 15973531790) (lf 6641602572536254922782) (lf 15973531790) (lf 15973531790)) (node (lf 9298226494919463764140) (lf 1098975076504469552) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 3162487) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 1117024662070427760) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 972895731106496662) (lf 7822320302841473335342) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641320661) (lf 891787497708224520) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2483134469) (lf 8389566573) (lf 972855590743834638) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 16107724912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 9298276029010826690656) (lf 843811) (lf 843811))) (node (node (lf 42334217707533) (lf 3522845) (lf 972867685371740196) (lf 42334217707533)) (node (lf 1433647) (lf 1080971124496269356) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 117661435084876) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1107970730417373204) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956873) (lf 3440973) (lf 1044943972181082182) (lf 9731956873)) (node (lf 8855301943827497320592) (lf 1116998271643877440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16309199059) (lf 8855401012569777553438) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 130852286480452) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 9663963152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076626847213796245654) (lf 116557896908816) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 7379517383576880857140) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298276040563618513076) (lf 666609715228344332) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4764803079) (lf 8389599329) (lf 891794094777991188) (lf 4764803079)) (node (lf 11879620745) (lf 900827138327379996) (lf 11879620745) (lf 11879620745)) (node (lf 11806208975238779568176) (lf 123156845821996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 972862740790706184) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3260711) (lf 891803991053746214) (lf 112711552868493)) (node (lf 97318524477583) (lf 1008901984982138926) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 138553498501216) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 792723702625468452) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3277145) (lf 9076870070726705397868) (lf 14161436819)) (node (lf 31339638464533) (lf 1008918477656555596) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9297969755648862617644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 1044953871208480856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551816850382935736334) (lf 918841536031588368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526455) (lf 7379472327789397770256) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 9150485880549023481910) (lf 778315) (lf 778315)) (node (lf 16712130775) (lf 8560117989505461846028) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 7969786155846221561878) (lf 13356032135)) (node (lf 3154485291) (lf 810734798842003486) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 105565196386356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 85221547048972) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 3424565) (lf 1062946276330995760) (lf 25840603750407)) (node (lf 26941189365777) (lf 1080971125033140276) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 8264952078723155656732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 972868789379727398) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954848892909928580) (lf 3178857) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702859460757) (lf 1117009263874179139) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 9150666019036560490540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 5239505895649074839560) (lf 1990771) (lf 1990771))) (node (node (lf 15101075601) (lf 10940039198) (lf 15101075601) (lf 15101075601)) (node (lf 1548443) (lf 8855301925681393827856) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 9298122889031309770816) (lf 6241820749) (lf 6241820749)) (node (lf 66528440295513) (lf 8559955861018387841038) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 90119) (lf 8121131065) (lf 7305649321597894688782) (lf 90119)) (node (lf 123158188507280) (lf 13087637548) (lf 123158188507280) (lf 123158188507280)) (node (lf 1466523) (lf 8855337954478412857360) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 9298239982621621616704) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205138888510980100) (lf 3178761) (lf 828744800177422358) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 954849988058832926) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858498) (lf 131953475846196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986815079) (lf 1098963530625744908) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879698046982) (lf 3277113) (lf 972874282441506864) (lf 9961448981879698046982)) (node (lf 35737416605713) (lf 878307492667850806) (lf 35737416605713) (lf 35737416605713)) (node (lf 129756131049612) (lf 9150449837458353291292) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104396091597) (lf 1107976778201088038) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1117010363385823299) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 7527091332868290822190) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 666607516205088776) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335435) (lf 136905641107641) (lf 7969822180245194080270) (lf 1335435)) (node (lf 15369347237) (lf 14228414548) (lf 15369347237) (lf 15369347237)) (node (lf 12953559197) (lf 116558702215196) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 9150666036628746534988) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476770955) (lf 3424531) (lf 7305703376888051138596) (lf 11476770955)) (node (lf 97318390243469) (lf 900814494413422636) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852103) (lf 131954281152576) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 698140415546802196) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 3227973) (lf 972886377069330500) (lf 44533509398543)) (node (lf 132503030849681) (lf 918839888039215168) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750395921) (lf 7527055295275178770462) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 972878684984377400) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851398) (lf 3309943) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669463) (lf 1135043453861691459) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 8855355985369596788782) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028069) (lf 7969885227341442498568) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9463472261) (lf 139104597409980) (lf 8560262105793049591822) (lf 9463472261)) (node (lf 11879637157) (lf 16912449603) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 131951999451166) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 698134917183275016) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 3490079) (lf 1107975676206120996) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 1135014320024813612) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485877828) (lf 117661971955796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 792716006044074006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456909) (lf 3211601) (lf 9076861042636729712710) (lf 11879456909)) (node (lf 12282405043) (lf 1135014321366990912) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 9150666011339979096094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 1044943975603830854) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684861589) (lf 878296495001272336) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 138548129792016) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493385) (lf 9298023803242437673012) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 6493992581253686394892) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 8121098337) (lf 972858889278717972) (lf 4764917767)) (node (lf 12416589961) (lf 1008913529384468508) (lf 12416589961) (lf 12416589961)) (node (lf 12953526449) (lf 100067235512366) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 1107970729612066824) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 3457325) (lf 828759093023277104) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 1116988376039227438) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 7895918118056491204636) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 972867689868099620) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 1080976073842098252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 8855337969871575646252) (lf 134704738771093) (lf 134704738771093)) (node (lf 111225344864161882050265136) (lf 1062977065811017832) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12819095703) (lf 1080971122617221136) (lf 12819095703) (lf 12819095703)) (node (lf 16711622837) (lf 6715398548333900709904) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 891789697402585100) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 286739) (lf 8121032793) (lf 747675608838094862) (lf 286739)) (node (lf 1351843) (lf 12080144436) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 8855401004873196158992) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 8855392028460266979400) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907719) (lf 3293449) (lf 891795194960723990) (lf 9731907719)) (node (lf 59926403964941) (lf 1080950779504255006) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027736550504384708614) (lf 109963377180726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 747682759824424974) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3440955) (lf 9076861030542101807152) (lf 11745239183)) (node (lf 11215908654132681342992) (lf 1008906378532118582) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040681671) (lf 8265096193911231774748) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 96767425675312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256632915856606773254) (lf 3309935) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 31339772796967) (lf 1080987068958376032) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 9150404811357684154414) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 792708306576998408) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 7158066364012550996100) (lf 1121531563521802424) (lf 891790796243107854) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 14362001475) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 136349911810076) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 9150593984532266614870) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3277079) (lf 9002803831672416895012) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 954857684640227372) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964745) (lf 116561655005256) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 85222083821588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 44533509398537) (lf 3211591) (lf 1044953867785797700) (lf 44533509398537)) (node (lf 106114751766673) (lf 963875879145463872) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843385361) (lf 7896017198347805163550) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 1098979474550980664) (lf 16175194347) (lf 16175194347))) (node (node (lf 253979) (lf 3219847) (lf 253979) (lf 253979)) (node (lf 105015642742935) (lf 94567664025616) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 9150548926545760272430) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641205941) (lf 8560262102494514708488) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074117765) (lf 16577847487) (lf 9076861011850404134926) (lf 11074117765)) (node (lf 12416589991) (lf 774704902311346204) (lf 12416589991) (lf 12416589991)) (node (lf 12819292335) (lf 98967589650476) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 738675560167014408) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3227941) (lf 792724799251415078) (lf 112709673787531)) (node (lf 91276186993368266130636814) (lf 900815593925050414) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 138552693194836) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 85222218137622) (lf 15638241481) (lf 15638241481))) (node (node (lf 1543675923) (lf 3473749) (lf 1098997064119550032) (lf 1543675923)) (node (lf 16308953267) (lf 1080973869248479299) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7379481350381815316524) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211025) (lf 1107994370387132486) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832607389) (lf 864770297789153296) (lf 14832607389) (lf 14832607389)) (node (lf 11511308769138242404404) (lf 8855139796094808195088) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1117015867454570708) (lf 8855355988668131672116) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13798705064518622036022) (lf 9002749775282748817420) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 11208302727) (lf 1729450434685173824) (lf 738672807629848598) (lf 11208302727)) (node (lf 828759099600830600) (lf 1116978477548462108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 614467) (lf 116559910174766) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 738675560435449868) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 3457327) (lf 8707691961886615994416) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 819754092724666420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 6641602571436743295004) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1098968479434702884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 3375457) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 1135019267223158860) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 9150503889449974857772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 1071986464089030764) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100797085) (lf 1134996725959720976) (lf 15100797085) (lf 15100797085)) (node (lf 499755) (lf 8855220860888101011472) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 9150503900445091135552) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 1098955282677628940) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 136905775554793) (lf 7305703364793423233038) (lf 1204357)) (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 86871887822876) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 9298239987019668127816) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004101) (lf 3293453) (lf 972859988790345750) (lf 13490004101)) (node (lf 59926403915789) (lf 1134996726899245086) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 131953610063926) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 891797947900542990) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3375425) (lf 891813886658396216) (lf 11745353871)) (node (lf 11216124835161333661712) (lf 1116992774085738550) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15973564614) (lf 9150593952646429409308) (lf 15973564614) (lf 15973564614)) (node (lf 9298240007368016167084) (lf 1044931880975925296) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118208171532435) (lf 3195253) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 1135030259721961539) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 8855301942174068244526) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187077582389332) (lf 828737103596027912) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 2483101701) (lf 1007731) (lf 8560181040999756775438) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 15033983072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9298023808193998979228) (lf 98966650126366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827427) (lf 9298276023513268551766) (lf 827427) (lf 827427))) (node (node (lf 42332338626565) (lf 3440925) (lf 972867685371641892) (lf 42332338626565)) (node (lf 8707709976289488486540) (lf 1008913530458210348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 1062934734143586324) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79724190736521) (lf 3342663) (lf 1108004263508508740) (lf 79724190736521)) (node (lf 16174817457) (lf 1080969474624847936) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078722576) (lf 9150449838557864919070) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 118757658394692) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 105562780467216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498068) (lf 9150666020136072118318) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104664330421) (lf 639588118269378572) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1006706695) (lf 1949886) (lf 6494001592850987663380) (lf 1006706695)) (node (lf 15637880999) (lf 878297595318222876) (lf 15637880999) (lf 15637880999)) (node (lf 1564831) (lf 112161729380396) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 85221278515208) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3162407) (lf 891803990382641190) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 954858789453594670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044953874296258696) (lf 138552827412566) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016073) (lf 747687708499165220) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 3424599) (lf 1108015258624950352) (lf 14161191059)) (node (lf 29140480991253) (lf 1135017070347386952) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 7822230229749414133804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 130852286480464) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 900827137522073616) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 6641602564839673528336) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 9150593965840568942644) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 8707655913298387664908) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 6789194535126662774806) (lf 13355835527)) (node (lf 1044936280432230536) (lf 1135014318951071772) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 828747552983023628) (lf 15906709733) (lf 15906709733))) (node (node (lf 25839664226311) (lf 3244337) (lf 891809487940780080) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 963869282075697204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 7895990175650529263644) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 91269867536422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1008922871206674499) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8855446056262632734764) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990128) (lf 1108015258960576620) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12953297041) (lf 10940022812) (lf 12953297041) (lf 12953297041)) (node (lf 1564861) (lf 9150395787665754980368) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 9298113881832055013440) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393785) (lf 9003056020057410568204) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1204359) (lf 136905775456441) (lf 8707655914397899292686) (lf 1204359)) (node (lf 10773348923200854310916) (lf 13422362691) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107757) (lf 100066027552796) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 9298122895628379537484) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3375377) (lf 9076861016248450646038) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 810742495423397932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1062934733740933134) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3522881) (lf 1098979471933440056) (lf 26939175854093)) (node (lf 132503030849709) (lf 1135007169977540662) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 7895981169550786134046) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 1107982275759226928) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 819742003734659206) (lf 3211639) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855638) (lf 1135039058432458864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 8265042160611307880494) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641320629) (lf 74772159954952) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630618117) (lf 114852565098911132447113276) (lf 1044913185855504398) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 16644333688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 112160789856286) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187))) (node (node (lf 42333143932933) (lf 3359007) (lf 1044925280483409956) (lf 42333143932933)) (node (lf 26941189349415) (lf 1116987276527599660) (lf 26941189349415) (lf 26941189349415)) (node (lf 57730333810761) (lf 123158993305676) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145191) (lf 738675561106538518) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316511015049) (lf 3457357) (lf 1062958370958999622) (lf 97316511015049)) (node (lf 1466419) (lf 1116998268757762112) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9150548917749667250206) (lf 14295916691) (lf 14295916691)) (node (lf 1958119) (lf 134150821412932) (lf 1958119) (lf 1958119))) (node (node (lf 10478164998020038606868) (lf 10939924496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076653869361651826838) (lf 117657408552976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 8855256909476329340980) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618382004) (lf 666609716033650700) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1543626759) (lf 8389599297) (lf 81369229721620) (lf 1543626759)) (node (lf 15637815461) (lf 918823944650850332) (lf 15637815461) (lf 15637815461)) (node (lf 12953575609) (lf 131952938975276) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 1044920334828765192) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3309863) (lf 7969885243834116915238) (lf 95118293049477)) (node (lf 131403519221927) (lf 1008901980485607470) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 136355548954736) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 9076897092324469669996) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1008918473160097859) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 8264961094718503436332) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161873) (lf 1062968269717995608) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399830) (lf 963849490866397200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136902151184567) (lf 7527046280379342618640) (lf 136902151184567) (lf 136902151184567)) (node (lf 680011) (lf 8265105215404137693238) (lf 680011) (lf 680011)) (node (lf 16712130743) (lf 8707691942095406694412) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8707655918795945803798) (lf 1122313)) (node (lf 11745468587) (lf 819744752982736926) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 972862741059141644) (lf 15906676901) (lf 15906676901))) (node (node (lf 81604190059559036492267526) (lf 3359031) (lf 891809488611885104) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 1116991674574110772) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 8855247889082935050268) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 1044926383417786406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248530) (lf 3211625) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702322458773) (lf 1135023665269669972) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 7379508373079091216430) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 6493884492663606050824) (lf 7986913395) (lf 7986913395))) (node (node (lf 105563720745104) (lf 10603749406) (lf 105563720745104) (lf 105563720745104)) (node (lf 1564851) (lf 9150449830861283524624) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 8855446067257749012544) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 6493929531958414721038) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 286727) (lf 66528306077785) (lf 738668409583337486) (lf 286727)) (node (lf 123158188490896) (lf 11678277678) (lf 123158188490896) (lf 123158188490896)) (node (lf 1400987) (lf 9150485859658302554128) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 9298276011418640646208) (lf 15101305045) (lf 15101305045))) (node (node (lf 1188989884648439812) (lf 3211529) (lf 9076626829067826954262) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 963857187447791646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 136351522422836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 1107970729880502284) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3309881) (lf 1062946276331094064) (lf 9731956875)) (node (lf 62126769446957) (lf 918834384642531382) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464460) (lf 7527172387765978988572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 828759092217905179) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327059) (lf 3162479) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 1135024762163740739) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 7896026214343152943150) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 7305577260705321746440) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 136904835801273) (lf 8560117990604973473806) (lf 1597579)) (node (lf 15369412773) (lf 14227767363) (lf 15369412773) (lf 15369412773)) (node (lf 16980123837) (lf 117658213859356) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 9298239989218691383372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3195157) (lf 792723699739787300) (lf 13624254603)) (node (lf 130304007577765) (lf 900827139401121836) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 136352327729216) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 738675560972320788) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3293509) (lf 1044943972181000260) (lf 26939175837705)) (node (lf 12953460909) (lf 918839882200670272) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418129) (lf 7895990176750040891422) (lf 62127843418129) (lf 62127843418129)) (node (lf 1648379043718676526) (lf 1044936279022436408) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 7896026205551422750854) (lf 3342711) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 1135043458626453624) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 8265096203806836424750) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104933028053) (lf 8560181037701221892104) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10000343173) (lf 139104597278908) (lf 9002983963562884136974) (lf 10000343173)) (node (lf 12416508069) (lf 16913031292) (lf 12416508069) (lf 12416508069)) (node (lf 12953575599) (lf 136350046027806) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 698136016694919176) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 9076861023945032040484) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 819750800632234030) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906183) (lf 123159530176596) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 828747553654112278) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456905) (lf 3244369) (lf 1044953867785797712) (lf 11879456905)) (node (lf 12148170899) (lf 918844280247222307) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 9298239963929923944478) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 1062958374113345606) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832345237) (lf 783715955024183312) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 6346382602065745772560) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930389) (lf 7527172400960118521908) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528440148023) (lf 6789140486433576091660) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4765048839) (lf 8121098305) (lf 1062930883168305172) (lf 4765048839)) (node (lf 15637881009) (lf 1080953531236483100) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 105564793733166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 698136016963354636) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 3506477) (lf 7305739412282139934768) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 1116999921649516590) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140421) (lf 8264852999531353325596) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071986469458493610) (lf 1044925283906158628) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 1117004868713644108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 7896125292435443646508) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 132507192107241) (lf 1071984265065775208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 855771350710796430) (lf 1116982327450206224) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711688377) (lf 7084333429808762830864) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 7822338327135587500096) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 7969885229540465754124) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121032761) (lf 8560036925811680657422) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 9150666003643397701648) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 8265105225299742343240) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3326217) (lf 8560181045397803286550) (lf 110510650499207)) (node (lf 26941055082509) (lf 1116982328389730334) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430052551) (lf 112162400469046) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 792718756098211854) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 3473723) (lf 891813885987291192) (lf 10671480971)) (node (lf 11216124835161333678124) (lf 1080963977066709046) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13624729743) (lf 9150539909450900865052) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 891809493645049904) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044238822162438) (lf 3342703) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 1117015863829921888) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 7379562416274619760686) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867061) (lf 9002803816279254106120) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1089541) (lf 1121531562716496056) (lf 78070694838286) (lf 1089541)) (node (lf 8412526040113556504708) (lf 14362894422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 138548935098396) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 9298167937122211463254) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3326231) (lf 828752496758816804) (lf 1155085)) (node (lf 6936768500368374268044) (lf 963864884029186092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 891797948303196180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389090457605750796) (lf 3227975) (lf 1062968266563715140) (lf 10035389090457605750796)) (node (lf 132504104607917) (lf 1008911880586788928) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 8855247890182446678046) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1107986673805738040) (lf 16175194343) (lf 16175194343))) (node (node (lf 221203) (lf 3375485) (lf 221203) (lf 221203)) (node (lf 135802505322663) (lf 95667175669776) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 8855446057362144362542) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641074869) (lf 9002983960264349253640) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074183301) (lf 2015470) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 11879637129) (lf 878296495806578716) (lf 11879637129) (lf 11879637129)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 747682759421771784) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3260709) (lf 7969786164642314584102) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 900827139535339566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127557845983430) (lf 123159664394326) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803273) (lf 1044920335768289302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 1108004263508508752) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 1080973874818842696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 7895990184446622285868) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210993) (lf 118757658394704) (lf 7584210993) (lf 7584210993))) (node (node (lf 103914386137229) (lf 878307490117713936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1405189058262908980) (lf 9150287701274697891856) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1117012018962530504) (lf 8265096207105371308084) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 113038991888536552793096246) (lf 6789194529629104635916) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 6494001593950499291158) (lf 13355786375)) (node (lf 1044936280432230564) (lf 1116999920441557020) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 747682759690207244) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 3506479) (lf 8781478938181588418608) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 918833285130903604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 7895981168451274506268) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1107975678689460260) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 1135019264605519939) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716052) (lf 9298077842039919706156) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507124990184) (lf 1099008061853302892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12953313425) (lf 1134986279256612880) (lf 12953313425) (lf 12953313425)) (node (lf 516139) (lf 7084360451406527102992) (lf 516139) (lf 516139)) (node (lf 120960373571738) (lf 8265096213702441074752) (lf 120960373571738) (lf 120960373571738)) (node (lf 16577650871) (lf 8560262104693537964044) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 136905775554777) (lf 792711605111881742) (lf 1335429)) (node (lf 29140078338053) (lf 12885450816) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074909) (lf 94568469331996) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 9298276015816687157320) (lf 14832738461) (lf 14832738461))) (node (node (lf 13490069641) (lf 3162383) (lf 1044917583902015510) (lf 13490069641)) (node (lf 90671650296583557193433100) (lf 1134993975838007326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036103) (lf 136351656640566) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 85221681266702) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 3408193) (lf 972878680488017976) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 1116992771199623222) (lf 11879702701) (lf 11879702701)) (node (lf 13557612686) (lf 9298167905236374257692) (lf 13557612686) (lf 13557612686)) (node (lf 8855504637150434525356) (lf 1062946279485440048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 3277173) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633258023) (lf 1117024659922944112) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 9150449847353957941294) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 8560117987306438590472) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630585349) (lf 1007723) (lf 8781541969884674048014) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 16107462768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 9150666047623862812768) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3473693) (lf 891802891542118436) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1080958479508570156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 138551887888456) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 1071941933398343700) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9731956877) (lf 3457353) (lf 1108015258624950340) (lf 9731956877)) (node (lf 16174686353) (lf 1080969471201927232) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 8265042151815214858270) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 127553751547972) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 109960827043856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457864) (lf 9298239972726016966702) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 134705544077493) (lf 6124985642184786214924) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1543577607) (lf 16510730430) (lf 8707655917696434176020) (lf 1543577607)) (node (lf 15637733513) (lf 819740898585133084) (lf 15637733513) (lf 15637733513)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 891797947497889800) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 3211559) (lf 91264834371622) (lf 95118293082253)) (node (lf 91277957943849737030778894) (lf 963865983540813870) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 127557845983368) (lf 131956428636256) (lf 127557845983368) (lf 127557845983368)) (node (lf 9150666052579048063176) (lf 792723697592205339) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3539287) (lf 9076861052532334362712) (lf 12013723795)) (node (lf 64324987412517) (lf 954875276826345539) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 7896017206044386557996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 134150821412944) (lf 7584194641) (lf 7584194641))) (node (node (lf 34636696838159) (lf 918813493921341456) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639157) (lf 6715389541134645952528) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 9298167918430513791028) (lf 761931) (lf 761931)) (node (lf 136905775538359) (lf 9002803818478277361676) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 7305703369191469744150) (lf 11208417415)) (node (lf 1044936280432214152) (lf 774708756708950046) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 138550143057966) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 85221546950668) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 3309873) (lf 96762392510512) (lf 25840603766799)) (node (lf 1450033) (lf 1080962877555081268) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 7527082315773431414812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 891803996086911014) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136283269) (lf 3195235) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 1080980466318344259) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 9150593961442522431532) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124957360) (lf 1099009161364930670) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 15100780689) (lf 10469531676) (lf 15100780689) (lf 15100780689)) (node (lf 1548467) (lf 7379517363785671557136) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 8855401031261475225664) (lf 8389402717) (lf 8389402717)) (node (lf 8121147497) (lf 9003074034455920082956) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1335431) (lf 136905775325369) (lf 9002803819577788989454) (lf 1335431)) (node (lf 10773348927598900822020) (lf 13423370312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107741) (lf 105563585773596) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 8855446073854818779212) (lf 6510338079) (lf 6510338079))) (node (node (lf 2885804043) (lf 3408145) (lf 6494001601647080685604) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 864785697394393132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 116561118134336) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1071941932995690510) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3547567) (lf 1107986671322398776) (lf 44531361898509)) (node (lf 12953460911) (lf 900825489529700416) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 8264916051025648255006) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 101165472186424) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 3228023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1135039055815114819) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270018969750) (lf 8855337970971087274030) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664576213) (lf 972852292208853000) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483200005) (lf 139104664527069) (lf 1071934784022380558) (lf 2483200005)) (node (lf 12282355879) (lf 16643981379) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 116558836432926) (lf 4228309039) (lf 4228309039)) (node (lf 942115) (lf 85221547401228) (lf 942115) (lf 942115))) (node (node (lf 42334217674757) (lf 3408159) (lf 1062939679261327396) (lf 42334217674757)) (node (lf 26941189316623) (lf 1116987273641484332) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852041) (lf 131955086458956) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 747682760361295894) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 3490125) (lf 1071965570347958342) (lf 11879456911)) (node (lf 3691421747) (lf 1116999922857476160) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8855446048566051340318) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 135250333057092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038606860) (lf 9664225296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653868811560468630) (lf 123154966773776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 7822284277342989189172) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150688575524852891828) (lf 8559955859918876213260) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2617368583) (lf 8389533793) (lf 972858889278619668) (lf 2617368583)) (node (lf 12416491657) (lf 918820090991370268) (lf 12416491657) (lf 12416491657)) (node (lf 12953575601) (lf 136350985551916) (lf 12953575601) (lf 12953575601)) (node (lf 8929278100447367282850) (lf 1062934733338279944) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3326247) (lf 972868784883367974) (lf 112710479093893)) (node (lf 131403519221903) (lf 1080959579020197934) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925323) (lf 138554572243056) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 90170355908644) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3342681) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 1008918479804039244) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 7896071249239915102252) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161841) (lf 1071975468972752984) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399822) (lf 1008895936393117712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711622839) (lf 7822194185559232315408) (lf 16711622839) (lf 16711622839)) (node (lf 1007699) (lf 8855401025763917086774) (lf 1007699) (lf 1007699)) (node (lf 136905775440087) (lf 891789696731480076) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 9002803823975835500566) (lf 40133315338247)) (node (lf 11611234443) (lf 864780749256523806) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1044920335097200652) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 7969885249331675054128) (lf 9961376916589078724614)) (node (lf 35737416622097) (lf 1116991671687995444) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629901) (lf 7896026204447548293148) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 1062940781927301158) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3228009) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 1135023662652096579) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 7896017207143898185774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 630578719991365640) (lf 16577896691) (lf 16577896691))) (node (node (lf 123155906789520) (lf 13087522846) (lf 123155906789520) (lf 123155906789520)) (node (lf 1564843) (lf 9298023783451228373008) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 9150593972437638709312) (lf 6241820701) (lf 6241820701)) (node (lf 66528440164409) (lf 675618014800035854) (lf 66528440164409) (lf 66528440164409)))))))
set_option maxRecDepth 524288 in
private def p39582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15402980070002073481890fd1e82436c0f182db041e0b8408b82510026008c270913b10ee44fc351824307420ecc1d683a7048a44548a08409216e1a143fe86690d6a25f443a88cb043e0d441ad9063038a05e243bc71f0a290b8605482e1022d21c6481890510e221dc4cd898105b31f3c31886b4839b21f4093812900fe046402c805500a607348668ef9201a40fc0f1906b034a067c22682d902ae0564204850f08c640f42f7503f83c63be42cb8593091e143c2898c8d0bde40f42228856a07b081430681fc8013002400091b091a70d3420441cd825201fc08c805500a6001c00081cd207e0e841d9908304a2091483b858d20d6408c821903d200e40bc3fe88d2a0d7078c8358116a0ef07340299083048a094481f83b3074204a403f811900aa001c0009077211e410c81e90070d0a19a435a897d10ea232c10e80bb232240ba847c1e3022e008c0cf848f105e32d2841c23f207d41de83b911722321fec88f5077a0ee451c3ff9152a0ef204c3fe914ea07f0734094805500a646a416d902f039a014c8d4831f207d41ae011819e839b04a402a8127202e014c0e691a907660eb42898856839b08fc093812900fe015402981cc91a7199c34288d3232140e60a881a2a06f262c482487d824e04a402b805b10fa42341c5805700b20154029907920e646bc8d4487d8716049c094811900b2016c02a805310fa40c487e90db05b641c2810c5390bdd21f61c581290232016402a805310fa46a4838900c90fb0e2c093812900fe046402c805500a621f4866900d03c6069428791cd0632408281ac60f0bdd21f643e838b024e04a403f805500a6073416d902e839b046480b8f1103c60b8417381a5237a143c2c98409204217bc0e6842303f940862c9848f18a602dc05d8c21195606c430b85ee930f26ac4c34e9f9d3e17ba802d1d112f921f61c5812700fe015c02c805b00a621f4802906b0252015c02c8053235241ca805c96b124d401643e838b024e01fc08c805900b60154029907120ee4054805820f04861a9c351869d048a093481c9037206a40148dc9020a0ef014c08c838b10fa41c4094805900aa46a4806507183c606740118116a0d741dc838820f04861a9c351869d048a09348499091211e41ac8dc9082a3a71ff48c851d1935a232a8dcc7fd234541062b885b690fb0e2c094805700b2015443e91d1235e0e2c43e91d10252016402d8055237240fe8e8812900fe046402c805500a6473416e82db0d52474c81f858d04a20914126903d200e408c8d187f30ffa202482190410efe1fc28e6cef9239a40328e9c12900fe015416e82db207e40ec1288245049a40f480391d3204547561a883e8a3a7204c8d151d1824e04a408c805700b601540299079202e43f478891cd83c6143c10281fd034a18342c985eea393054c20451c1809e0df40bf51a38d06199c00380012346234e35a80bb130a087443dc87b11a546fe0db80aca37340c416d90daa363199c35a918f08fd37461af8dd0a35f46fc7ff487d8716049c0948119015e015c0298447235e46c443e81b901720c7c0ff91a718aa108c13e8f11239946b601181a6917b470445e487da36246bc22391ad0716049c09480af00ae016402a8053063e21f40d88425202e41e486691bd05c2102243ec31f088e305460b81ad03b6108c13e88c122fe21f460d833f11fe46e41cd51b1a35e0e2c093812900fe02bc02b8053016e02ec18f91c9184232ac0d8842523614726029805b00ae0e2c18f90fd20f2123c0d251b18c2e074c8e59078a35b049c094805700b2015402991ad088210fc21c8437187246c48e451cf84861a8c3538856a36346c463380bb193a473c0f187412385473e0d981e7237f0b6c83951b3841e090a8d6d1ad088210fc8d98c33235a46cc220843f086e04648e781b9237e07fa8e7c31f071646d461881ff084609f40d891cd881241e48dec157033946ce21f91b3063e46c28d6c0b70176110421f8437235a46f28e5c151033946b621f91aca34f136c8d351c998ce314418b91b0a38f30e40f68c1ea38b09f418b82f2a387136c28c51c1936e25b28dfc1f3237b46ac61951bb8caa1eea8d7c0550252049c8d751b98782119a8dbc4db0a0546b60f58c231832136c8d651b583e607e460a51b398960c9c8d8d01703c641e28d7c115063e405a8d6c741022a14628d5c74110a946a610786a90485469e3048502a34b2494449c9a11125468e3419190a343182c2168848a33f26b4491519d92da25464db8950a33722cc4b748e39366238a8ccc87d12a9465e493896b11a146162119184a32b23ec4d488b4a3270f9c36a882ea3230024000866708fa1ad48c7c923135a25f28c6c30b06022fa28c5c6dd0e29462613e82ee932319dc3dd864f0dad21fe43f8990a30f08441098408a30b09f415a518390fe22840975181922e22ce4d988b2a2ff088421482aea2fb245c47cc9b311f145ee23984750bdd27464ea89d1005945e629b857ea2ef1bb414e5175835618140de51738852088415b4d83887610e46c15171867e0e728b7c8c9123b26ac46a488391062472476c99311d923a64db88e8a2db054401649b1936626c28b5c91522d326dc45e48c592ea23128b3c4290561220644088b8a2cb06ac05b81bf22c704bc45989b3113d45860d585f9082206f28afc4df0a29) (ReplayFast.packedGroup 6 0x11f497885470a9e13bc86290511f9215dc025818f0296070c0c052f1806e11fc9488547218619dc90f52efa5da204485d52ed8d3611c426384990b1a162c83690c500ae0224446896b11ba241c96a90a104161a4c1cc823aa5ab1a6c23884c70932162c862858d20da4b541c992d2a5ab1a6c23884c70932162c86292d525ba4b4a96ac7f925a7095485752bda17e42f485b846b00b64a64042888f111a244c4b5893511ba4b541c592e921424af485783a307424314933906ca57b42f402d9299010a22344b588dd25aa0e2c97490a1257a241c4478913126a221c4d6892308d64b4c8369267218a094485392eb8fe6201422c90c3079619dc3bf835125be1efa969c05b25320214446896b11ba4b541c592e9214223dc96992e2a5d3082c34a823aa5ab016c94c8085111a25ac47b888f122624d496a92e7a40e4282972c7f921894af694c92bd25c74314970c69124194b7e2a3847f21654af695e90a100b64a64042888d12d623dc48392d507160e8c85792dd87a2094496dc459214d4b6694c920ca5af32d463a86d30602337296ac69d041e090c12882550576429c96890aea5a71a741078255076642bc12182510576429c968c759259f116418952bd80b64a6495e8084a59b082c1c791ffa3fe0222965c1e3200d4b2612a90a0a58f4afc85b52c5857e08e2243c3b3090e41b2961c46b04161a5411d848b071615c43f852c1a1424afe02d8089257b223c95dc913126a481a95cc2eb21814ade0e1804b228115ce23586910ae6122a243c575090d4ad60a6818ca567203435a5275a4ea237a958d28b010d0aa649589ab110a021a151c2a905461022957c3a50b1e06840f28855255b1a7c40092aba486430a954d19f12594a9e2b2837902fd4a964b588dca5471fdc86245898b1217ba950d29b0d694a7e35a929d932e4a6e8ed897aa53300dc8595297858208e294ac20b0d121902949c74f06254a46234866f251f153423f528d88d21c5438c865509c61eec23d854d21854a2e4478913126a265a944c35f02d54a1e2358486a50b14e42ce52838a264302940c54f08fd49fe2e9848f0b9949f60a5814d20a2071c0bd527b80ae063c0018086a4f31a143be86650f9e15c42bc8577216e42ec238807b0d52126424d9273099242cc4be89831f1611a44d6896b00ae00dc491888d08fa11fc04284e30aa60464090812720a2401c7e4804b242f070c90b52778732496293ac913130a1ac2939c49b24e31ad4937c667216549b623281fca4d700d40188fc8a4d315d465752678d2215e42455265a46e016c931c98324c3021c92fc96b11190ef6352806f09310eee1dd83fd0779497602281352449496e02e809d001d00fe104803ea4b3082c92252578346068400a810b0131495610582bf047203f4929c8d924a3268444c524f8b1a1262926c01500220672925c20b249308e4923d1fd010d491634480630475490e3bf88190fe14906105814d071e08ec0c788db131622b21c4c7db0fba06821c2c38907ee0e1291fc48f0b3148f6399884ea357114c8d54d5b882610342078d5a834b114442941a1834a00740d0523b8fba40323e1c4db0a2d1ef60a881788e3b1f0c32387bc8e331c743228718a4730fd442a48e5932623926fac78f0f2237d2055c51b0a2a02ac08b52378d0e1ad291ac27b05a548ce05180e4a4631dfc3dd522b889a0ed28a8c65d00594466915911922a2451a917c151033d44669159118a2a3202c8a85045901e41127fac0bb1a153fce48989849fdf3fd47f988091fdd3fd6409880b1fe948b64d5892b132d0876104803b052a0872915d22b229a202488b522b9026201c88e52298dba1c6a913c0a3022d489605180e8a4470544051802ca443461c2048787069d487e3bf87bea43b083c90dc6a7048523fe4d488fea4330ac415c827f01cd485e05180e6a42b06dc0d880e6a42714ec3c4436b86d605e2908c21104fe00b2907c99723ce0222906c05b23d1482e1c8823aa413007c32f52078d2a265e2358488919f233c4c58996a40b0d14204520387f6101c1575201841e1a8c32f51ff847647f648e8884a3f705642c48544a3f301a48c851f7810a232e46591f5935a221a8f9c9a111e947c6359823923df24744bd51ed935623c28f5d1db128547a62358489010a479e49591e5935622124a5c9a91295478e08b8516a3c3197c3c285eea3bf0fcc48a89b712114776234847ca3b726ac49551d98bce17b428151d7841208728e6c06b013146e62348667096611f28d8c7810bdd00fe1ad8669007e087a8d7c667096e1ad28d1c8d51356240a8c8c27d0152045a8a9c7b5108d45060a8817a81df115442a40eb81d6004c077513f8a4a04ba88fc7ef10a5424e22590428baf1ec43cf865e89f7112c429869f084e182c42486dd030513d627a85d709f5424622588548aff15fc847d1991181423642c8cd89a2b216468a508999ae336c4308ca2a10b1854424508389be1ce442a83ff0dcd060e42388490efe19ec32f417d82fa00540c15077801e21d643a8872a0871f4c429503f88a6215a43bc6690439001e094805700b6001c43b908ca01b11444284877800e049c094807f00ae016402a90791ffe41cc1289097048a09348369085101e21dc289909a90fb15942e64877a12e468c84441cd8b161262003c127025201fc08c805900b6)) (q (ReplayFast.packedGroup 6 0xb8c96c90b70116223c48989a7241e4312946c251214d483e238869d0fe618c431691e78daa1f2624c85710f9126368f3808a91ef0b8c3c1c815075b430c33790b285d31f4c32f42e38c6a18b490783ad218a0b8c8508059011222344b588dd26090b8e1d690c50c5e18b43309307241e263485d869b041e095412890af214e1ffc045888d12d6241c47b82e325824b6c1e882bb0716090a171c62f0c5a1984983920f131a42ec34d83ad04aa42bc045888d12d623dc4838887135a248c86287ff04a2429c10784711dc642cc01b866f21861b841c591a905761164186929307a60a2486083510dba0ba4171928d0cbe21043c184088dc311641e843ad8c5e18b43309307241e263485d86350dc2428402c8089110e22344d6896b1246237411d823907164c041d690af0b2e4b3483646e184a2429c969862f0c5a1984983920f131a42ec045888d12d623dc483820f0d361b8496092db05762044121838b07a11b8644389ad1246083c3309307241e1a6c2388ee3216600dc33790c30efe197c36e86e126160ea496b91a887530ea41d78408a617198431988410f761ee421485470e32138c23d498d8d3611c426384990dae16343a1876720da430402b8089111a263439153098c5a4832907d0b700b618b490752d98c5a4b62983d0bf0cd642ca982c23b04720e4498090aea607244c4d352f592d62692975c88701054b9e8fa8082a5a320445e1498d92d62632243c92d240d0e9e85e83a7090e4b9c85d92eb25a242bc41190c304aa428402c808925bb221c4d68923251d4b4697592e72176022c443888d135a25ac49188dd25ba42841058059251e430c40a920b21894a3e8598469006e4a3a820c47109324b4482052dda5ba46ac8d452dda5d6022c446896b120e1fcc1c592dca5d74bac86292f5215e0954850820b00b21a4c04492ff911a25ac46e9302a5f30afc97bd0c10a26401a97ad2eb218a022c446896b11ba4bd4850820b00b2482e349920aa5eb4b9c85d808b111a25ac47b8887135a248c97590c50ffe19d497a838b23520aec12890a725b642cc234803708fa138c22c830d25260a2486086dd0e2d022e044800101154bd6446896b120e4b72975d2e721764bac85080590112221c44689ad12d6248c46e890725e24bf485752f1a5ea4bb6408805904160f3c11d83510c724be2975d2d325ce42ec975800100ae022c83688870b2e0ecc4d6892307594bae97390bb0112221c44689ad12d6248c483881104a2429c859846925e20d4422c83d2a5cf1a6c23884c7093216342c5906d218a015c044888d12d6241c96387f3104e42bc1c992dd25c70eec64652c78cea48f436b4487890e4b1c85047958ae20e2c0d14487874e42f43ca92d30d3a083c85b805b0cea4b8c85d8089111e2234489896b126a23dc2b990c5102a121c12182510da21b5415d90a708b20c3418982890e9e430436e87170e2a1854423842719354b8e85b929910364b8a3cad0bd0f2a4b4a243c573218a11ac2434795a17a1a7410783a7216e016c235867525320214443888d135a25ac49188f70f2a0e2c12182510576429c96d90b308fa138c15d845310aa116436e830d25cb0a2438b52db8e864b3a3cad0b700b64a64042888d12d6241c3ca92bd192d4b5e2298854a57b4af41e852c18eda4b6a95ec251047e4b5c8534795a16e1e5485782552581265634a920c8f2b016c94c8085111e244c49a92e700b64a64042888d12d623dc4838887135a248c2358675041e1a7431b838b078e090c12882bb214e0c3418982890e8642cc23e84e30e2e1b743a790c08c6f4b9412890a7253211ac97543a7a17a42fc95e92ed21760e9c85080590c6e42bc0448887135a265497f92f7103a208c86290c30efa1e5297bc88d12d6237444389ad124601641058267214e4bf4862869304724bdc16090c0a5ff22344b588dd110e26b4491805904164bfc8628693260708e4980d2f72182099c16090a6a5ff1fcc97ed0b325f711a401b847f2522153c97890c306f2414297bc513200e0afc979c267214d18de02c92ed21760224443888d135a25ac491899511ba2044979863707224bdc8624637841608ec31b8693218a2054861879590764b443ca52f3a5f64bb485d80590112221c4d68923111a25ac46e8811120e4bcc83692fd072243142cb83aca5fb0164105823b162e0f3c349835125f24312979d2ed217601640448887135a248c446896b102222144d588a9120e0e3c1e7835125e54bee97690bb00b2022444389ad124622344b588dd1022241c105838b04760f3c31c869306a2431497b92f9a5e242ca97ac38b071e0eb4977c59720d90e9e96983a7217d4b462a690b2874f0e9c83692ed217642cc01b808b110e26b4491846908fe11f42a3854f09de414495b8fc88fa322cc45f43a7874e094485391a90576015c044888d12d623dc96843ad8d361fc43bf92f4874f4bb485d820f08e20e2c97787d120da0e9c1d690b3006e4be404591f5a3ea248a97ccee308d200dc23f847d0a9e022c2a384ef20a222347e4815112d6012c483802d079e02941a88409039f073c0c047d187164bb485d80570112221c447888d110a26b4489896b1356248c4d3890711520f3c1a892f325ee43142bb87cd8fa218dc3e652f7902a4bd686190b3006e4a42979c057217642cc234803708fe) (q (ReplayFast.packedGroup 6 0x429c8578459176e287c50d8cb323ce1d3c3ac8c9b218242fc0f786dd23961f5c32f457380ce15ca952c81b218a095c85080672576482a8f6c6d523d9495621182aea3db41b485790b704ae42841c78c8d0776206c3f192692175479e82890af21860e141af8c7c807342f41718f8b04d600e24cfd2fb091524be974920b07164c3c8624783820249444974039a16e1e0c4cf803920d946b6952823c915317a42cc4039a15e095c13490a111523f245db90a7007204ec80340398d2a019c105846b057e027411c925511ae237c0ea89ad122621cc49a848b0ae248bc0cf9051029600e4007499f933e42da820d22b089a100c176499f80ca42bc235825704d242841058695071e08ec46f8913126a122c2b88575217613345db90a7215e17440fd84591935121e49189ad00ce121a4c4c2390626249e8f688d48f0742bc3c188a9899a025c96890ba8f0705045db4729808a18d60a080988c6701042a7814d08fe063c4908489935622a2171d0bd05c618cc4938489253218d431682552142016497f80868c67249c94c84890c6a18b408c90af0c663f24003811b262e401c850924b010e0aec446896b11ba4b1c11d906d071637240f191ad022d18ce85786332532122439490a100b2021c446896b11ba482c3c190c48e5318cc3f9892725321a6c23884890c6218b408c904120da4ae486292d5010e01548038729131226844cf91e6a5ab04644478913131e4c54394c62d0c5e078c913851305761ca486052b98d3611c42cb86d5093141063f992990d3611c402b8087111e244c4d39041218a0e4c3e785710aee126426390baa083223c489895f0fe61a6c40d88152176430c36a90408c67249c94c84890c663f240039317010e4284446896b11ba4b1c905906d25724312319c489124e0464319906d25724b5402a900703c6489c289903ea5ab1224493863320da4ae486292990c5a18bc08c8087111e2234489896b131e237490590a104a2429c090900703c6489c28982bb21821d3c39252b9a5321a6c31a862d0b2e42cc33790c30efe1fc41c583b32142016496a46338912249c95c90bb253218c43168057010e221c447888d135a244c4b58923114e269c46e92c7214209448538633218a1ffc2bb83930f9d4b1e31a862d257b0e3c11d4633924e4a6434d8471091219843198119041e42cc335866f217e430c3bf865f257a41442a7814d08f605a40b584e303720d4407586fb0f754af609090070232012c0e191ff0dfa48ca95cc69b098e07349639306a56324cc97a87ce875b15941d6528f8b1e0e940d0524786f215943df45738ae64bec9054927891242dc02d862d0f974a649584637a1861df43e544898912249c9238637215e209c41190bb251e430a949c6070c554a3e94c92dd010d491e02c82512141482e105920a8c6f249c24486d50d820944850820b00b218dc85b84710932372494c8087110e22344d6896b1246237411d8693218a206c40a90bb251e430a6e4c391071e4bbc86246378c6e249a6c7d299248d249e8538121200e122408c8d8f103a095486290a100b2249c9494d8f89121b5436890a7024e3f240909007023201f4857826d1b1e372486292bd252742dc289884e9b9301f4136820f0d821b54368881b102a42ec8618dc904864ae43f190b7143e12626e4d0af0146429c17382eb08ce43040e4842108461d3c6e480e506be4a4a95cc20f04861f8c1d9926920d9363e22c8de506061d3c95c8d8ea42f05340c744898232122490b805900ae015400390a120da401c7e481e3244e4c1617382eb10ad4926025916ca42f12248628119242e42849248fc924d6046c803931920da491c349820b04724c1411d5249a42e428424490c5253249248038121214e491c349820b04760e4413390aea4934a6424490c5242e4284349820b02324c6c83681e3244e0aec924524f8d3611c4927531ba5324c66349820b07324b56923823aa5a718a42b185d2a42f4a6490b524f898e493a90bc251214e42cc04392d3216e221c96a89ad2176248c90b5317824e4a3298ad00702424a3296ac88d12d6241c96a53138ca2194c016530587160aec838530188d60e6493392e925f74a9449952f187164aec974492784161a44493893312d62374974823907160e6415d907120d94b4e24490c5257b016c493892b1356221494c805b010d249e34889968913122412890a104ce42bc49390b725324bc2493c4890c6f09449824489a14e04848038489216e073485d863721424c441058059260242cc97d892712d6237411c868f250518de24490b7039a42ec94c86992166485c49189ad110e18dc8368057010d18de10783b32356090a244d299260a4b4c090900700b6021c107805b08d61a644478913126a18dc12182eb21821a342444637911a25ac4838887135a248c1c5863725794bc60e690bb00b2021c443888d135a25ac49188dd120e4bc2988c07d04d94c3e2c781a2a61b078c913530ba532021a982d30521414aee95d88dea60b016496cd29905530aa490352c18aa6430a949c04b20a1485e01b8469024e3f2423e847f09c6153c8ff9050839b11c434c84c70399483e3468996a3ff012c08c8121242e401a47bc1c30096039a1d3c42710890b8e85e83a70c6a18b417188f7218a483c85091ff215e208c1d651ff80b20e448ff520f91ee) (ReplayFast.packedGroup 6 0x235c4d688a7016200e482882850232368201cc677218642cc3198041007102c611e90a100ce42bc836828311be244c49a869508d602c40c6d0c50af21232058c23d2142019c85790a720da0a0c46a89ab11e24c447c58003093642f434c86d70162401c15f92db02d704740b4c7291f9102c6859906d215e08f49888f8b0006126c85e90a1214e019c14188d5135623c434c86d702760a1482888db131622b41c7814d031a075434a92410ae21d0c46b89ad114e21cc105846b02d601040098045001e3f242e78547022e05a415d80b301620c420b5d0bd0d3208f48508067215e41b414188d7135a229c4398695041611ac8289241008205342b8800f013605ac3618dda82d741b40a690af1dc6151c0b5835f21861dfc2b087f108a20ed4109834b22f600b2484c9b712120fca483c9071209267612b8f8a801b1b6c3e7899d134e26b44898977115e1904006818e811302240014e17915a241e4c5888a847b42f412b80c380063e2c044c4a3216500e60a69288800742f401c8053018601ec03c806f00ea42848368f8b200e082c48380890fe6209c40e88232176431486183990d2615dc3be87cf1346269c4c5891311b6222c457823d031e064400180f7010502264838075200e01bc7c5807920da01ec850805325e6022485d812105c6022c1cc8887111a43144d6896b124623744ac862d25f9022697984c704161a6c09082bf011222344b588dd12b208d4349868f07164314860858b0fe21ccc6c7c6470dad241e03c806f00f642847c590af00a601d4803890720da00846c78693218a1a3c860801f0fa61a6c39c86cb0cbd241e85090af20da0e3c17190a71b1e18b4349868f218a43043b58e17217642cc01b8087110e22344d6896b1246237448392ec9c2f42bc34d84c70b161b5c32386770cea1fc486190bf08a20ed41fb88051076211470b4d8f871e082c6c7823a933f26ac442930a85c7082c09082bf011647f411a40c3807242f4061826b217a0b8c01c495984164b12318c0e302f50b8e85b863105c518ce33b92c1216518c612a80c3a16e11ac02990af018601ac036906d21421a543198959217615d43184959a14241b440d9301218918ce03690a10d2a082c857806b20da0e3c034900708d6014c4ac90bb0aea18cc245808f126624c44b5898b11ba22b411e819101ee4b424acc06d00d201ac2668633a14242bc836838f200e323413490a7057e410463440c3a16e030c171c0530c663e2a061cf8b05c63e2c94c90b71f16030c85d807720da15d4029899f0105030e02980c300ee18ce96c90a081874a64857846b00a641b431990a101861fcc40d8821218a430c34885790726499c3be92b0818701cc803906d00a6004400e895905c64a642358083110e223c4d689131246224449a920f218246b40bd81b903863f2404e80c3018a0a2427190b309de42fc8f3c6750dba1d9c38b51ad875a4b7a4acd29900a6256417180829bb7430c1af855302d5256634e846b00a6221c44789ad1226248c49a9267218a42cc4cf857112b2151c23f8dd18c5a265a4cfc88f122624d49434959a0a21b0c861866f0aa611fa361c6770efe1efc3dc87f1068a10b41bf4633810e47f41414631933e0a0a171c07326290a0e1c792e8807342f41718f8b00720a0c135869b08e2132c24c8571023242bc319924f0b2e42ec86287ff0132095c02390a1216641446e4869308d218c2319d0af0d3611c426584990ae2046483686c32176095c8508099143a3724031804721664144319862d24811b0e857869b08e2132c24c8571039a431414290510ae7095c85080630d264902142c04701310a0e01c82e31f1642f413590b7215e0a0c836846b0232095c13490a1214e082c033869512b2026426686cd0daa1b0c36982850ae6122c499896b11ba4ba411c838b057e4b2c8e545738ae24284033815125e2068a142d0a10d2a019c10590a708d60464142848b126625ac46e92e904720e2c15d82bf20e2401a142d0bb215e42842b990c50ae2374485380ad1482337451e877f0cbe0c0c3f88c7507620a1439d82ee9ba315cc86280671016430c3bf92f10fe1256634a8067041604640098015008a3f2408e900703c6045c0ce920705760e2c8d6893285070194235811904ae428434a838f26024ba486288d711be26b44898923114e24d424585710aea42ec266881b0b9e02642a3802f008e011485990511f9211ec0a680b902d102b685d90b320a2153c85790c3070a15ac6e8403985c63e2c85e803904d642bc05687f30d3611c4265849904ae09a485090a71b920a0c9278597217643143498959008e02646d0c20b028204ec7e49007013a0afc02f823d16a3494c08049598b2e43142b89051143a18c4859428384ae0a0c646456fa4161df43e7930311bd0a0e3f183ba815b02b413590ae815b1a6c23884cb093215bc2cb90c5249e42ec3ff8c0709961a6c23884990b2e431492790bb0ffe2d44771825704d2024c85090a70722376c0cb8141027600b480384e1057e02b41418da08adf09ac26590af0ade42ec4088cb48adf132c0e6906d215e43141c9825725c500e61718f8b217a00e413586d523cd15ae2b585e30add18c62a780410b6e25644ae89ad12d6248c4d2847f0c621f3a8f3d0b723da095c85090af254a42ec36886cb0d8209a42b990c5102a)))) (q (q (ReplayFast.packedGroup 6 0x30e04490bd0006126c01c869b04d2429c85783b1217611c403784990b2e41b400690a100c618dc861880b1b92082c061823a8c6f0ec485d90af001a428401c90bd0d36000c24d8471011201bc24c8dc90ae2082c33b86d704d21d0c853856f218a1a4c3ff863700be401c28990c1058208dc46f8913131e269c392863d0f9d18de01c90bd0d36000c24d8471011201bc24c90af001a42846e483b10ade431490588d51356240c85d87ff0ae709a437090a68adf022485e8003093600e434d8269214e0ec485d90af001a4284238806f09323724105859720da018c408845907a224144c588db047608d434792f8876342bc00690a1007242f434d8003093611c4044806f093237242b881cd249e4314836869300c60ec43f988210ade430a1d8c00d214242f401c808900de493c8368063039a431434990af0d36000c24d8471093237242b885730762430a2b9c00d214242f401c808900de493c8368063039a431434d8003093611c424c8571215e19dc36b82690ae6482c853905111aa0a144d5811911e24b6c09d8633857e401a044c00d214242bc01c8003217a3e2c044863300f241b41c7868b218a06343f980592416237c48989a70d26208431b468b81123e2c85e800310360632319cf8b001a428485790bd00721a6c2388003093612642b88dc90c6642bc00690a1007242f434d8003093611c424c8dc90ae23e2c04487f300b22054862920b11be02c648989a70f99022600690a1215e3e2c01c90bd011201e4836838f016219dc861868b218a0eec3fa8c968d17000c85e90b3097242ec33a90bf0cee430c32390af001a00e434d858b0fe211441da83f7108a201441d8ce0816342bc7c58039011201e4836800d21420e3c03a900700b2082c85e869b0006126c36b826d0e861dac3b690c1217e1a3c16586db016208ea044c00d214242bc7c590bd00721a6c2388003093612642b88dc9011218ce8618633218a07340c6463380b21a4c1d8c7f50add022601c8003093642f434d8471093242bc00690a11b923e2c02c820b0cee1b5c13687430ed61db486090bf0d1e1b6c11d88df1226263c391400da17a095c00690bb000602247c54169a1760224001400d801a1fcc85e90af133a42f401c807b039a4314927906d0726015c42790bd00724a64128851302d2429a006d0bd04ae000c7c5800d031b42ec044c4b92165003685e928d217a00e403d924f20da015c85781cd218a0e4c34d8003093611c424c92990ae2022433086770cea42cc86190bf08d21df43fa800d2182144c0b4d007024205a2006c68b001905a622c8081120e0f42044c003093642f401c869b0dae01ec0e6923c807342f485b846b0072014c04487f302d23e2c035806d20da428434a83b1215e209c40e8823217643148618575073206321d8c633076242ea319c03902d23e2c03690a100d641b41c790b70d2a02243f9805308d642f440d8821218a430c2bc818d8efa1f3c49889a2811342f40b48f8b04d642dc01c81691f1601b4850869500d641b4029846b217a42bc14188df122624d4044869903190ec61d890b6811318cc04490a68c6705a47c582692179022601c81691f1601b4850806b20da42bc85b869500a611ac14188df122624d40c6803900a642dc0b48f8b00d641b403690a10506237c48989b9217a022433b8675218642fc40284590eb220ec4364089807205a47c58053216e01ac836806d21420a0c46a89ab1206237c489898f00d2401c15f838f0d2a007c0108003093642f436b80890efe430c40286e081131d0c32f86d90e4a1cac8604039a16e000c85e80390112209c6d04089a16e022431940c391aa26ac48186e0811342bc01c90b7217a02247c580c306bf09a485340c3a17a2084861881b218a1fcc001849b06be030c850435f88b21df434880670722482c46f88d5122626ac4d389030f9e0f342b8857906a20d7c8369051008e0a1491781e90f79030e12b90bc807342dc06180389b4342ec256899984d63e2a498c98b126212324c4c9ab112d030e85e826b018524be26d85ee914f249c1884039a16e00e4319d0bb0763000c24f90b2847b082c4c44039a16e42f401c816904d23e2a0b4c089216d02c639288df1226263a01cc23d21421a54033820b08d6000c24d90bd214e4c447c58039016219243258675216642fc1d89007057e05ac11c88d711b226b44d08923113205a4319905102a2011c016809b020118ce85986610c660104240416989de05a21d8d0bd016219d485f90b30c96192411e93111f1600e485090af214e000c24d88a702a2011c14283b1005a046409a88d701363f244d6803d052613bc44880c6914f42f405886772186198401c823d214242bc033800309364144319835f114e4314905877d0fea237c3cb89131331229e2c785cf0ba2181c2b6853d03c6067a058c23d26223e2c85090a70d2a019c1058003093602c480386c3857e08e446c89a1113205ac080809d02d102c611e93111f16000c24d80b102760a121d8c067125d02c611e93111f1600e485090af00ce000c24d90bd0162431490588df122624d409d8099002a078c34a806708d6067c2b8848c81631a642c786d70b9e174430380b10efe1e142b640b18fe20ec442a813b0e6a41aa01cc23d26223e2c85090af214e1a540338003093642f4836838f0506) (ReplayFast.packedGroup 6 0x2234489896b130a23740c480791262431434287fd241649cc85086a9093124c600186a507621a2c93986830d12430449890a090e7082c11d4189911a25ac46e888f122626143918471000641b434583af214201ec3548189093243143429272875f082c34492bc83131c8c352906d1f161a2c4478913130a221c4d684710016429c0018ee300f6126493990b30c7218ec341803721820b7428991a9200e0ebc0f387dd10e631d46238cd3031203e4007495f801609348534955849a4282498c2dd11a91c8e39190b692574ab400149079f9249ac478c11b0109235603b820f0766486a391cf8b00b61c8c98547cb80061fcc40487f10efe430a391cf8b00b613f64478913126a000c170c687132d06364c289a705b1029e489888f115e49ea005c7cb1f16002c053857105c242dc00182f70d5609c4391906d0b2e000c86287fb0d0a0b8485b807b074246a426184fd1226223c0c644fd89fa000a391c0030986015c98580030986223c4898985115a2354316872291ab1ffc00148ad901a000a170c003098611ac343805b05c121b63328807246d1ffe8d790b2814f029c23880030016168c17b86ab04e201ec3fac6a909ae12623f4c033010d1f2e00182f70d5609da3e4c5750915002e00590ba8efb1aa435090a121821c9e10592968e471d7c35c46db8af617844aa89a912c91b6634489588d17203c00145898cce1a0c3a586b289fb26141afc75f0d6d0b9e343929c814f42dc0538f8a85c30d7c24540a780b6000c25786870f95002e7c5800305ee1aac138827700161fcc40f882507be4314861875f0d0a19943be86b112f6260c4d5896b1256266c44680a7216e11c403d86a905c2126c3e442e180f646a400190c50d0a19943f9875f0d62260c4b5888d031b022c0909305200d029e001868508d612bc02d848b24ce15c4836807703460544170905080170bdc00186ab04ee09c47c5800b20da01dc1d080a708e21aa42c691a90932068415d81150936075480390b300aa048401b8103010a479444b40a785ee000c3558277001641b41388f8b216e134c02d8003095e1a1c23583a100ee083c27e8571091624ac4d5888505c241440a8805b1dc64b4c2c4917b031a00bc93580a700590b8602d8003095e0e8403b8ee30066021408c8121024e401c7e481e320e246f417082e70812072423081fc89fb000c2e881a103e2078c80381211806301c5fb87c7255e43120c6c0030d0e11ac257868b0ae2122c49589ab110a24cc4b58983010a049c7e491ff09fa0632345c003095e11ac2e78547075a159485990c3100200dc23f863da31e48da005cf8b00ae0bdc00186ab04ee09c4005849b0c7a01ec8598037010e223c4898985131e1b6434590c48db3000c34287f724e51a2e10780030746486c15d874121821a0c3a587268c7b002c00186ab09a500e64478ff30d65002e7c582f700061aac13b827100160e2c01c90b708e201ec35491a90932162c2da46378fee000a319cff3111d16d63a0903e8073015c001846b0d0e12bc1af9267091643142b886a72486430c332803920a200cc4009264807300e42e7435f800612bc4cf892a831b42fc33187550d6500e600184af08d6151c1d690b3006e11fc8fa80868017002c85b807b0d5211c400184990b16431401c8169897642ca056c609125d00e600187f71969002e02b800308d612bc64683a307b608fc8628c9b18d2499c17f898c800742f40058999217a002c001882702d1000e85e800b00062662006c7330ee9000e85e8039000600348368079249e0632006c0ad001a000c1cc90c5031a02b41c5800d00b2082c00590bd00721a6c001849b039a162c03a87f1200e191c36b82670e66429c1af90c1057e1a3c11c457380f2493a056d0bd0016099c05690a68adf23544d5855f910a02020c8c55f0bdd02b6001818d001a082c02c856f218a1a4c11d88d51356221401c9299015a003410580590ade4314349823b217a00e4927906d0d36000c24d8471093216142b8929911b6262c45688d51356221400680591dc602040c8818f0232048409381d5029a401c7e490510a1e47fc0e185ef0c1207fa2b7c003031a003402c820b007242f40e6835f00ea18cc11a43b188e201e42cb849886bf23544d58885001a016485e8039039a4a64056c075200e02260908080801b002c96490bc80170034850856f218a1a4c01c8003093642f434d8471011201bc24c90af1b92082c056800b0fe642bc00690a1007242f434d8003093611c4044806f0932372446a89ab120615ca061c0632481002e00590c5215e00348508039217a1a6c001849b08e2022403784991b9215c434983b1217618dc861880b0efa1f3c4d1898b11b6082c056c269047608dc853805f05824bda005d0af076242ec31b90c3101600e4001849b217a1a6c238808900de126400690a11b9215c42cb859120da030c32590b3015a15342da868f2182144c803835f00c6082c15f823511b2236c4d0898b113222b40c7816b001604022dac04700c6082c771823b11be235446d89131356262c4af8903115a16d41e88191031e188c22b81d5029600b42708ccb0402184c2f740c3a15e0ec485d86372186202c00690a1007242f434d8003093611c4044806f0932372436b8269214e030c34790c10a261cdc3969007057e363457287e90cbd)) (q (ReplayFast.packedGroup 6 0x1ad2455c16904ca0f3a43ac13d022d1b8603182e70d8642cc001849b0cce1a2437090a7133a4a0a438c5e107e637244b34243896e090a361c68b2176018c17380030d12082c37090a70d86401c28990c10e960b0411c88df122626144c787250c5e13f435946c3800605a403182e700de1a2410586c28d1705a403182e700061a247c590c507321b84853925911be244c4c287f713721a2c00146e184ca05a22bbd25b10ea22aa1e7d06d2142018c00182a3079e42ec27ec4b721650f3e83690a100c60a8c24d90a1215e0e3c001816900c60b9c7c590c50ffa496446f8913134e01bc23883cf21821a8424c85710f990f3e1c7800302d2018c1738f8b218a1ff434489b924b20b6646f8913130a13f2151c6e1217641b400190af10260b64850820b0d120e3c151924485b305a41278003215e1b8485d906d102605a447a86850aee0e4c438818d079e244c1a888af242e063c828814b008e05fc2a385b712b625744c5896b1302269416c48f5a15e0b9c35486e1217605a40378471218a3fcc47a84990fc646a485380030d561d7c4918cb292ff05a40018bb7013205ac023900721664144175895f0d06430247ac169012e23d2491c7370eed23d617386e108fb000c0b490b30cce11a485790a72176204c03784590ebe1ae44be897f130226b44d0898b124623d448283d107a60e2c1a891a9012a0aec1878313051211f47e4903f2072414281fc041048540e60e18179004603927f9c0031026000c0b490b30cce429c03786ab08b21d7c66e86b90eee26044c5890507a20e2c39b91a88dc341b40b482e700063e2c86286e10fee05a41738f8b218a26e40018ff30d0a24ac93b4ff382d2094c85046e1800605a41738f8b218a1a144dc906d215e25248508ae502d2132403784710d5212642b88f8b218a0e4c00187fd0d0a21c40b480031f1643141c987fd0dc13e2e26484710b160ef23e5c00310261f2c85d4ddb813a041245cc8b907e637264ba8910980705446014da186a205fa6c6c1e3022d301e48988de8f971ff486286a70b1e0ecc3e54c038766068a5fbc253215d11f601e80bb08f92b9612790a6937349bc00142e7a16e000c4aa82e6933f136c283468b8ebe1ac2173c68b216e05a413290a705ce42ca4cec20b133d0b9e00186670d0e0b9c4ce499f85821d2c8f8499d8ebe1aca4ccc69f12ef1b7432f495f808246bc8c782428d171a2c00190b712ab1284859468ba15e000c85b86872166199c94e868a85cf0b9c00149498ffa482c495d1ef0d691a2e3459236920f4a7435947ff891225ea3fac101013a3f2231bc4db0a2905a67c5800302d2002a27ec7470d6102c60c780b1115d029e4d9894880173e2c00590a100b23e2c05390bb0016428445680030d121fd21b5c13f022d002e4af800a848711a43339280831300dc043400b831215c405390bb0016429c7c58003215e204c27e836b00a6016402b8055214241b4803820f0d52165c16d90c504860e2c0cd818d1226223c0458119000e489c7e4436ba15e13f405390bb1f16000c40981890c6e165c1b54637a15e13f400186ab0c6e01ec13946378312000c05390bb215e204c27e8f8b20da18dc86287ff0d4a002c85389070d061a2486090a105ba1fbc12149078fea000a3ffc0030d56083c13944fd814e42ec7c58003102642dc343805b0fe90a8e46f8913130a1ffa0c4c1890016429c7c5824d2142016449580031f16029c85d82a306d7431434287f4854725540c4800b214e3e2c77183a512ee41440a890390342006c008805300f201c40f290b7200e13f448381c3028a0dac15180e492ef06244aa83a51256002c8538f8b000625dc85b86a52486093486190a10cca1a2402c86b50c661fa24bbc05b09fa1fa24aac00320da2664850892b0d123e2c05390bb00ae1fd63fa90b29263460422d492b814e22b485d47c988d61f22446c6a70746490a3fac03724c646ba391c13f20d51c868d885ef02b2151231bc5770c6d0eb623887f4814f002c8538f8b00061c8c1d685710b161634862906d0c6e42bc39080a707322552390c003075a1c8c2c592a28c6f1ff41c980a7814e0636342818c875b002c8538f8b03120eb402c8954875b06243918f8b00061c848368637111a24ac8628685075a1fa482843ad80f2000c81c838b07424284105823b11be244c4c286b524e619941d690c3104a173a495c88d0e461c8483680790312002c8538f8b00061a941d29243049a40e486190a120a2199434480330d6a463c498488d80064a8c390906d03124a3c1d2892b01dd18de391872120da01e40c48f8b0006221c447888d133226b4489896b2142248c4c288dd04161a2411d838b207241440198931218a18dc938493180f240e482880030d4a490c86190b30cca1dee2a9847f88d211fa390c93103121c8c0018887111e22344d6891312d625dc4c288dd13324284105868924ee08e492c90c50716207c35292430fe2430c3bd86650d661ad449590c10e424a5423490b29333257c0c4498d8e8e1aca0c4d0af031226347c580592142015c83680530016429c02a900705b6022c08c8007261a3f224c6d0af031224c69858f8a83131c8c238800b214e3e2c001888f0312244c029805900ae01544c290a120da401c35482db0932235486286850ffa49ca0c4c72308e2002c8538003111e) (q (ReplayFast.packedGroup 6 0x82410f41bf835606fa0e0c1ab038106ee0d581ba88f711a423d448188d212020f0c1ad03c107760d681dc846b082c11a448b88d6122a11cc20b047108de1058236891b11ac24647cd896e40fa3e5c91f12011df648f88c68e47247c45d472192ea24fa361c913111d0b9e4b582e68d1725ac499466d92d62252320c993127918fe4c989368bc3264c450434f93520d3a2dbc9a911f50fce4d983f286bf26cc1af4597936624e223ec9b708f9053e4db814e8aef26dc47e454d9342251a2a2c9ad1121003e4d5800e89fb25e4320449992d21782242c9650bc111f64b085e087e7258c2f043d192220fca1e7c90d07e50ec648783f286bf242c1f9414f9146053a1a7c8a5029d003e437800e85cf21e400742d980c2483a15cc06725d10876336821c854711d48fd428780ce481a0aec1b502b908be108828683a706c40e941e7841a08ba0e3c471093105ae109834e82d311d42a2414b8366079a081c6a5076102c6228911e813701ec8d4400988d61a5497488df122624d490385af0919000e04d849b001242dc23580030d0e040c2b88485126625ac4c182e700ce42840588169049e094c85390af0f960d7a081c09b001242dc1738067214201848038169016201ac04b81e320d608fc0d0409b801242dc1738067214205a4058809b0f962fda04dc09b0ae2002485b800313722554343846b2542121204dc0b1001242dc1738067214205a40358061200e495c11f813b02d202c400490b705ce0184803806b20d500260b4800300120ae485d8f8b2545002600180090162026c35483b1218a1a140b4806b08e212642c690bb0b2615c41078ee3216612dc8d7895f130241444c5804702a2256c01685b709c2151c2f781c72281026e00190a10d1200240588ee302d2026c2c6859321760a8c8578103200e143c2f790b3096e32d44af83e520a2011c0a8814a8207017c0b480b100061a24004806b05b20e2c85984b7235e257c4bd826520a226ac85391cb112e0afc0b581d502050b664dc800309fa08ea151c0b10b2e43142c690bb00064284344816900d61aac1e082a300be401c16c8047216641441dec4b712bd0b6604c813d04dd0a8e00189b90d1213f44a4409b80064284344820b001211c40b480b100d6126435090c11372026c85782a304ca495c853838b05821d2c93a8236854705a4058806b08e2126435090c100061a24803826500be429c3a592750ef9026e0b480b113720024035847109321a8486083bd218a000c850868904160e4404d9007054608dc15d82c10e46429a151c9b905b2000a04dc0030d1205a4058806b00be0b2c90588df11b2244c4d0898511321ac43a590a70136026400a8045033e3f240ea8dda81370f3c0b4400988e205a4058806b1dc6000c24d84c9217642cc15c82a32142083c23e804702a200b424784e10136300c86286850012151c2a691412186071c390414b8f7a184c0bf409b82d202c4035847108fa011c26490bb05720a8c850820f02a200b404d814b000642cc333849b091e48bc60181a303aa043c86283a1200e1a1485786b512f626044d5898b112e241408280ff07a20bfc572447d82d2132485d82b905464284859849b20a211f405880030d0a1a0c86290c10e82235223ec0030572257a1e7c11902861fd215cc0b10006204c3fd8807215e431486185970d4a0e9492142a3893605a485980030d12052c3338471016201ac771848f0546011c0a8922f0346113c11d805f0012401c2a3810f228205fc016842b230d08ee344820b125608ea151c49b000605a4859868909920a8c85d414b857242840b482530992093c24d814a85730e2c0b490b3099242ec24d8003091e124415c88130ff6201c85792ab21890ae60018689071605a4058806b03460544151c95f20a102c636190af02d20f3c036906d000602c4032805d216e401c23886a9049e429c15184990ae2144c86086830e960ae423e90bb13723e2c86287fd0d6225ec4d5899b0f9911f685986c3215e41b40588065216e05a41e7805d200e1aa4151806d08e2126428990c10572000c40985a30d06083c25b8cb5191a257c3f190510b3a011c2a08099020e00b215cd06d0162019485b83cf0d5205a403682a308e2126400186c3215e0174803824f214e0e2c1c991a9218a04342c590bb102613f44bf42a3a0da02c403290b702d21b0c264849b079e093c0a5c09708f902c685980030d8642bc0b482e7057242ec7c590c50ffa41b41c9868513720f3c354806d0546126c23884990ae211a40588047050a046412790a70d16401c3948fc9013a00f43ff87cf24f218fc8618565029615dc0c7414b879e1aa40b4806d08e212642c2820f20da3b8c0a5927d005a13842f747ff9346266c4c589ab1302226c48186b102020c041e8468b879e05a436182a3093601b415c90bb049e429c0238003215e0b9c7c590c50ffa41b41c986850d5211c424c8585137215c4771850f0a2617bc860856324fa1d2c34540b180061b0c857816905ce0ae485d8f8b218a1ff48368393079e1aa403684710546126c24c857120a2053405842b98d860a8c27e800285670acc1fc82b88dc3179428c468b8d161ac2361c16904a60f3a345c7ff031d0f3e83690a1079e1b84803800300c61b0c859866709361a2c85d8689041622ac85382bf0472237c4898985115a) (ReplayFast.packedGroup 6 0x43143e690c720d208348b649a180d602641299121041e11c4035824f221a126c265913722b2455440987610d6e25f48cf87cd122241a49118ff8930b01948ab824f221a03c48e6849b099644dc8ac91550cce26843b090e304a6448440986b712fa467c8e887cd20d2054412490b2920302747fc4065930a3fe40228901228a01bc032915909960262032c0650d564134127910d22aa1d840928779178142d60e181fe9343126c85a4901a13a0194826805d22ae15d448090e304ae456412982490d0e12ac89090c70916204c33490bc92030174127910d0d2a24048bb91548b3f095c8714563885e0ac2032c9851ff242748ab89a1218e463c24d859f21c6094c12b912122b2204c3348563228a01942ba8687091642f694d92368ac7083c24d80a300d2011423890bd226e4314341915b214e0bac2b1459f89362684863859f228a132c89b9159217a1a24862459f8462268486386950b3e266c135897b22b219a4359875d22a9463e4c28ff900d246060228098a2ef15d4252848aa07f0b0485d91449343097c12482632242438c8ac80630d120ebc409891d12f646bc89b4985a13a455c81f904d134244dc03480af049e443485f9177051e431c12f824904c626148905177849e0264629804905652616871898522b1459633991d7232e11fa85fc4b122a92686127910d134204ac8aa49a189364274127910d1342438c85f912104be09ac863915900760a3c33486890ffe47444be86b321871d848aa50bf87820e3c1dd8bb2934302bc127910d0492268281fc24f221a0474057913722aa141481f49a1a18e0acc1478bac931f09ac890426585f22eb2127c24f2185096e10f90c6849f0994890898f049e41a4134825b22b2431c344803f0cd245da4c7d15504d245642599136849f093c8a2806f217e455c26481470509093e0a389a1209a018412790e322ca0a14132806b04d2096c890909d22b2431c334898f094e45524c7c38f131d459685f9157226e13348ac89a1209a0184343849b132e24b449a8c0723a2199c132825b22423fcc15c90c7078a010c10f50bf808e42fc84e85a300d626840a3824f0132438c134849b22c942fe2d180471342051c12790e3217e451403780990936132c8b2d0b522b142fe12782650b3f168c0c284830b3e15d4871912107760e3c64849a184d2456489b89a1216f12cc8aa49a1a26e09a48ac90bf134242dc8aa50bf8d12430a4d0c13d00d20264134824f22b2438c8b286891ff226848ab90bf12fa467c4889154934313248aa89a1228945de8e8897d101e1ad24c2c063071e26128b2d1550eba093c12d90e3218e1a2489b84b32189447e24d8098a18b010c33486b312fa467c8e891dd23ae138c144925ca187093c87150c18e8e456a85fc26504b6448486388130cd21ad285ed1550e9242ee289915aa16f01147fc875d127942d604a9155226e455c8268939221a017c333868904ca44844098985077a1ad41c7906912fa42748cf91d102a2096c859d0c72163010c23f821f0a8e368249cc6891271142e24d913722aa1d2449545058a0a179428550af8d2a019c16088fc96a301045a85071841e11c43549071032646ca31ec6670c7a2442853c2eb21431a8c8d94193805a064c08b5071847e04540d0493d927a24422b1c02d022e0d2c22783b88323158c0c8506d8a8e0d440be47c980ca1f22835c7990cbd41463b1853292871114233493f807a13ac29989451286467c8ed893ea00f18bc803478380c20b641618782a08317a428c503f89d62ee24d3d1db134d40e62f68516a00f0b0c3924ff38d0e199c94f4fc98c9a1c4a052c6e5014a08ba771c91109d61ae26edc761133a24aa6e8c0c7234a47726e4c68912cd300e0ea8bf78c46080235cc6b90a652d462a7847a95cb183c4dcc4db0a0126de22884089367188c0ff49ad8c16210a4d5c8bb0c5526a61bc8566934f25ec49549398db21d8449c49a58ec2267435b49a3838605f24d0c487122126764bd899ba3b60a1a4c9c6090a01263e407823a931703a40e5892e930b199c409823a93031d8c8f5853282e305c40ae48098cca202435a4911807a24424bfc80f0d6d25e63a1853292eb19bc23f496b8eba1aca4b4c4550295259e15f890492cb2d4411a4963871e247a4b0c20f0059257e31691dc8d73153449246b78d7218b435b495d80de237a4adc7f112ab113c0a549499dc217ba4a3c4eb23b924fe6e891dc927b463c4954939a3de24aa49bc92b0cce01044be919f08fd1b6602f86d892671a2411c492b8cce1aca491c6a1038d247e14392fb0571244e22c823c922313ac8dc490f90621dfc417490d80c2240a47ec8fd050d242e365881b10421e2432f40c9819200b2482c10124a608e2481c2870d2a240615f88fd926a301c11c48fb91f642e424e90b491f712c425290b091eb1aa40e348df8d36071a463c0f920ed22ee2f28516915f019c96148ad80e2495a455c0592495229625792649147106c8b2400980ce0022450c04b2071226e344899c913312b4934489780e241c244ac20f239d224620e917690db12ac436488f80aa1b6243cc05912b121de03192c690df2094923483d80ce4c02403c46b24cd0a0e03382828fff082443b44fb89f642423fad1b5238d06f60d581bc83b706b40ed41df835a077a3e7c8331079086e104821a843f))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc8dac4eb226d46960c2915b1156443439390e3041e463c8aa875100ea1a6c23880a3009646948d9802d04960d2c12a81c307720fd41ff82b10a66138c07647278d1e1c9a8d2c04b115644348ad918f22aa1d4415d83110512070c09b9232a31f22ac886915b00ca3ec4826918f224246d448e91a504aa438a8dec5330a9a22228dad18f224246d40328fb11156443409080550abd46d60328fb1006a0984863518f80ca3ec48c791ad806e44da8d4c4bf22a946963478878a1770d7485d518f915644348ad82c300ca3ec4090805522da22248f9874f259d45b603280811f6122ae455911f80ca3ec46c69154915722ac8aa50c589c6430e33991dc9157097445590c6a17719c410f48ab80ca3ec44558ff9006242ec0948085110e467c89b90bd8ce6251a26ec4dd0dcd42ee0328fb100b2094487148ab80ca3ec48aa88ab1b1b12d489b48aba2b60944871868f00ca3ec402c825d218e00d4133912122aa40fc8268139014622ac0438885123a42dc84e80711b1922ae0328fb1057622aa81fc68f00b2048c165808523fa08e27f9c4b922ad22b634589968ef715cc8ab463d8ef64572142c68d00b600c409491e8849f01947d884a922a90406311820680cb01941428101228a01bc264872882030404890824f0d0e18f2127c1012242093c31ec26b22b1093e127910d217618f4036806921c6413436c891d12f63fca31ec285008a0404890824f221a18f404c8253026a438c8aa904d094e243231ed0bb049e443424d9155226e374431e88ad12f53fce8aa8dd18ec2129c3594285850a3fe24cec12b09d624443b086b892cf1534299428582024484127910d04be09ac12990c722b2438c334828f0d1242fc46488cd23a224748f9897d0db241348aa876102561acc18884a7207d0406032824f221a0a14266915512ce04047fc812b04c6267486382b3213a0a3c2b98bdb228a127489b499d830a093c886915502023fe40958967050a0f041318257218e0acc87183bb051e0e3c5eb410192ce019414284cd008a473484e9137050a098c86380430ce6259c12b90e3020242dc46b91d123ae010410f828920d20d444504967850a095c8718dd102320404127910d00be259c04e899c850b167c14249a189c6265c95491dc9203017c7f948ad9336438a31ec4b3049e44343b0893d1ff224ac4bd91db1342265a080c2850202167e407915882034554032824f221a040412b90e30d2a1a3c8a2915b0ae6144c84e904d00c60e3c15f823482032364928859f00ca1334127910d0d2a1a3c8a2915b00de15cc289909d209a018c15f812502010a16032824f221a0a14871863d22b2133445686950d1e45148ad806f0ae6144c84e904d00c60e3c8aa82bf024a08d446c9251020304043948900915b42f445650bf80760a3c8eb50bda17a263c86350bd8c7a098c8ac48ad8c7a456414290e3115a427485b88d723a242f489b824f221a01940218041043e475c834835106ba0a3c8ae8ff90aca268a456c63d22b2093c886828521c601942b9914500ce22b4826895911ae474489b8263218e01040219069043e011c0a8835106ba05fc2b2915c808301041ad821e915b18f48ac80650ae64514266828521c604ec033806b049e443404c802f009201148638ff9051e475c464891d23b60ae41c588ad0ae2123285bc063071e21ca31ec24f221a0a1487180650d1218f48a284c9218642ec358897b123a1b6485b904d00c6144c84e915b0b1a0b0411b838b115942ee3339136a16f1a2436c8239209a0b0485d4ff3813a04744b3463da26e0a1487180670d12199c250929e850b0194127910d04ae4564142849b099245148aa91370d0e1d8431e8ff91fe62686030904d218a42da142c249218e26841ad9069226e01b4142824f221a095c8ac90c322aa12cc35b897d233e24444ce49a184ae456412490c7134244da85bc249218d2686333824f221a010c10f91d1218625f485b86b680cb2684863915704c6456403284bd22a90196127910d00ca2684863826322b2430c8ab825f2242204c12490e30d6e25ec48e86d91ba142f613190c69ba304ec82649a5a3a225f435949a1a26e010c33980650232455c127910d0276050482691551ff212c414784eb013a37424cec1411ff12616021867321660d6c3cac92910f6087a032d157049e44344c29145134a431c032802f008e011489b90691ff2127c2a7828f22c90196032806b223e455c0328985228a26948638795131f19cc89b4795933a456486389a10f2a44dc0a8804320d242cc494887b043e0d6c4c749a1933a45648638351134142ce2a7847e9343095c87191370086087c4cd88c88f2b01ac4d088d7125a095c87180670d2a0ae43ca848a9343467c89b804308fe151c2a7817f20d126768638687095619a44d0899d2242204c35a897d233e474401f906902a242c489b49a1849e44340178047008a44dc8348ff90a9e0a3c4d0499d8cd212ac343824f221a094c87191550ec2267435949a5930a45148ab826322b2269412f9120934b269412490e2934b204c255824f221a26948aa4985a2ae093c8868985005e01240238045226e431c8348ff90a9e0a3c85f9164934312dc8b2498580ca455c4c2904d08e201ac127910d1342438c8e6849b099644dc8ac91550cce1a243b086b3127a25f47fc919f0146) (ReplayFast.packedGroup 6 0x48c040888723a20974863835b131d18f682680651f62015412690e320d200cc3b9912122aa048c040859f213a221c8cf862d0d2a1a248a2915b22b1167e4428489123a221c10590b7071e053431c8235118e4ad21e9c88723a2467c0328fb100660f4c33086790c7a12ec8ac43d3809a222c81b845703ce0d4412e859f07a51dee8aa82890436115c83480651f6209348718033209a01540918081111247cc3bd910d057e0c323bdc327043741a40328fb10ee6448412690e30066413402a877b0c5a45540918081110e221492f91d1123a260c4ac8239221a0aec4bf833b051246a410d90c692ff064c0328fb10e861dac8ac84c112fd46a60328fb120d200cc826805502460204443854505120a947fc809d236a031a10dc35b04351dee8aa906900ca3ec43b99121049a438c019904d00aa064c09180811112497c8f989830ef61d0c8d4910d0ed6456434484c10d6546a63a1824d21c6413415f92ce8ef701947d890690066093487187732242413402a81230102221448e8887233e46a48ac877b221a0afc4ac82350d2a0e3c8a2909d22b715cc8ab84bf22b51dee8d4915900ca3ec48348033049a438c3b99121209a01540918081110a247444391d123960aec11c8235071e42748e78695097e1dec8a251cf8ee6448412690e300ca3ec48348033209a01540918081110a247444391d1235245648e582bb046a0e3c84e91db233e0a1c8a2857322b6455a8e5c33b04ba0a248eb90c6a35301947d890690066093487187732242413402a81230102497c4c18885123a221c8e88689007e46a4260893310e6431c88686b505760cec1e283c704422fba3b9d06900ca3ec48268773234b048c8aa496b890e47723b9d1a522b246a4886824d21c61a240328fb10066413402a8773010a497c4c1915512d619a412c90c6a353093487180651f6200cc8268055024215bc36c51a580ca3ec4019904d00aa4694040812104ce44328d2c24d21c601947d88261218e00cc8268055110e2214444919f23a224748f98267221a048415f8959134608d4316869522ba0e2c10f91450cee208c1a891a522db455c8d4916ca34b064c34b84c70dae1d0c189845707d145b60328fb10066456e8599136849b456c8ac824d2349268e3388363239509360328fb1209a0934886812100aa4794863803522da221c8cf91d1217645748e7913706a20d6c3399069217e3fcc4d18ff8a16319cc85851e5a2b6092c8ac4ff380ca3ec401b85470aca3fcc23f51cf80ca3ec401a812100aa020444391d1131f263c10f41cf8096073a31ec63d0082431a8e6c75f0d6d18f6330867f0c7a44da8e5c21f11a2497c040515ba2b645143b980651f62413402a824d221a048489b8037010a497c4c191550ec21adc3f98667110e467c23f85471112153429a86230b6249fc8ab46db8c3a14dc36d515b80ca3ec42578687209a0154126910d02424a2c032808b1f6141c633490bea00f20441e948f18d0e12bc01a80398cd200e2455c22f08110b76372822e849b09341289158849b41340328fb105ba09340328fb100aa09148638035010d0b760c982dd00ca3ec48268055115645140d2809a915722148ed80651f6212bc17047478cd21a0c3a589a5217d093e018805511e1064e8ad824f22b21d1c0c9925f130622ac8ad824f22b21a0c8f241939156064c7fc80651f62401c003c0070115401e45580651f62064c7fc8031010a04a48aa500580621a0c0948749007300e404248ab849e45643b9c065049a3ec2285c5850bdd064e127915900ca3ec40c9824d898245520c9d15b049e456434180651f62142c86386690ee601648718193049a44343a586b31306497c8e5808a83270194127850b224209dc0328fb10ee6015482680a300b2438c1078057213a014c12791590a16431c33488ab228a11c48ad868302720b6c04d81930096455489b90690e9224ac80280408ee7093c8ac850b218e19a48e6915b0d0601947d88773010d263627191dc8ee7497c4c1898c8a1747340328fb10a16413402a80870a1641348ad824f22b21a0c442925f239e261c4c1910d0e96401c359450b826e0134455914501464734287850b221a0a9491292330c2e1402285d15b049e45648aa874900ea1a0c0328fb105ee04b43b98c05091e142c4c1925f010a015c02c909d20e2438a8f2c92b226d473e0328fb100aa093c8ac915b110a247412290e3059624ca8e6c065235a3ec2860c98324be022a483c37502f122ae0328fb100b6456c12791590d0644dc3338907049e43048ac424f80ca3ec4455910d049e472e0969154a38f19cc859518f8ce647748eb84e3051248926c6d22d1191093e6c69145049e456c6c69145115644348c790af21c5463e8ad8d8d228a1a340328fb10496431c01a920c9b1b463c0328fb122aa3634000805700b24274871857322ae12fc0458887233e474489b91cb22aa01947d8857322ae12fc107807508e242f48e38ff920d2028c9244311851e0c426c6d15b115644340328fb11b1a41a40198081110a247439390e3110e474489b91c72397092c86351c78ce601048d2c255224136368aa80651f6236348d691a49b1b01946c68fb0a34b22ac886915b231e45543a8807508e201947d88085110a222448e91f30a9a1c9c871820f238e3fe4051804b234a00b40a8909ca38f)) (q (ReplayFast.packedGroup 6 0x4486169911f918a23ba886c27b05fa0a72871c6f10c021f3a863c07d04e542de2198848a1631ea4423509d842a09c237bc7030dee197a7fbc60b08621144424885310aa1bec7fb4f7588623dd2065c0d3019541b613e831b021a1d0422982f28197032c01650698862182c423504d888218840c587c703c20e747fcc8ff11813dd63058f749fef1a7c0c14ff38e46253a7d8c22107013dd638388489ee71c2406d82b49ee346c43df498f8bb613da4bfc94b0aa925d62ae85ee92d70cfc48448c7918e13ca4aec4150bf603040e0c1670381231e32088b690ef0abc140871290173f747f8880b1fed1ef611f82ec8ee702ec07b82fb03be44fc1acc5e111850aa633990be8437132c4ae408980aa02220e8c0411196022a0c9c0432176465c94840c5809606040d881d10bdd01960328fb1235a0d640c980c50a2645140328fb122aa12a410d82a886b3064c0628513228a01947d891550952144410d83591ee6221c442919f23a2476c143899721c618b4107807304a2092c12a910d218e448485f803523ae087c7fc828906b6028c834804b226e477427180ed03a245ec2f7815500590aa604282a9025a44323b5c69504710aa61ac80c504a2438c10d819300ca3ec428982a92289152685f812723ed0f3e31682388437064c062806504363ec21acc0c5032601947d883590437016c10d4359818a064c10d80651f6246b40328fb122b212bc343928b06b10f2e16e8408876301cc85343af8aca47021acc065010e3ec21a7c669006a221c44291d1123a1ffc10f8933082a09ec16442e3806a049c8fb9070800f001c04342c98d1201644998873067e10fc12dc2d311da0ec2126c6890cd21d8435942438a4e25aa10dc5132289079601987e923ea090a064c55312e90316062911f00ca3ec48268055226e00dc3b9808524be260c442891d049a438c064895910e644341c581e522b2199c35a87f3043611941f4421b818a447c0328fb1209a015489b80370ee6021444391d104360d441ba825a83cb093487180651f62413402a911f226e00dc3b98085110a24740648959221a099c06240ff86a2087a064c0c5223e01947d8904d00aa44dc01b8773010a221c8e8919f04360934871862d0d1211fc8ac854704c2431c10f835102fa099c88690bf03863fe2062d11f00ca3ec48268055226e00dc3b98085110a247444391d1233e11a410d815f049a438c10581931ee23dcc7ba9121018a079407f838b07760edc1a58873057208d40c2833d068a18b4344914505760afc16282c908fe45642388079221a151c2b9876b239605fc8ab80c9009e15247fc90c7013a087c1ac834e81ff447c0328fb1209a015489b80370ee602144428989110e467c10d82e3118e07541d7862d08fe151c95b8ff9013a03fa1d7c2e3118e086c0a880c52242447c0328fb1209a015489b80370ee6021492f8983110a247444391d1233e0934871819312b208e488682bb075e451403c81a30b1a455c94881cf22ba45641e783cb1fe61dac8e581e902f90ebe88f80651f6244dc01b87732419073e3448813235d032602581cf0302461c06442e3818a448488f80651f62413402a9137006e1dcc0428885123a221c8e8919f049a438c0c983af21390796890911f00ca3ec48268055226e00dc3b98085110a2474443919f0436093487181e507160eec439862d08fe47742a392b70f790796171909d03ca231a171d11f00ca3ec48268055226e00dc3b98085110a2474443919f049a438c1c7887705c62ecc8ee897f22190ebe1c783af10ee08d4171915923ba0aec886876b239625fe0a287bd8f7a3fe2463c21b02a2447c0328fb1209a015489b80370ee6021444291db049a438c0ce81a100f215c48a2869509150f2e1e7911f00ca3ec48268055226e00dc3b98085110e474410d835107950f3e88f80651f62413402a9137006e1dcc0428885123a0934871862d0ce6199c4ac90c722b20974886434f879e0d3c83b43cb843e0df486340c588ae44841e5911f00ca3ec48268055226e00dc3b98085110e151410d81b903863fe404e80c50f7b13ac8aa43cba23e01947d8904d00aa44dc01b8773010a221c8e8919f04360f2c02790c70ce611fc836821e8797447c0328fb1209a015489b80370ee602144459037110e47448cf821b049a438c3de8351079642740a891412162151c863847f06fa19bc8ae43cb871e0f2a3ded11f00ca3ec48268055226e00dc3b98085110a2474443919f04360934871817d0f7a151c84e887708fd1dce3b9904c8ef7061c83b477380ca46947d8459f8cd200d43448055110e22148e8891d0ffe087c447893310e60cfc20a82c505922424470829c87a715343ae85328437093487180651f62413402a906900661dcc890821b02320204443859f233e42741e9862d0d2a1a248a291590ae645b231ec033097242ca1e9d04d00ca3ec402a824d21c641a401987732242086c08c80810b3e427444291db123a256488683d322b244dc8aa84b5050e45142b99157130a097486343d3a26e45540328fb120d200cc12690e3209a015410d81190102221c8cf8885123a25648868911028a3fe210dd06900ca3ec43b99121049a438c019904d00aa086c3bd9155024602044438885233e247431e8959221a231c8ac8273226e24441e98ff8918f01947d8803300aa) (q (ReplayFast.packedGroup 6 0xfec2008405036e06cc049825704d60bbc784837f022e0d6c747811f17e148b620088549c2f005c00c8675080a17ac3a2c7670dba242c36b46b980b215cc46f81cd1d8615c478e814d01020e6470b818e8cd706dc0d981190236045c74744ef836a06cc0cf40bd8d723c3435c8e711e2e02f433584ef0e8a0a549168ed8a48324a43618006a45b0124728802f1d3e477449486c30092394401780069d3f12d478847458bce17b428486b91ce23c5c1fd8407056a1d125eec12b09d62f7235cc6b9017a48b472f804907f6101c15a8f391d023a7c7a985e70bda14242758c54a45b1ae405e8f391d0200bc09392491dd2013c9168f65097649049228f470a263db43a58683127a3d4a920c6b9017a3ce40178e8124923ba4027922d1eca12ec74e824f110e467c4888f52a45b3ce49208f3924923ba49168887110a467c48e91db24a2491c7a382872495491e92381cd00ca092c1308eff24163ca2923ceb51e723d749238b50a4a30164925c24b1dfd48b6093922d010202147ae8ed100b615cc7a352498552234492f8007248312d47a9408180ae0202916c007097e3d4a52ac09d023a031a35cc3fb080e0ad405e86b9245a17b42f3850905262952916c5ed0bce391402485091d3e2952530c67710421b5a35cca61017a00bc73d875b025a39dc916866b096a1ae48ee5223825a39ea567c4c10a263d12530c29307f6101c15a85ed0bce142452ad22d18a923ce8e888f2949f04b40938e7a938b3b2478f896187424932481cf3b096a3d52456ce77096a39ea3aac63301091d162778c548cc718cc00342c389823cca05ec3fb080e0ad42f681b50802179c0db88ad017a083410a8903005a142423882c312c20a4c3aa8e831cee39e4737866305de1d141608e7f15c6098c3698e4509462b3a4b0c4710bce17b42848407036210047408f6d1e723d1c4b082ef1dfe0b0456980c114a92586346803d0492092c72f8f65024e128c02d80850e9618cc49542c387f6101c15a85e70bda142492482c31d02491c79c42c387f6101c15a85e70bda06dc0da80bd0a124924106802d1206085445684010eaa0bbc4b09222817b22b41fd8407056a06d420081b714c2492c74f924905860bbc107802d245a3a7c0d88a4f1d023ba405c80bd13890b0e74f9249036a06dc0d98a9b244625847b68ee905820b0c01d8eff1d3a083c08b802d023227124b0ca9b249217b40da81b709da3d5428a82c108e2258477c5223a45a3a0274fce9f24463a0274fc28f05263ba2553caa705860afc7804aa78bda179c2f58e8d05823a7a530c3fb080e0ad42f685e71e2e298473848ad87f6101c15a85ed0bce22b478b8e71120629862838ed9052a49242768f10920739c478b83fb080e0ad42f681b50362179c0db820d005a1424786847109de19ac01e8f0f1556298405b89db12062d2c8ee8097125239443619240920712842518f1504c63942456c3fb080e0ad42f681b50802179c0db8aa7115a49441769253041a00b4284847124b639bc7338e771cf2017c48184a1094639fc1318e44a4b70a4c92d8a9aa4a710041fd8407056a2a9c92882ed115a17b42f3925305262a6c284925ba49213bc92bcef5057e3a4a929ce6f1cce39b415f82911535494645683fb080e0ad42f685e70a0e49441499252a4a339ec3ad92511cda0a44929d22d249149462898e791cf606d40db81b3041a00b473b922d093a2d945a587370da6045c04b84d2a49f47f40425249836a06dc5548aab005922b60da81b7115a00b49248f38a49717b42f38506a4930fec20382b5041a3ba4740828f0bda179c2849247155122b61fd8407056a2a9c74085ed0bce142479c88ad1dd20a3c555924789d63d4a456ceff08e23d1c34a8f39007a22b47b282631cbe049c91bc4a3241922b677f84711e8e019c34a8f390942199c4568695130637447a94aa78bda06d42f381b7041e00b42388509246e3a0479c8f47007a2a9c77482490496397c7b28127248b12ec917c68724192a9e79c803d03620a3c5558a4f017227164e28f651e7219cc01e84711e8e095c72f84a3245d27164e284711e8e3ce425087ff154e234404b925f1cbe490602d8084a46f179c2f685090eaa179c2f6850905222aac916d22d1cee13a473d522f80b615223aac4710eaa0a4c555922d89de13b479947559cee39e4736866b0492092c7228e7f006e12ec02d87550d0e498c35946639d063a0433183fb080e0ad473881b5080206dc73782ef05822a6c1488e6d041a00b473b84711cf2019c250889a953706d40db8a9b153200b2911c2911cd9454e308842d22a5486e06081bea42f1bd4380865ea41f10cc30c91cb10921e648f846e38dc617ba903c195033200b28e0c37d238147fe2398500a3f715742e651f18dfe1bcc32f51ef8f421ecc32f42a18bf247b214dc2a107da0a6a8f6c41b016e06fa8f5d12b1f56128c89d51e98b6616bc6674f93893a12d47c951e58c261e9c8e551cf8a16145a8e5c433108d42de30c90b6a34b103c17c91a4a38319fc0f342f58fb6214a178c2f507fe0bc2179c10d0e6e0c9417951b58fb648f28d6c7db0b6946a603a81c6a34b09ec14e516d8e6a4b5a8aec33f2099456e3058848a2b31e4c1b3415d8a8205728abc4970f8545562138848a28b0bf413d86ef01820a7289fc78502d144de48488e10531) (ReplayFast.packedGroup 6 0x140c34081b1197e30ac11180c118b922367a78f551e661d2c76943a1831a198c527823b111a0e845af8cab1d312d7e0c680030ec22d7c7758683127a3b7a5afc18d000608ec7728663149e22341d08b5f110e467c7434681831a198c11d80bd0e861a0474291aea14f0bac76a43a18d5617b42f385eb12920b8c3a3805900aa015c7a48ef71d2a3b2c85383a104ed474e79888131dbd46be0188a4f235e47369178f30a35f00c48d78f410d0e016c3aa51af806246ba742c663017a063411d868100623a147a78f35235f49044884e9985c61d1c02a8f5f0a263a62742c0bd031a08ec33186810d563a143bb4ee38caa1c6a769c0311da625f44c1919f24be2444040858d1d993b4e2c48ee31ea93a163a18a4f195611c401886dd0d422d7c443925f233e260c35b8ed3041a19f4742865f235e244449580c90d0a3d5c3bf8f58a35f1fdc4008f3f0efe3cf2769c0031d0f244476f4e85836a06dc106802d009e3ac44888eac96bf00c4127808500ae16345af4cab85c61d1c02a80570b1a3b4c5afc5131d111a0652787431cfa39ec44c847111e239b4334803512ee221c92f919f23a2260c10f824d1cde083c73b87430d6e1fcc1a88e6d006a19a41fd85e708fe162449585470f223a0c34086851d0a1b741de899d83061c724bbc08500ae25da478c89908e206d40db820d0cfa00b473b802f009e39a4478808112ef163473548f1910e497c8cf8983019216244958e851d061a1434486dd1d0e39bc3bf9200913339e4343805b1cee00dc3aac75512552236018922e9027016c47847fb85f22f6a3e4c5ed0a291e0e04e811d0f05198e7228e55031a267472c44818b16223211dc23b1caa06344068e77239a00c433143bd9d0e3bbc171874700b601547bc8f4d0a263a8a11dc18d101a199c0da81b109021ad41de897d1306467c8e8925f04763914724803d055211fc9488e4d0a8e398c027837d03011206240888712fa08ec35b87611cb112063448687036a06dc8cf91d10f9a1d7c35b898324be08ec7228e571c9e3924154820f1c9a013c238802c847700dc003c08b000e488a0e7c6dd2401063605e8e7109023c545af818d1e12204c11d8e510062130c003888724be467c4c181cf08e23c347878687235d073e4098f0d0cce4a440e791af0f923c6c77886810d063c7433d877f041e25dc78c423b8902063411d86b9841a083c137423b89023c545af818d1e12226411d81b5036e1ae401643ad88ce07f211dc049008e3c3476c89851d5506365af84811e2a06d40d983ad033e06741c583a1074a3bc478e818d1132498c3fd823b0f9201644be8e51233e32aa0c6c5eb0b4616642388f1d0ff61a242b881b5036e06cc44c802d041a3b64334823b031a016402f8c071ca23a3c11b82bb135304ec08b43ad96be0eb42d181b50bce17ac0db8f0d09aa3aac2b4854f1452289401644d5836a06c42f385eb02f626a40bc43ad96be120478a8e71017a0eb477884d5113312dc78644d58d12498c73892b3005e25f44c1919f24be32ac0038e50875b094c26a8f0f1e2a498c01785a30bd639442618f0d113216741d64899848e001c76c8887233e4744948847f043e3c6c2a383510cf6206490f47c98d0a1fec35a44d59d86168c78a85eb09061a1c25587c90b3624b48cf8cab1ca2135444c4cab808e3c343e68eaa96bf120478a8b5f1e1a12cc788458d836a06cc2c6819e96bf2d7c73885ed0bce474c7868f110a0613ac04a8caaa3a7120478a8b5f005e3c4c7388e5123a6496c91b8084a4c7199c786525b910e467c78689111e21474e0da81b300b6016402b8f0f1de23b0c2c681a707663c3478883a11e3a13ac784868523a548de0948f10a2a306d40db865b22a12d7e2408f15017a101c0da83fb036e1ae4016820d041e192c32c82af1de21a247888e710bda179c7868503096624f43a187168d733c442408f151ce211c47868f0f0eba24448cf897d0d0e12cc49544819ce202f42f681b50bce06dc2409237005a11c47868f0f1e22140c275849d16962d7c78984cd1ca204a402d925b0ece1ae478c525b9e2639c478684eb0cae19d420383fb0802179c38b871316ca0abc423882116d60984433846716512d7e2d18f110bce18ac3128b5ea49729844235237817a08341fd8407055e196433a9237248f476438b52458f4e211a91bc4010ece21523a6c1b5036e4c4a35cc74d127d19ae326871a89033c3401780bd0cea101c1fd866b1e261ae43b386dd246e39440248047055e3b6475587170ce6153c2718481125221ec13580411e1148de35c80bd0cea1b743b3866b00fa3c4c7868e711e22476491b924a8d7319ac7898f0d005e39c435c8e5109723c4427592371d5649045a85237897200bc0278ed9248242f235ccf0d008e0124923466b9e1a00bc738840708021ae434086970d3a1a6c1778f0f0cd639440248047248919ae33592368d733c3401780bd1ce2101c1fd86b9008e013c72882af1db2494478c8f11025212d414290bd1e1e24a42b986c31d86015c04252538936131c78782851e21494633a85ed0bce1d9c36e85030e2d1ae605e86750d721d9c36e8e17099a4764925c0512493088c38b46b99d563c340178e711e3249240248e511e2204a425a82851e1e131c35c824b1de149260288f0d248f39c4922cf1123b213ac76c8eab080e)))) (q (q (ReplayFast.packedGroup 6 0xbba299c28f1dbd11ee0db81b31351091e2f684830a2d08ee00285ed036a06dc1068049005a11c428b804f036e06d42f685e70a0608340028049005a020c0c6823b1cee39bc24e813b0d2a019c0db81b3022e0aec47e423b836e06d41068049005a11c42f681b3025604ec08b85150e6e1d8c4f2408388e200140c68e791e6204ac27589db027611c477b840708020bb474a82bf15a5013e00281b5036e020c7a08471009e0834024802c809f013c77c8e7b000a063420383fb08020abc001828f02760bb474b82bf01262a6a027c0831e8239ec0c680c71d2e047402740c7880e10040db81b3022e144c17740839df239ec002818d036e06cc0338695018e046408e8e97022e0aec11d8082818f031c24180050bda04ec28b40c79df200140db81b3009e045c15d80c704773ccc34a806704722374131868b1ea2128414340c78d2a019c73d818d0107000c11c88d723a20aa4799404f9df239ec002818d080e06d41fd8401036e0bb474b82bf1392271c0168049055e000c1478bd2800f120c3e44005800a39640038f4100b62d7c0c68a4f1cf608ec0278083132a3be412582470005020e00380051e8239642518f32800b02f40c6823b000e013c33a85ed080e0fec00284e30106293c5af85150dba1d9c8f382af0cc6092c06384eb1e620efe4ca8ef4818f39e44ca8e6e8107001472284eb1ca9001605e818d0476001c02785ed0bce020c7228e570256140c72a87c923ce0a243b1849d007a14cc49f8945000a1514063422b87f6179c36b88f104d9058e33a81628107001c04184a9096a3cc20b1c6dd0ece1a5c44c8714810706345278007010639e402d8b5f1cee02ce0428887233e4c248ee4083831a08ec003804f017a17b420383fb0bce00c4041821512060abc2818f3123ce0a1479d4083831a08ec003804f017a17b420383fb0bce17ac04182af12920a149288eea810700c40c68a4f0476001c027808304963bdc02c808501662222041c18d149e260404140b38a9a4142041c05b00620634527823b000e013c0428887233e092c143899712be3bd2027c5ed036a06c42f381b71cfe39747a88f450062293c254846b00b60efc041828f1dce083428184d31e6e341c5a38b4b016600b40278eb325d6467c83b816308f5020e73f8e5d1ea23d1452783bf00b612a401885ed036a06c42f381b7115a3b9c106850309a63cdc6838d63169600b4027822b1d66371c0b3808323ea11ea456c05b095200c412343bf89d63cda123d3090a91001e0c6823b115a3d441238f670ea239741df8f37036e06d4238820f005a00bc73f8f5109d612d45278006848f063411d88ad1cba3d4473f81b7036a11c41df820f005a00bc35480bd0bda179c2818f3709d6240c77386dd0cfa480410783fb0802179c12382230e363c9c2338183108e11647b587990ff237b2481c4b517d922b61df80bd080e0fec33a922d0dba1d9c12582af248d1b6e36d8f35096a3d3a36dc4b9097e3cca003d1bd000d1a062008405039a15cc1dc43bf831a101c20086db115a393c481868105de39841608e4f1cb239142f684010bce10142818e55096213ac72d81cd0ae639941df8e4b07323612340c6db08e2476434049038db611c42f685e71206140c3404903915a393c72c86db031a101c20082ef1cc20b043a88e591c8a17b42f385031caa13ac6cc86d31b4922b60c68a4f0db611c42f685e7120639bc02c88ad0a062d7c0428885123a1c9c3408e82915b22b4481c6db08e225e4018818d149e17b42f385030d02240c2b78be686233ccc76f875106212f9e77c84b51de915be02c856f0e4d1a0605e8675080e06d41fd81b70d0125e60c68a4f0db602f433a84710bda101c0da83fb0bce06dc28189790d031b743b38717055e08343404b518f32211a4bcc0310d3611c40da81b717ce0834016804f195601640428887110a22248cf891d0a9a1c9c7aa8f3b1d6e13ac0648b511eee3d7c263897914c132ae77c8f011dea1d4427591bd01152f9e0188be71df23bd476a8bed8552465c85e4be7806201640428887110a474448e87271dd60aa479d46db8476063473f8e5d1ea23bf479b8be71ece0164093803109d612d40428887110a467c48e91dd0c5a21e436d4be780b2049c018872711ba497c04284b51e6d2f664b08ece8f0739bc7808ef70f063a325afc031006e39da485c90b160a2f6417e8bfa960b0be41808be092172f4c4858bec92ef46ec38a490b860e2f9a478c823108d22661fd85e72495223601a80311cd91b6e2898e9a8d03088c0164663893608341fd8401080a17ac34084a309723d147a186970dae092c130881b12163bdc79083b708ce198c7a64681893608341fd8401080a17ac7988f37095a1a5c36b824b1e6a098440d890b1dea3c7c1db84671e7e198e1c88459160914d672b84a11ca908ee11d82c3858639642598e54858712ec16143bd9ebe162479a43a189c64b9211dc681031a198c11d80bd0352293c1d08e3f1cfa39ec3b0889911e2120c7368669006a25dc443888924be467c2a689830d661a0c3428e83077a162c2898e770a6a14cc0a4847f0be6139436d8c0c8743063433183a10ebe46ba1d0c5ed0bce06dc0da83a10a0602f433e820d0d0211c4016888d0dba4922446c18d0476198c52783a1111a1d840db81b5041a11c401685ed0bce) (q (ReplayFast.packedGroup 6 0x2f2358c4a9159d198e16187551e6513b67888f550e4e3be223dc45b11ca246218ac1b1062306cc0fe424980de145a11dc1090291087677f8ed11e8e3ca47a9869509524b320c6c04f000a101c1fd8e51031a391c03a807300e2395c7278e4b0476092415a821d04c2394c14188d923e60c543688310862b394412483fb080e0ad418a421d800a39440c68e4700e608ec1fd840704920ad40278e5f1c8a01d472b8e4f00e2392c726826d043a2324466891d23e60ae41cc8e65103a0c4418ace451cbe0a4c2f685e71cb2141c3ad84ed1ad50c467228e5f052617b41fd85e70e860c5472c8507109213b46b6885d1add0926728824906221d3c73043118dba08ec34b82490e8619d4002818d1c8e01c472580731c9e01d472b801f0042101c1fd85e70622098415787150456126c41e81831cc90c460388e4b00e6393c03a8e571ca60e3c14188dd0d161a54029891f091a126c2ba82531cb5092611d8005031a391c03a8e5700e6393c34a80711c963914728804f00a6100420285eb06220a3c72682611ca60ed41c783ad0ece092472d859b0aea377a1d6ce4f1ca239841608912862308ec002818d1c8e01c472580731c9e01d472b8e51009e014c2f582a91cc21d9c1248e5b0b3615d40848c0c849308ec002825309360922154c2c1114e1c9a129c675003e008420285eb0d2e1d12124ce59000a063472380751cae39140278053127e395211dc005031a391c03a8e5700e6393c34a8e451ca2397472c8761094e24f472a418d9ca200140c68e5700f6393c15f840101e2101c1768e45009e0fec11d82b51cbe0a4c0a48bd2847708ec07885ed04921d9c28c4249831a395c0028493049208ec33a818d1cae1a6c728800500f6393c15f80791c961004078840705da391404e804f00a60fec36b82531ca6098440e83df055e39941cc8d4884a70afc725838f12c9092611d818d1cae3944002807b1c9e0afc03c8e4b080203c420382ed1c8a013c202828f1c9a098472983b5071e05245f2423b800a063472b8e5100f6393c722809d009e014c6e48e5c831b03c4123409384aa394a041c1b1036607fa027c083009e024c5278e44830306d40d88033111a241c73440938106013c09581271cb1020e027800500d2020c733812b1d2d020e08e81251cf5013e0028e71009e3a3c08f8f10809f01a491b8e50807b013c01e84a1096e3d0a027cf311e6e12ac79a403d9e8a127c7ad4005800a013c01e808304ae3d42041c005009e083c01e8f330cce39ec05e82a90dba17b42f38503031a101c0da83fb036e094c12482af0476000c85f91d112fa020c01684710c923d0438b84a10d0e1d0c495408380063c8c1fd81b1080a011c0498eb106fe31541ad8ced01722f5201ec5ed0bce0014027820f0a06063420381b507f606c40db81810256095c12482af007a11c40168093012a22b418884b301062eb2188cf371dce0a3c5ee403d86223cdc7738f4509d600f4147867323ae12748cb91dc862317b42f385eb0ec20bbc1888911127a24a4343887b20e22522188cf311dbe1a1c838866913490bbe25384b31e610606002804f041e39dc0c683fb036210040d9825704a6092473f8e751cda060404983ac8303010c33384b3036a06c40db802d08e239e43438dd112fa467c8e8847f043e00fc2a38351030239a2154c005009e06340da81b105de094c12482a9062239b473f8e831cee39d40218669096616244be919f23a211fc10f803f0a8e0d44734804703010c460c68005009e0bbc129824905520fec20382af0bda179c28185150256092410785ed036a06c40db81b308e200b40498095115a146408b82bb06222f74259847a855339ec7998f551ea23c8c00182a90d061d2c333874723a212dc250897d1e9e3d043588f8b0ffa3d62188cf371dbe3cec18888f320e114ce238851488f70a3c77342ef800a095c027423b9cf60a3c00140838a6639da027c005080e10040db81b30106013c17789a8809f020c23d83fb080e08ec157804f031a06dc0d989d1018e045c73c86630e6e04ac5f088890ec23d124e8c08302760012331c5ed0bce17ac73c828f1291020e1fd840704760abc027818d017a198c0418aa724a225144c0907111a2402c488925693033a6c15f8efc928b3b5415f8e8a8107198c200840705da0fec11d82af0362020c54c8a51018247645684083809e0634331812b0802101c176847b07f608ec1578005017a17b40da85e7036e140c4a28083005a26044e8828f1dbe12cc77349d181262f4a4c0c5ed12f12516027818d0cc604ac203847b07f608ec15780050bda06d40d885e7036e140c0418945005925e68f38518928b025444cc0931159198e20383fb04760abc027818d017a17b42f38e6f1cce14642818e770cc6479c49c8e7e8cc717b42f385031cee479c2598e7e88f717b4241851708f6120c1fd840704760abc0278005031a02f42f685e70cc61f2444485031132129c478c49d1e6d226609581b11132025409d88ad98022f2c0608bda913304ac0da81b7005a2264456828f012e270a456c12b036e06cc77387610276045c39b89e0913306d40db813b13a1222605e83fb080e08ec15792508cc739bc8ec8e770d2a12748578e8323ce376c73f447b848e195c1fd840704760abc05e86490bda179c2818717000a100423d85458e6e) (ReplayFast.packedGroup 6 0x3243e6821f1e423d2c7a18351104a19ec04587bf0e2e497c3bf874313063d34342892a8e8b0124787805b0d0e1d141718085110e497c8cf91d113061d6c3c192630d661d0c16f478389c63c448dc8f0c8eb7012414482ad0ffe3b623a2c05b05c6046402481b1036e1d1407380e509c63c4414482ad1e1a46e476c89290eab21ec3ff474582321a1c0d8804d1db21d1478692630d0e26823a2c0eb051236343ff46d9851203b2358cf0f241a0b8e01b8f0c854b00bc90640fda45a0014152807301fa013c35882e31e8a39fc77e803113290b8e07e82a50d620014029804f05c6237492f8b5f01090b8e07e82a50d62013c171868716be4832171c0fd054a1ac402486dd000a01c40398053003e008402785ed0bce17ac7878e791dee3b2c7a082e324ee1d844a48f4d0cfa1a7c36c865e8d631ac47a884af1e811b667a28e791dee3b2c7a0803109820214442925f123a260c93b86b71e9a20043bf8f4a8ccb0fec2f3855f8306100442942d98cce4772152c0fd2071099e74582d91dd503f6002807d00f603f4138425d8d1e1c9c11c82cb1d1d093e77e8f010b123bd207ec07d000a01ec13a807500f2014c027855f049e03f474d84c11d2d03f607e84c11d9a39ec77c8031013a0a9207ece7f1d9e3bf44c08031013a03f2127c07500f201ec029824f1cfe3b3c74d8efd1302099a127c01100a601ec03c8075030217b4127851883033a5c7668e7b1df20604018809d057e0972127c01f00921b7433e80210d42197c03a807900f6014c3b0824f1d1a3a24733868900620214442925f123a260c93b86b31d4619943bf8ea0849f01ec02980110302221c442919f123a1b6473789111de90606042824f0301157e00280751d1e3c547388f110982093c443919f12223c32283c7831de1121e0a2850286d70dac7a8408f811e0f4e0a08004827b04d409e800486d723c47a2434f82f60e1a16fc3fb0bce1c6438b867b108d0b6e0da81b70cae196401641d98bda0762124c5ed000a0766034824883af075c0ec8870809301247a942a5857e03f607e855e84cf00c4127809d04bb03f44424089857e0e3c04491fd046909660218245a18624a443d91d6843b101c1fd81b1036e039c075804d0561050e24390c2817b06d40db820f00f600b2024c0bd1dd23ce433980430bce17b428082451d3a012474083fb036206dc10e81190286397c25a8055010a09444438289233e4744076847f043e012c2a383511d6a074431e80c91e523d747b7882510921c720a1c40707f606c40db804502860ac4076421d8bce17b42808f39048a3a7405e8ee900923a0410e92150512011472f8123096a0154128c673008647dc8eb424584a2012474082451e2e04e412c80731dfe3d1c1228f1700923a0409c825900d2397c25480711da206c40d9896324da3ca212cc5ed036e06cc08b82df0a2909460248e81048a3c5c09c821d036e06cc03a8317022d091605e80491d02101c1fd82f7056204dc10ec5ed0362179c28080ea817b012474085ed036a179c0db820d009a02f477f821d048a00b479c850108e248547a3811904a204d472f8037132909460248e81036e01342f681b5048a083401684710a2d091612285ed0a2e0124740804d036206dc1288f1702720a94072425180d2397c05e8eff048a3d1c10e812d257d0916029821d017a3bfc0248e81009a17b40d885e7036e01bc03a80791cbe3a7476881231e72140401b80ed054a3c5c15f8939010a3d94442891d046a0e3c1308f28843b097410e806f1e8e129c1318f64843b0124740804d041a06d40db802d08e23ce424e8f46817b17b405e80730eb502f60248e81009a08342f681b5036e00b4238851700923a0402685e70bda140409b9214809302bc0248e9d04a2096410e8eff00e6091405e425984b209763aa8e5e843b094412c8e5f0252012474e80af04ce3d9410e825d0179087602c823100ea01c4130821c84cf096472f8129006201640428887233e244479c425184b2397c01881290092390c0d48ee904a23d94260866904ce3bfc02c9005010a0b8c1a7426780923a7405781b7036601cc05e82db06d509467748f3904b2397c0188129096a240c85e8f17125209443618eff00b2021212cc0491d3a02bc0348745017a0b7c16d8f6d1dfe3ce4439868f0e9212cc49e404984b2397c07885ed0bce02bc2838407036a0fec0db851708e201bc05e8f3909d60f4c13387fd005a012415b43d38bda096472f80f10a2e3ce4275811f0936132c7b2891107a624923fec5ed0bce02bc28382591cbe03c428b8f3909d601bc05e8471023e06d40d881b704ce00b43fe887384d23d923fec4b31131099e5a4826909663d9212cc0f10bda02bc12c8267000a1d6e03d851684cf09640188755048a093c7748887233e099a12cc755049e47f412c4755896a3ce212cc09d023e015477f87551da200c41278887110a467c07e82bf1e2e096492c8f6504ce09747744267a17a3ce212cc031071e3ca41338f6504b23ba43ae80388eab3bfc01880550eb6093c4438885233e1ff448e887307161d523fec62d128e3ce23adc4a9098212fc7a38f650ae63d723aac88523b606d40d982871e8e01e40ce463985961a3c48240fd8416262448e8239046a03f431c8187001d00e6260868900711d1e15f8bea8e8b06dc0d9806910ea))) (q (ReplayFast.packedGroup 6 0x63c12a83931e3d000603e80010586000479b84b51ea100060008f1502ca3bf40d48f45007200cc34a82a4807300040b28efd00b203f478a8f37006e01f402480330072021477388870cfa0ab40f3919f04ea0dd41bb8eb301923da20d4c00102ca3bf402c80fd1e2a3cdc01b8049036206dc0d4801100ea00cc01c8e9b010a3b9c4438885055a467c48e80ed12b2138c4af41a988e2000407e81b5036e06a4773820d009a00b20d4c7fd02cb000407e8f151e6e06cc0eb8471017a012c0268eb31dce19cc01981d102ca3c9c02b8bd882cb000407e8f151e6e075c23880bd009a3b9c339820900963acc01b8469009206c4042825103a2221c1448f27233e47448ee847f019242cc10f84e30a8e3da47ad835102ce0594075867b104a1efc32a87170eee144c0d48e9a83af3cdc01b8049036206dc7a2805b03ae3b9c156804d01da00cc27180b283af016c79b803900963acc019867300b600dc02481b3010a074444388851e4e467c8e891db08fe0324859821f0a8e3da47ad83510cf620943df877f1ed6201c5ec40399e6e19cc01b81b1036e00cc0428251110e0a248cf898d01d900ce0968f50800300cc00080371e6500060198f330066000401c81d700a601d4788824d1df1075e01c80330002075c77c80591e22144c126ce970242493c44741d78072199c01980011e22075c553824d00aa093c0908084849f221492f891d130624cc127424d9d1a3d5402c889a83af01f40638f5502321a0c3a58ef900b2198a01cc033000203f40eb824d023211c405e804d036200e44be919f23a20b6407582890ffe000a126c5131e2207960908e9683af03f40008471017a012c0198eb1000211c405e80fd009a430410780330092022c443919f23a20b6406480390dba144c78880031eae1ffc33d82890e2e1d0c0eb409f82ce308201ccf550b123c42019c00101fa00cc17080110096013401c82c9013e1d840f28513049a199c860858912561adc7758eb70d0a1fcc0e88f791e560e8c90e82bb05e6249449491f310f60c4c10f845723a90bce2c480c90f9a3ddc24083bc849b06cc76f8ead0cd23cec34186b312fa260c8e8925f007e02044e241e58ec20b24026804b08e201240f28edf1d5a3a4c3348055010a221c92f91d11306087c35983630d0a1a0c79e8f3f049a3cea0f2c76105920134025801703ca06cc494919f0d8625f4042892b00aa015c3428e891d460ecc92641e58ec246e427181e5110e022a0f2d0c123a2199c23f8547009224ac35b86850fe6075c7538ebb043e0d443c88eb90cf6487a0ebc6b70fe624ac342863b0b124744333847f0a8e1aa4238804901921f34179821f06a2075c02483fb0bce3d841de81e51ec50bce7758eef1dda093636e877f0cf648020ebd1d10a8e199c23486a908e201241fd81b10bce1ffc10f81d105120d440b3816501d6075c7958f2d1e5e079636e899c83af06c461581a91d46120475041a9836206cc60a84070802015483b80f905e6306204fc0fd000200cc17080110592013402581a9036206cc7208ed91e1a498c755820908d209347478055010a07944438f13233e47448dc847f043e163427284e70a960d841aa816702ca3b0c60a9077013e075a126c13703620932164c1b1023204b40918f0d1d1e09362898f190d061d24495897d233e47443c1875b01d500e61708011000200e408c812d0246031c7474039811603f4170804d0096005c0198001015e497c4c18755049a016401c424da4be260c443919f08e201247788ef5049e3aa43b086dd0d4203244958f030d0a19ec782877f0cbd00e6334888723a2087c3ff841524be260c442891d0352093401c89331c821d2413d859f05911d5676f8ed91daa199c3b086890d650b86019800108e203f40da81b7017a0b842718755101221c40428887110a467c48e878323723b7c77a820d111e00b403a8e9290e306d40db805300b200b41068ed49013000423880bd0ffb01f484e4755836206dc08c812d01ca1d6c8cb878285c3000423880bd006603f40d881b701da4854144811905c21ffc468925f010a016402a81371d190b8690a8119009206dc0d880ed055a0a2423880bd1db23b543b080590d120aa40428eeb110a497c48e8983111e24ac3a24033800211c407e807d009200bc01b8035006602f417047458a263a4a170cedf1d5a19f415681e706ea09d2000c0fd00921f2436e874505c20004017803700663cc43438f33025a1d848e98ead0cfa0ab40f391c106ea3cf478f929d10110b8603e8049036206dc17087fd10e2046407380e505b20a2415689290eaa002a438c7fd245e3d0216cc4e305b23cca3fec2e1025a1ff4443808500a6016c409c05510e204dc74a47fd825a01242f681b10bce17ac0db919f23a247348dc84e301da0a2415687ff245e2522170c0490dba004402688730ffa138c06a82e1233e0b647988f331dbe04b43b0881290e70134008807d0bda179c2f5828901a60b848e887ff129248bc096800a85c321c4443892d010a04b41708f4090e306dc0d9805b00b2015477b8e9505d6045a3fec04d009606c40d980eb02321ff4443808500b6016402b8f311d5e3b8477b8ecb0cce07444b08f208ffb01248e887fd1d5a474c76f87430cd2087c38b83630cf63cf23fed1d1233e0124333847f0a8e48bc7578ee103a2) (q (ReplayFast.packedGroup 6 0x1c002804f001647640298021000201f42038401017a01e403a82ed02922d7c042888704c2016c7378e6b1cce022473a405b880a10041da81b300b63bd475f8e8d08d213ac04e89d717a21dec5fc405b8302016c76481431d11060678f8e91028713ac3a3405b880210141e0838f01120ed474984eb17f1002e02980211e8239ec05e807900ea00c477c8ecd03023a5c0448f22800f001c5af8007006a00dc76f8049000200cc0038037010e06c40db82ad0496039477a890d026e3a4a003c0070462120c0438049000219d436e876704ba1c4c38a84e305120ab406d800b0f86079402d812d1df2050c799405b80b609441df41e5836e06cc1758073022d02ce09681e48017016c03e800b1dbe04b4059425d806608c40248267090617b412e4267836206dc073871101c9093601092088463012400080050042007c1188697049a093e36e8664849b012400082310cea1b743b391d90e2508c602d804f010a22148ed891d010e0004118824d241a18b43468e830a92092c133424d8906141c553876a8463013c0028073132a48343468f0083af007c01086750dba1d9c34b865f03a31b5c2009042810f000402480871e1e074478881d705c6093c78c8275000a08c4126427585c600cc0438f0f03a217b4786824504bb04dc28b4245809206c40db80e701ca138c14482ad1db219cc122424f80920b8c7888033010e3c3c0e8805b036206dc3468285241a265c7388119024624b40728e8f233e474478682ad231e3b62118c699003e008433a86dd0ece197c3e986d683af3c4401980871e1e07440008f0d006e075c34c824d0e99075e11880011e1a00dc0438f0f03a217b412781d70a2a007c01080490cea0fec2f386dd0ece197c0c1877f0e261c5478d84e305120ab433782451db1075e00081d7049e206c1188f0d006e00cc0438f0f03a2016c2f6915104ba0214442891d23b622bc7788517010e3c3c0e8825d04ea3c6434686b084eb06dc0d982eb026e045a12ecf111e1e016c2f681b30232048c74792270a2a0aec175818f1de1093e04385ed0a2a021c787805b03a23c447868037049a093c78e8691046248340d9811902463a3c1759226849f3c7434881b503663bc441e8ec309de15c4245819d126a0e2c60382b8849b3c7412681231d1e01cc0388ef1107a3b0a126d2e11e3908c600081d71e1a00dc7888049010e3c3c0e8805b0cea17b420383fb0bce00140278e710a06008400f808524a613ac44388851e32467c48e86dd0d2e479c8ee865f055e19bc130824b1e363c24778877f24163c720ebc08700fa13420e8c4a91e21021e0438e9f1e19021e0e880751d1e11c401980bd1de2000402480871e26131c1298f1905c640fc788408783a210042388033017a01d400f8ef100b2000434d80490cea0b8c0438f0d110e22148cf891d2522097478d8f190dba197c3bf885283a311c401980bd1de201640da81b1036e001401682e3041a3c3476c86731d3e021c443919f23a2430c8eb805789c61b62019c0331e1a3a7c0088005009600cc755804d1db23c34017800103a23c3c11882551e1226140eb8f1300ae15cc7614231806607447878011000a00bc00080491de23c440458f19207e0534747408b8d360044045800483a3004400280490002074400342098576063a0ebc04124c22342019c0330022001402480010f92074634b808a831f1a5447e41658d2e385a03fc07f094612d47a0407f9e6212a479940338022001400080490bda1a6c019823100fe131c70b8519029b04dc063407f80b21a6c026804b005e005c00c80490cea1b6c03f814d1d4e3ac4096808504a2221c4428289233e2474861872709c6479c75b414d8db60164026802f00921fa44438885233e2474393814d025a059431e91dd1dca3d7c27182510512479a0b2c04d009219cc0458eea829b000c8e38f4e8117005c00c867507f6179c36e87670abe1c4c070871480ff1b6c02c80491d5a3b7c799812d0fd215bc4d188851e763cf448e86dd0cbe1dfc79f869310f21d12019c07f006600040088005009a012c024814d011604b412a8164811701240008011000a012c026803300fe0534017818f04aa074404588871116467c81b81d71e3e471c76e41d780220014025804d02ca17ac2f3856903ae3b7c2a783fb0802179c233862b08b218946f741d786b6116480341d19e6a3b94792867303a10106339804083532ec40b38ba8831f00cc0088005009a012c7538ead0ce600bc00080490bda06c40458887233e474486191d709c60a248f3803901d505967998eb100063c8c4c28f4e829b1a6c00885ed07f610140e68573098e385c12a851906fe1a0404d810d176e04b475880031eb23b3479180fd86b60e4c6dd407f8066000434d8011000a0134025802f009217b40d88ef51d523b543398ef9025a022c443919f23a242cc23f821f1df6059c2638e17179600e609b8518806700040088005009a012c019803900fe2f9a040c82704d901fe0008011000a0134025802f096a1b6c75880030ae609543398ecd1e4602044658040807312d477c8eb100fe12d424d88df0ae21b6c00181cd0ae619cc7ac8ecd029a0954791804107262324244818e80673bd4019812d1e6500ce008800500963ab4000849b005e1b6c46f8571039a15cc79f8ec900ae02040a688850912) (ReplayFast.packedGroup 6 0x12424d8e55098e3974333802f009639240268e4d010e398c33d8e511cb21d840d886dd24021c6c3bf87991cca1a143fb892b126e25f48e8821f02ce30b2040ce55098e39743338e511cb21d8424d8e4f0d1224e44958e4712f6247428980751c9e1a2424d8e51036a06cc730889b0582018c11b848f1c960e2c0d3405d800239440c6803308e201240da81b70102046404f8e5d00ba3934106804d04960ab4130802d1c9e058c72980531cc239643a8868f075901760008081031a04dc00080490066020404f8e5d1ca206342f68e4700ba058c28c405d8ae6392c02e80491caa010c33984710512034c8eb80bd1192393c48e89590e4e1a4c7308e6504a6073204fc2c3013d020604f8001009200cc04082c31cb902060c684710cea1a6c07e80bd0016074404086d681fb06340088165009601340e68e651c9a39242b98e4b0bda0fec2028519018e0954729868106fe0e4c1ad8c78813f00040c6803308e201241fd8405013e39742b98e4b027a01d409b81cd018e399405e82550496012c72986811c9a39241bf80fc827b17b409e81650a3104f67238e5108e217b420381b5080206dc05e8e4f05da0afc566802d04a6146204fc001031a396472a8e51006611c43558761013e02f409e8e4f026e24e4723409f8cce004404f897d0b121acc73086851246162c732413d800206342388049017a04f201bc18d009a09da019c037000200cc0c685351caa199c72b86871ca217b472c8dd112f6476c28a8517050e04dc0f28e4e813f47448cf8667036200bc025804d08fe3924726809f043d04f60e88270811f0bbc7a084a11e6500ce01980011cba00de01b85ed030202163948004806f00cc2f6849b010a00dc0c7808f1e2a3d140eb82091dfa145c2f6813d03ca1452104c1d7036e06cc033890d1d3604f4104811683af01b40348efd121a3a6a0c7c011008a0012047c18f011e075a0e8c1b1036e07420ebc049036206dc12481d1855a03920c7c249093617b40a08089028606060348516829b3cc477a890d1d25050e0d881b701ce138c07282890bda06d42f385eb0366050c016814d0cce09644a480030d0e37443b0897b13ca016c913899b214e14520a6c5ed03663cc47998edf0d0e1d8433486b313ca25ec03f899b244e3bd41758514828706cc1079039244e0aec062866904b2032679880b31de903162f685e70bd6252476a80b380ce063a044ced91e1a010c122408781920d8c3ca4085806e02140488004810b01240228141001500de2698033809217b401987670a2900ce0008037099a395472b8e510936012433a80851c9e00cc36e9039010e098472680431336232449080570742430a043c69700921b7400084cd1caa39640c6849b036206dc0448087055a013409b80e48113063433a826d041a0ab402681e70e2a02248f74085800200dc2668e551cb2063424d80490cea17b41258255010a021c28a877f0dba4804044ce531ca20fec20084670ec6116459c40879ca6393402186730bda06d41fd84050bd60e0473190bb11a2402c23f80c90a8e0314724408584aa13340008e651cb21b547298e5107f6100423387630ff211647014037809219d42008037010a1a7436b881b10a5021601b80490cea1f2434b81d702c61b5c00282ad104e1ca4136407f9e660494749405b800604947454057808619cc8eb403780921d9c3e440339cae39647308e551c9e1274857400b836206dc07280078e12039a000c00700fe000402485ed0016001403a803181121462005c471006602f400580750299002e00380490002100400580890db60734429400b8bda1462003c5ed0062145401880070002002c01b824b1dc2021c0198f311e8204b402b8053102500de043800700623d04096800b00660124000867507f606c420081b71dee016402d820d055a3cc413080ed006e3c842718085110e22148cf891d23ba1c9c905866f1e923d347a586dd0ece1a5c3bf876308b2197c2338b3880b700c40038ef700b2021c7a0812d001600cc7708f3100af00d40428887233e06c40db825100ae430a018c00b006611c405e8143029a11c401980bd0062016402a8e8c806310042388033017a101c1768087016606dc0da8143005a083416d91510016000402480310ece016c7498ef51e660afc3b18ade80b708342388033017a021c01b8085110e22148cf891d00b6060427190c323ba25141e74181806611c405e80010092083402d8037010a221448e869b010e19d403e81b1036e03b43898289045609442478945047208d436a869307161fc4777405b836206dc76a805b00ae09420a1c00b000201242388033017a021c0d881b700a601e403a80b301122a9c01882ad04c203b42718143006e02144438885233e24744c391dd09da18b411c8f010c5e1d8c39241439d923bd479d8f1f0d1e4b32044c01f0d3611c433a86dd0ece197c24981d0806302cc04480311e6613b401b924e811306c40db8eeb1e7600d412880850512221c076919f218900c60d881b70ea200c414480ed09c6016c393896711b1016e76a8ef5006a4b9c861403185523b541288ef48017012400085ed000a476401880750016480c4bc4031810e001c002804f23b2014c00f80210092000433a8e7900620214442891d207201cc77b87271e921b743b38697049e1c4a005c033010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21522b4d1831185141e2838d5c88ff044423f455f8da20cac110826e8a9f1484710454d867a24222a5c44303bd0e7e6fe88591bfd0b3616683f1073d099e07b844304cd15268d2853591ca22da299cd8901ee34c2298c0f112d1141e1288d0089df489c008922487a702f41e944eda1da20ec87844e788a21396399885489ab23a445843b982da05cc016437588a20d14367904324761f741ba80b10e561cbc06383b707720934900802b033d122e66c83c7192512268bd865e890303dc69f447f821e00b2039c8d5112a01cc4b4444d85fe0c2c6d743d390c2335a03bc3b1112a01dc0a5404b809618c21e7c73907590efe43083ac877b333c0c58c4286930d243c443b395622ad432f43ad97122e3432f43a38dda35a21d0c453022a47121c6c4df0dcd0dde1a3802c86eb1eb4415436b888644821b4c2cd072a076a1b0c61703a50a163f68284862710ec1894359844209c218ec6cf0eed0c4e21c8d8885e70d2420442ef9a1a020470c42eb9b6203dc6a042e98c8e190c3f842e388e614ca161c42905850b868b5845a85b7008c0d142d980d225a2164c0a9045d0b0e158836908110aa642e88611c6d0a9622a8856850f05d40e942858fce197a13ac0bd0409092e378824a84cf18840ef425d8e6a0c743b842598316095631081dc84a717a428042518c0a47b2127c7d70fc2197a125c0bb0539092639687310cbd091e2218772848714b4121405f80be18e2065c61d0195091617f8b04811f023c1b5424186623dca11fc4291f6108de0219164835f017c4ac414f835e053a0e7c317039d08d620d81b6818b10b406240b3883e02ca118c609133d08ae02190c28413019c3b541e5883a438a0ecc42722b5075e30c91ca80f701ec47a41d1889642444cc8852839f114c39f8241231106de301921a834f180c498921a833708fc915418f881e0c1422d418d8bfe47b2040c603010106063e184db0e7a01e42f78593038d05963528591038d058e39a80ee829b066c4aa41438c1218aa09ec57f03b904c60ef8359026103f628c85e50c55034e18488a2819716948bc40c9889a1ef2063c45510a503163d48844817b1ccc07740b38c0a06fa04fc73d01271f6442740918a4e04ba046c0732439022e2258c9a80ff01fc28c40898e224212043c7390cbd02163118204810302e40df407fa44e01d428a406188a61cd4428405b8fb20ba2029c45501de214c39782e8806f0fc421c803108b500ce21c82f904f6116c1e88031871a0b32017c67b039d002e30784db2041000602485ed080e06d420081b7000200cc0058e511cb600bc7238e59006e014c72b84711caa12c402d8e4f05da0afc030807f159a00c4016407f8002002c01780531cae11c401b8049036a06dc0308081041a01fa040c0010066002c0298e57006e0124200802f080e016c1768e511c8e393c15f80610102135413640819caa11c472d81b50bce17ac0db8e490ad2153c56a807f892600b2030c5ed0116146202dc0330002002c72d8e59006e06340298e571caa12c423880bd0496012c7268e49130a024a029c02f048d00de00580011cb200bc72380331cb6394472e8761097a00dc72b80610d0e265c4d38e54806f00cc000800b1cb6396472e84bd1ca200bc7238471006e02f472789391ca900de72d8e591cba12f47288761031a179c2f580110096395426b8e490ad224e401b854f1c9e383449b86850d063994730873707464872017c001001600bc03a8e570066396c0388e4b0aea01cc72786950bd6166c0298e510bce396425290af22ee20f473089350d16399460389830d3e0ae4141838b1ca6490c3158e630c4a21b44018e0f1cba1b54716402f806600040058e5b031a06cc02d9227057639640178e4f018e395c25280b2805f016c0f2800b000239840198e5b1ca206342f681b11cb214543a88471017a00bc025804d1caa392472684b10a9e19cc8b2847f05122494075854d09c61894298405b8002002c09b818c807b00f47a18f4109623cc201ec03d1e6a1294799403d893e12747a7400b801602341e9400b831e06d40db8087000a002c107802d08e2095c01e400b831e06dc0d88087000a03941448049242a138c0e88081093606cc0059227018e0aec062803f0191002e0438005031e01240e880810936485404481b70362039414484e3080e06d420082ed00b6002c4a289c7139200b2005c081093601240c78087000a074490a84e3036e06c407282890112016c00581b5010a00fc23884cb1e6e3ccc016876113c1016e03f803f00b5021e0488080810b06dc0d880e505124854271804903a2022401f814c8103063c0ec8098807b485402481b70362039414484e303a2002c019803d0112050c7738f37007f19cc12c4033807e00cc03784c90109017606d8712807f00cc2388001009206c40c68e5100ba126c2638e591cba39543b08667010202f4017804b009a392472680871cc619ec01f809f12fa16243598e610d0a1b74900877f1cc9027e8cf91d12372015c271828901d500fe024800100ba126c0198e55098e39743338471010202f4017818d009639240268e4d010e398c33d807b041e394472c8761036a032c06a809f1cc21a0c2c4893712fa151c8e8803f043e394c1a888250f7e19543bb82de813f00040c6803308e2017404080bd01aa06d403d820f0196) (ReplayFast.packedGroup 6 0x6c00880e88e8f009c00c80e48d771aec24884d28917122c651473f8de2387a358c43908b5003e8d5800e88f3195432687f0879f43b485182951f9d0e7e2108772872f10b485842a985520e7c70042dd88f235e2091c6b119e202e46b440a981520b72007c119079e10b400783970362081422a811fa30e1d1a08dc11f0e7e046c0918fd28e8f18640d890b70ef61b74077400f87c2003a392c615210a1be43bd46b1816e3fd22a6cca310ba33621e9c4db0e6614621e7ccdb079e0e5c1e981eb19450fc63698776879f336c0078119040a0f8c08c820508ba1d1a1cbc00f02320f8410342778a8217ba0c3c39706bd033e36a8098801f003c21581b1019e186485b827708aa03bc8c386dd0ef5033e66d818707e2153435486b1019e061c1f8854d02320cec1e786a88d1f0dfc33f83828a9b061c347444f889e0eda23cc0bb1c450fc60c38ca284ef1aa40c3c00f085606c40c3861903ae112c8c3917b0ff9061e66d8c71100e1f24007842b0896119c17b818703d6310c66b80f70e49061e66d800f0f9210ac22581b1230e112c51a87f702d9041630086eb0f9d028646283d0810717543e7406d84de09dc03691b2801f003c614405588ce11240ff400f801e1534216808322a6211442386e90c2a1ffa007c0cf1aa220246d78309016e106c56e8ad90a9a10b4041835122a621144238da70dd217c430a818d1b4622c445b85270bc2239432080d309ee04cc27a829d053617740508055006a11e41f88215070a0e040af83451b12087c4648989001e04140c3814e90131534216808322a6211431886e918e21ffe403841b016e0bec13d87ff0fd314d414e47d78cfa462a392c443035a112c2108833083a09ec06e909111c21c7c2ba82d3042a23ac39283808a9b30a408c820719b6033c63888090fd210840418813016e09ec2a683450fad204e4368809019e204a438c07103391f5e20d8381070608540af87d690db21b435586b290db31c440484210106201c66d854d84f602dc20d80cf0fd206ac4198251116222dc4728297112208546f08381087e15323ebc7d70375204e4098d748107020c31d483da44e0044919479d8da21dba041c1190f3a020c210844b230e20f242bc6ef1fd520f651a87fc8f3b1acc404879d1a2e344c53281b3084211248c387f71a291e763ce8cda904f183c280479d8d6631c4404879d016e09ec06787e904a222dc472889119ad1e760678449036635e46ba80cf104e2ad421091870f3a204a413c7ad102721646bb48098d6611242724807819e316a06ec44311d2037416947ff8836063417747fd8eaa42423fbc7ad0f3b1e7404347e986060bec6ba47e18da21de23ebc535052d00c645f88c306be23b401847458e461d123e6c44b08cd1f2622584e48f7b19ec33b876e8db306ac45c44dd8e561372067c0cf0f7a18640d886d9085204643e486fb040a11548c3877a8f93033c85b87bc8e6f1a5c39b47bd8db218ea3cbc7c70f2b14dc09ec62102791d5639c87548f07075c103477b818e03bc34f807686fb10a41be82ad03a51dce22384668db310a419383e10232119c11083e1064e10a41fe83ff08921b623b5c019005605ea3b0c7a903ae07fa3adc85510a61ce414247558e7a47ba3a8c4290f661c34422474b883e02023a4c41f22e91a76248851a819f1a74067845d019e1d2422483ff07fa10a408c874a8e9b14fc3ea879d06910e3637b838d0cbd1d2e11086d88e93117c067d1ab019d1ace08c81fe85b312847d140cf8d66033c651406b80d60b62067c0cf19b60f8c3a3ccd910b2139466b4745936a1f3a003c007055d033e35980cf194511fe23f814a819f033c21484668e7f3e047d98129202d047e7c08f7d023e3e3239bc69910ad1cb68c8922705691c9619e835e8deb123c28a40cf8d66033c2328ca28db7120442c82ea8cc7004c08b4087813e021c42a417399b605b68468cd682a3136427b40cf864e1aa406786b3064e0cac66d8dfd10b2031c6ff87dd00e5033e19386a90d660c9c1958dfd19b621646ff8b2f166604640638221040e033c13988150d960e140e18662819f10a43558221018e1f6c067815112d1033e1108069019e198c332816d02e611fa06ec71f10a9033e06e80ce82a305441bbc06b0345033e21481c3019e0ddc1bf46d986fe42d48bf46c384ee09bc036921c8d6f09dc137806d21411ace22b869c848719cc02182428d630aa4355c7dd018d1aa608c82048d3b1a3c84446938e661dda2a7c54f1c210a1e30982868d231ccc91d468f823209d231dc119040d0aa6154863a8d1b233c3cb407388aa01ca0a8c34702a20dfa345c42d0c611a1e38380c48d0b02bc0dd44dd8dea1372341c7dd03491a0638f923a8cdf1ea40eb46698dde388a332c7ad044e0e12331c0ef018e016c14086dd22e5014e077872b00a50a9638390b680ef45ec0c1407380e601dc152463d8172458a31dce3b10ce38e231cc7c5247913a627485548c631c14842462f882202022f5c73300fd17a66ce80f71a6d167e36a88308b27148423b84f48b23178448c845a8b1b084c1bb43a18e820e822c4c3fd06fd15fe214822d0f5a0e021b4c1ad22d223a41b48908879f115443082a901de031c82180770d3e0f3c11386cb04dd15d6376827b053112062408dae86c3038c1b04573845a1eb41c2456f88a2)) (q (ReplayFast.packedGroup 6 0x19d40f3850519ae19a4405885905b9079e0e5850109dd04a60448425089604640d88933064e24d41ed909101520ea405884090f0e1444289869f025224940d885cd0c2606440e987fd244d04a608c89330a221ce417780890ba2198c13987d70252197c00c81e68253046433f822922321b942a78fef100a20440948fae810738dc6ea8d771a8236c471d844301051b960e585012449153e282854f0fee04a47cc88011f2d198e03486630131007608c8933003a02241028533884a23d20abc1570811007600e816d823224cc1024153925621c200ec327063e1a0c3729091003a00ac0118119011206c4499842508960f9c007893505ea06848c3873910a62254117805b08121b2c66b815b02a605b429983bd0eba074c30c861718861c6433480f71f86354405d8da28ebb005401181b1131505b60d08939126e1d740b68d5c8dcb112c4298119011206c44998425064e0c7c22583e7001e1a0c49a82f5230e1f4c48c840904f2335c84886e5045e006c0138895010e1b2c49b8c4301ee31c249bc71f034224e41b5875d926e1d741de8ffe86d734c46ee8d8906d6099a49cd0270eba408a49bd00f071e400249ac44b1256424442980a924410f2e011834b079519961f28664926702240f59089023f11540d88433023d0eae22a86ab05ea068a0abc3ab02ad24ae011801d022d204e8bd91e08db71b6c409424d849a009c08b49258a26133a490c70d123f1e9442247258366461c392415782ae24663c3816a92270cfc43cc44110f1070620b85ff038124460d581ad19cd159e308856686c310bc1b0490d81ee04c2483c78d1b9d23ae3f1819e87bb109c22283dc91ab0cfc1aa48ad884e229a1b3c40d06cd19a61d186691af12266155833a90e71f5429f85988ef7184c81042bd857a0e6a2bac6a523c1105613d841506bd0d5e20c87ce80db190c33e806c85a7149c874425b8b86464a041c6ed04f6107441981ad04b60b4c47588ef11c626c4462857503be0d5c041473f8746388c6bc86ef1c710e8e39f86eb07451cfe39f8d748d6710c45a845b787860b82226c43108110e761ef83b686cb11344568d9286ab105c439888485df009400f8116824711540d991870ef62122064c7db1131022631d91ab023207fc35980c91852003c641842308960c9c23383c10a0e01cc44589070c2202240078119082e0bbc09188b50b6e0d941ce8db11b12369c19f835486cb105c211844b064e119c1e085071116241c30880c701121c1c46a884504fe1e2c3bf83650f7e085436382b3113609c21cec9070c22108c193812301120bbc22584670782141c4458c9319b20e7466b49078846112c0d9918722aa1dee37d877a873b0cfc21f8417018e1f1445888b7116a15dc2f085b7073a0d9c0c2878b0f2225a442380f10c22386405c80908d671acc06448898f2238aa359c8890d65240e05782ae91fb10fc4b5436586ca0cfc64948d5a1221cac063872f0846112c0d99187064e102447e88d50e06240a482c15f0ad92226211832711ea2222481c0c70f0e0742444c88919b523f68c38409056223543c382250cbd23d6225888a910f105c4429195110d23c619f8364819f033c13648dd8d961c4a46ac65b005605aa467c023002a039a466c4d90bdd1016202921281230c0c04842ef882e221417748cba3a2475a45cc8b3110922be2188088915b11341818dfc87bb0f7423348a78c224912439c16710e5226e02280e6913316f4942488f8e0a210a146c28d12111ade02d81618c2a1ada064d1ab0191053e0b0814e91170f9c23346d9884e211a35bc70b0f4a210a298c615210a211c37c870b20d5141e22284ed87b6119a064c0c90d650d563c8836685cb1854382899e853b1e9c42140c98c76316c05e80c88247059c66340c998e2003c0648427036611248c3872502460a7427683c1082a031c3e280ef0e3e0bec13d83551a260b941ed910d1a02238419f843f11d215dc298839c86ab09ec17d800f084e048c14e841506a90a7667d8dd31b020a746e5841b036f443429a81b689db31c40648c2904f61054224842708ce0bdc0d991870e4a048c1aaccd7197a1bbc3f481b685cb1ba437790851a150a7637486ef210a372a0f1c355052d066e48a818e81930324359416d84f63622064c0c90c7502a617280a88193336c283819b1852316c44580c902da0cd46388251116e239405b841d001e078c3638c8304f6094445b88e5083a02dc17d829d0dd20a5c0078119018e1f9c3dd84ed06ba0d6c7eb88a120b114c60c2853105a5032622480c883c70bec13d888f0539066e355850681930c7c23383f707f2066c0f180c88a0f316c8d5800f0a0e360467d82fb04f602dc12888b711ca224405e8dd28a0f22248d5888b0db210746c48d010a0e0bec13d80b7116e2394448829d052e378437482150da20cd435b87708db330a419f91ab0db231c2447c6e90ef1223666c83c51925222e1f38889817a05b21f7c67b12ed0d361a682d58f36484a168c2d507de0b42443c16722b1221620b85ff02ce06f212cc44104b121e60c58621073a3fe40ee46d984f61074128843f10661b6243ac6770f7521ce8ca836690db1eac32f47458c0a107c3a280b2902736cc07b8d429013009400b80e6900f1f4411a4299881e0a623ffc40f05391ff603484d28fef3f644068fda8ee7) (q (ReplayFast.packedGroup 6 0x103419f845b02a62452449c42d0c1642c2336c4db206900ee01d828f14aa224c336862d11a242fa449c1af14aa224c46c430f80ce0b043938927061d223688a849f222122260c586210fa10fde307850882070fd41fb810300f60ed2295c52b180a1474604452b8a561494705487d88421d4c23345298a5214bc600487187fe119a436c1450a091f463a487d103b92046382824c901f136c0d9829d01de031c38586f90e7a204a35bc24d018e1be435b480d884e18c2405c73d0a29200e38587b110950dd61ec83748abf0f942af47fd88622482203c40700021ba41fd82b4806723bc01941a78836069a3fbd27f09a6174a3cdcf9f09663eb22a5c41b037d049600d801101d9048607b854a823b046c090811d024a3dfa096c12d02563dea3aec01b002203921c6c65f05020e323a9c3fd07ea0e0239fc023002a03a2158c20d05611b9630c884a850f10ac1434347868e2eda0b8c53d02e11b6e25d91288d5317e4451466b882206fa158c211056119a62fa85f31bcd198637480008c8f327c2d28ca08b6733342d28cd48a031854280458d8c8e3b8a1c1c42b0b1a0e0c1c0820d0771153e106854e868f16cc5e140d581aa00b20b8c34702e117a6321866a8ac315844ba4577814e15522a7c20f04d913b6208840f082633ca246c8bd03b9120624085ad0b623312244c345136d120666985a519950fbe2f28514877b187c0ef43a981ae08121d1cc9f0b62329a1cdc2ff060a312a1c4c61d0af50b6e00d82da86d7178c3c44365910a0d5e3e8825882a7110c0d6815286ab1e6c43642dd8cb619243df42c588aa1c9214ec6112106210c42485d707ea1cf442a424d8c220a720f3c09f03ce1be484141e78a621adc0dbc3f510a505ce06086ef036d05be231846120e9055e0d981570295023633d8716811318442eb8846810746ac094833303de07d40418c8308960f042338423084e244466b808d188631c42218c9319b6316c19f827b05fa05bc6144083990604a40f783330896214c848873d0e7246ac66b81e7010605cc2138c2919260cfc5188a3519b2060c308816d198d020e19987c508960f9c17a838911ea00d4211907501120bf46ae80831a3d079e66b8507084e336c341908c82df105c41986050dda242489b89af06ba0d5a0b6c79106a9054e8b485771212076c162839a8253002c5df401d83620072046c68302e502266c08d291b12244c6d44083867e21e46b8400b80160bdc04481b123560d948488425089614cc39c873d230e214c66c801d19ae0c0c42c8db280c71094276400b92661aa4225800b10a500d61de8c928017022421281b10896461c848869f0e72002c00ec61900ed002e499801d23561b6c499801d0252022421285070896119c1f091ab19b2424439c869f0e3e020c14483c1036204640f3816d0ae21f94005816f203e24ac046851302a608a40b590d1220641fc33082250812018c34a90ad23f212347c7892d006a232a005d09101121094225812908ce00740d88613001614e48108511203e405c1268801203609ac08d81c30ad9093671b85271c4105b63e28933011206c43f88787081209e41b5816d1baa35044898e2c83cf06c43bf81e70e3a21d416e85390a8e184c2f7850d0a22406c80a90132006128411b40838112109422581b1230e020c30c81d7216e1dfc33d83a2810704a42258089084a119c1f08507003a020a0b6ccd710b209346f14083889602242128467126606c408c91ab126a424438f808302da1c740b786db203d05b68d58933011206c436d869f02da407c4008803203640649478ffd075240741edc67523150ea641d873f1bc6002c1de416da4860fbc005873f203904a60b681290896214c04481b10c3242dc0eb867b0866112c8c3877f074745ec0e84129803a0aa409482eb8896214a094d1ab02510b7633f87ba849b375c717915d1a85079e3bf87bb0c86490a0b7c16f1112375a0b7c78f120d04a64998119040a119404484250362112c8c3832702520074499800f02de424438f869f01060e8c12680b10fca079c366923105d6162c39c88bb0911079e0f385bb0e3a0b744468cd710b2375a16ed027100240aa126c01d12661c7c04183a301120934366923105d61a7c39c81b1230e173426386130a2e45ec16e43a392661b6a126c9330e3e020c04481b103ce1734309917b0d3e461c39c824d10260b7632f84e10f0e22aa126c08903ce173430981b1049a2014407904b07de47ec43e867f209217bc7fd900909b60d6c3348dd2849b409c400902b07de47ec81485ef0ea6136c1d18e3882df0224212844b001e0c9c094801d126604641d490910e3e1a7c04182dd02de09344c886db05d505be0d885870ba6184c2f786e309c208bc204891902de1d740e942dd8fe2363c16e43a9801e24cc05885d121221c7c04182dd13220bac24085e90a5a47a488b880522990bae17588051022411a175d025100640aa16ec5d1049b24cc36d81e783ce409c406902483cf2044822408385d6020a094c9330232081408c8933125603c400e808903621094225832721221c7c39c869f015210243c3822902d6079c00786cd0252020a0b5c3db07c205aa0f3c11912664244288869f0e3e0c9c044842501e200740d8800f126a020c05881e7025108a6177824d0cbd079e0078933011204642e886d71322) (ReplayFast.packedGroup 6 0x235c355806711ae115401580210346052c311810b040e09a429548d780ce235c451ca3b10d62862295c52b10be228a32dc4210cb5235e4ff82eb0f8a019c341844b05ea28ec5178a1304b2062c4609199019628a445688bd90be291a451c86b16892236220887d83161e5243cd17b08020fec4298817108d14ae5d08863167114a629585230a5112be2578f9c90eb00048bd484188aa0bd23fcd16904b11f0636980988e4f22f4313465b87c6119a316ca3b10ca2902050cec5014116264328ac08ad7110c486456790ca27aa27fcae710ca2b8a275c58908cd12b638290b6895710c43838844894b45f422d44a187ea139224fc8851fe615621eec0d9050d0f360bc856a8717112c17a435d8866074a18cc3d512850c3e30a8396861b18442b642c194c209ca15fc33f078a1f1c43c4269836218648bd426387ca08841c2423d8a5e276a08bc471004211cc01391ab23c500ee01d80678e660b8a01dc23d00ce195c32484710042006423980270076134428b80f1028618ac2f8860b0c1a1c4c07391ab022e07cc36a826904c60acc15f8ba113e22dc453a8ac50a4e034a15fc2bf167221745cd42bf90b2218459f423996962d3c32b864916aa1c4c375804922f500ee01d823d13aa2d3c0a18b4b0a4e195c3248019004e18ac305860d16aa1c4c52d80e7047108f601d847108e6145c12b81fb0276134411e8b4e8577182c141c47308ea018a12bc60b0c5508f65aa8861164508e637580b91fd508260d8860d22f506be18c918480cf11c4267803b143d018e0d985ee80af1f04418404180822d943788aba80831bac3768aaa807b440485282951fa100ee01d8471007a010424f84b7096244ea01ec03d007612b424d80210032015c24f84b104c623ec339809908e209a487e825721b6046409d81412062018c7f24057895a126c01080190132019c2388057095a09a487a825721aa04ec0a0902d12023f7a033c47100ae12b413490f504ae435413188fb007a126c3168933023211c409d8141205a3f7c031c2bf051e23cc85f4057807612b4252825721ae1a5401d84a5095a09a487b825721ae098c47d849b0042006404c803d095a046409d8141205e3f8415f81af051e249c186403d807612b4238803d093e12dc258913b04d209ac87e8459222900f601d84ad008211c4134826b007a116487a84a521ed01062388041224e12f4891404189561294895403d88e22234252910e807712b401d84a104d209ac49f894508b200ec25080570da20104256826b128a098c47d8269127e11c401e8063167e2014899820900ce2104218912f05222a8a104cb3f0c92196c5a287b910b62ccc303917a80cf018c02b8041225212b423886311652148428e89cf12222cca031c4ad00761284134825704d6251402080570da2436413188fb127e196c0338063100a44cc3e68427084221d2033c4ad0076128412b804121b209ac4a2849b0056008400c838b071e422c04c81ef0339018e15c8b1911b61114283903700c6108c21383cd14de2b045d3835d05220a3c3a24057807612b4250825700824364033912904d6251413188fb04d224fc24d86510c921b5c02b8763167208e440a91352416468c1044239a26621f41ae8afa84132ce4015801907221fe4589835106b6111482f806302f1015e256803b094209ac4a2826908b224fa020c03b095a1284135894504c623ec134893f09361944324849d0506452411e86d708b2095c86f80430ce609a432b86490056006415d805705120bf438a82090ace235c8e88041043e368483240578d2a019c451823900ad0aee59c82bb126e2aea15dc6570c920a2414787170e2a3fa427f842707ba211c58988150722453a11ec03b093a0a0c8a484ad0942095c86f869500ce098c47d80430ce609ac4a28269127e006432d80270e861b443b3893d08b20b04393830f047a235c144828f023247447f490bb043e03a48a683510e0a21d2141c03b095a128412b849d21be1a54033826b128a098c47d8269127e25042758239919240ec48e823905720a0c15d838b115642524a2d113093a445a4a0c29100ad13ae14888a2807712b4238803b21ba095c8a18945224900ee2389125128e42e425691390966450c13490ff1282050401d84eb1fcd23ce479830c928f11c489284ad04c6450c4a2c4b32271250600c849b00420264256493fa20a127487c48fb88e223ec00144a1927e44a42509146927f129c24e912c927b452c24e91308acf1e9c23a85669273185442344ad895a11c449c8f9f1f4a12747d4493988e224e425484b5224924e62389129094644e2256c4ad08e224e201dc14102763f9c01d903285b312ec16c493992723e6c2528f9c927312c424f8fa2895b12e4256493788460c9c47a4935924a1d2a499c02100320262496c32904420aca492c0b9118d248632084f0923311c4239810b0a2d244609d89aa921311c42398b6b0a462e6c3998514895b11c425f84ad2245241e41187ba828f051c0a08fe900060a3c882464d8c86193438b4237838623dc0758023051205ec2a382368ff311643fc83cc91df212485b860b04011b6630586d891b3467431348cb991a0f1c64d457588e215d20c4c4bb031122ae09d889691471a540d7916f00ad1ad64a0872304691a8e34b86a304e11a2634486b4912b20549184153887a)))) (q (q (ReplayFast.packedGroup 6 0x12747c448db84ae235e2e38a2491ab005c0128f750c6203a245eca4b01762972451c017004a0394457880891431b4435c488b83e228c21adc35b230d1e5e50583c314290e3e225840886b7005c01481b110f605e44458a0b0052007c0d98797033a083c1ad8ef31d8e0e6479789fb03161f6c515435b841e0834450835b1d7a0e3c76a48a19d520e3c752488b941e1e5e20081b3041e007c01482130f2d21ee00b8029042608341c0837f0f5e05ea43cc1b10866461a43ac20f042611441da480f947a282c3c78a428f2f0ed447583b68ed728dc3768a428eb70fd41da475594d602dc55e47478e4a2d0442d8b3a8e4b218c4348ba28dcf1f643e98325049917961e18912825b1bcc42a83f507fe21242f286e6824f0a14806411d8fd6213a08dc3c311a901e608d811d025a3e0c0938fb480e301c403c88ba8037006c00880e68def123c3e146b783160f143e3844122e11ace2d487968d2b20cc2fe83f28c5b10ec316468989f6214a333c7c50279197e3f587e5057516762ce86578bc618aa328c61f0241192605b87e90541191e247859a8c671f6c3cc852b109d18b68d58d8a811b186485b81d709fe02322eec5dd0af9175e21688468b13123c28b45318c16214c27d8854893f17fc0b3849e8a571cf439c82ba8a131a643c382ba87270e4c1c790d2872342041c8906e8313211c2f38853230e016a02cc66700b20624319868889ff10c435987fd10921bec15d44fb8d3e212436e818289d71b7435082ba894f229c12683f5208621443978324891b187c24686268913137c39c8518890f12243f8401980321ada23fc019101d0e0e00c8382871b00641c64089803202221dcc0190771079e00c81e6853b006414e435580320d5223ac0190a6111ce00c87548493006412440878032021a238c01908fd0fde00c875a80a70064029428580320a1202dc01900b500be00c802e877b006437b424f8032093a0e8c01903a10dbe00c920686db00649074325803247c218fc019242d0c6600c91ee85e300647fb42e38032484216fc0190bad0b7600c84fa830700640c142bb8032197a016c019005908de21084ea81ff010c0a08045046e138c01f91dd051224a4450887b01fd0a0e3ed884e84d30c94178423d882a245a06ac04500de18d2066c019019a035211cc647194508264a5893a81af035c15741918e0e1dd208bc4271115030e3688776811f129c2608f9a803300641714067817a07f2020c0f71f6900ee0b3905c805718643d3817f03a5009e21083188033019c2398019004e185428082830a061ba408b814510e9009e47d88a2803323ec00c8a35005608f44844021827e04dc00240198186008401d801908e6009c0478209032201044c980ec8323182c48083fb1091023e0478474818700ec01086570c921c5411c8879011e030c104852a8187008411c86570c921c5438b86e908e6030c51a89010002121c46d40c3804208e414186570c921c5c374808f0c46080c43a8473090d023e01086570c9211cc061808f03221ba438b917b0a0605140004191811e064451a802b004228d48ff83bc811f064451a802b0576023c0c88a350056030c010823904d21dac2f38427074e0b743a0844b0cae11c42398027045e102428b836f06da04fc27542398cae192446b8716832307ec061c269004200ec32b86490322030c0ec88db0e2d030e061826903fd030e11c8a35005600ec0108269011e0644213844b0cae19242388725018e1c5c3b585cd074e15c4058858f05ba052c84c83b120ce44f487083e10d2a030c88d4239807600841348191084e1ba48428a35005623cc11c86ef147508e62c48aba83231d1c45180418c52195c324871508e645ec284804900822e8456286ef16e1023e13480210076023c0c8861122aa22b40d986e900020bdc11c8a3506660c7c51d84ff10ca2b044f58a6f152603dc35442398076064430891550cae0b7c0fd88da811f09a4010803b0cae194432484710e2a18b43a383f7117a28d430385c70b8a08e48bd86d7011d0fde23983f68c5b008432b86490e2a18b430388a3917a28d2316c62d03f628d2316c021005611cc41383bd8cae192438b9155057500860108269841228d413488bc85770aec4868ba08577217c42d8b9a80430aec48c8741004228ec01d8a350056168c1de886514de2a4c2fc85678c3e189a1dec47308e2145c078802b12da45a443284ff1526110c1de452b8c5a28d223ac8a31469008615d803b08e2008423984750a2d0aee51d803b0a560aec0f981168577286443088670ace2e9c15d81168acf291c30588788a5728d4015862d147628d401585670e8228d401584ff147614ac51a802b0032009c181890d115e039c1938fd3017223ca486c85f10ca2e9a295ca35005614aa480c60b22f523ee01d88fb0c520a0a47dc47308e2145c010811708eb04dc314917b027e0012186c0db234d06462398475032215841864173883605ca295c86514dd00ee01d852b1469077e2b481de91e72d944328b6a91b7195c32484730e8e140c28288d78c2a1c52316c62d1672219459f462d90d621a45cd452b8056019c316423d90ca28ea015c0670056008446b8455050617c429583ab029607bc0f580f111b6185451d89c113f208f406989371409236e03388bd917a28ea11ec523047914ae46b845505ea) (q (ReplayFast.packedGroup 6 0x43e400490f4808719cc021821f1192234448e900b057208ac29390fc81ff083c106909f2196433c86689850ce614bc29390551462288407f91a6828f439487390a32192090c874410388b621a418940658c320d7202fc54f09361ae40028003142a28f4500805f00ca02764348a3080cb153c00b801f013204ec32986b90c961b5c1078029042607dc0f889f513f601940ce87ef08a20eda032ca3d00ca02741e387ef141d027621e81ab0fde103c1078a0f22da281c17c827b1e16432483a845b072a477a032c20f0776283c1c882f9140e1cd4134405f947a005c00f849b0132194c014865d1456017c0f8819f13f621d450787f1078e1f1c0c5908680bf28f451585af0436005c00f849b013204ec0a086530c961b5c10685d11462051c28e8a210a3622ec3b3899e800b0014067403d807a0d6c4e1830713c100f64e58b3506122a7a002c6b90da2153c001820f042204ec002839308a60bb2002c6b90a9e1b4436a837b003e0504002813b0232000c32c864b041e00f48648fcf21d2404404e805f21de040c38a87170c2a0e5c16080648207083487683cf0eae2ada032c6590c961c5438b81d70c2a06044b48200807b1ae42a786d10daa0dec09d80030cb2192c1078213007a1c5438b8615108e0e5c1fa878f073a1f8c08187c2807b1ae42a786d10daa0dec0a08003041e005c00f8029041a00940c9881b14020e643c78383070a03140bd85bd0a0a113c10d876b072241f401e80650af22c2a1ccc6b91036083c10984510739064e35c854f0da21b541bd81410006280435c86d1041a14140c9876b018a095c0eb878f0d5608020c9d10b215643ec88391090962064a1bdc13b0282000c32c864b041e08441068821102a0e643cb887b0f520dec1fa871505da14141c987c114021dac82b90ab21f6441c88484b113091f0610690eb079e439487484b115491e5e00182c1018e08023c7c797141d0e6609d81410006083c108801f0052084c0fb81e907320fd417683b7072606741c88a0e87331e3c015839901d900ae00b802900550e6600186590c961c5428283988f1f000c32c864b0f521c5428280ed07330e645978b4108c3217c59a43998ed60e645ce886317110e6618390fb220e442443588610962384a1c9c39315322b241838ade87270e4c54f8301156d0e4e17c82fd16690e462308393072241d21c9c39907264322230d0f307264202001c44b00050a4e1f380ce85231714315428f8ed62b0c55b86eb155103b65618ab110be2ada001c0170422007c10980250006109c43c840900020014374908501d9000e001828f0422007c10984610521000e500828f00060a4a3b5c76b173a1bbc5b6476b8de21bb45b042938422007c1098291881206c43c7800480071094210828f00061e3c14886b90da21daa148c64b0cba08343dd87550526203c14887c11f8d203e374820d0f820f3a149c20d052a0a4c85187c1907620145d147558eaa0a5414990ac8f1f005c012814101c91d567e682911fad0a3e47980030c96083c108865d04260834204846707ce09c41f08907101e083478d8eed05222802095c12b17462c043c88b7c82570a3c578878d15f9000e0009187000604aa147c78f0f262de2095c8f3084211840958a430eaa0a3c518475583f626f2147c6b9051e216c4f3428f8ca6192c04b84e50dad04ae52186b90da20b04518885f146d000e000918711e6000c23086b880071d542128421041a1f040958003051e28023e0c26b002e009408c80e50cb2192c00f8029041a02640bc849b0da6133438a8fe31f963f747f889851f811d563aa87c111e711842a747c188c219643258715002e046400f87c10d711d562128017004a046407284210c9619747ea846121da033c3dd8755100a442a46bc017003e00940d880e500091986108821308460ac43308408919b1c4421882b0889311242139186865f282c0b389f4800f108c00b8211041a009419780070561113e107801f0052084c0cf844f03451d6e38982b086b70c141858ab685831d6c4de835b078223cc160841311ae240421e88cd08b6218417f8a3722da281a466c9f50c1a06c448081ad0052197448b88fb0b8e17045128169145614dc31088cd0d2923ee4fa860d0c55235e50582c111e6115c3ad81b903fa23ec43088d7146d23ee17f830b140e058c51b42c18582290a479c35b07ce28521adc75b019e23cc231845f06b523ce1608a4311e628543ad88fb121221844f0490985ee228247dc2f705fe0c2c35c86d123562b7a479c8f311d62852479ca150eb626f450588f311f624064fd81ed13e923ee20c843d0d06283c1e1845b122a45a412c91b5145523ce50588d78d0645b446b843908762b1a46bc4190d06235c459891708b60f0c50748d78e96221451088d70285033e1078017003e083406786b8910f0cfc443475b83ee07ec3ad88db144923ae4308a3691b7181c2e3862a8eb70b045058a4313ea28543c9811b0d06283a160c20f003e00a4109860b04ae168c2e088db0582282c515853703ee07c44fa819f13f6127c1b2878b141e211c1ef875a8583095c2e48017003e026446d86530b82071c2e3802902fe282c50d88eb02ce27d42e48017003e02643058653041e083421981d703a6235441282c091d723ac4799063096a416a479c4a309524172475cf871f0a) (ReplayFast.packedGroup 6 0x278402083108a9f01044de422b8e8e08ac59745458c26080a1a5c7770dba1de20aec34b02b914262ff81670ab1140e29d866c89a322ec44b859a896740f431544a788661b920d1c6770cea210a008c0150022068a250c6e7094d0dce220837285b312cc16c42918c0e0a42227c2130a110f6e3b383da8893185440143eb8cee2252018c43f00610da621f83688067246c01942cd887e0b3201bc3eb006d0f2e0da83ca871b09241c6406d8cea01b2125c41d0495048e218812287ef11441fb44358cbe214a1e7c42708960e721ddc5390b76191a1cec68921210e663e282ea856f10c415b438f8422084c1c7437f938e0bfc18089e081af10bc06b405d8cb2192c108820d055e0174158437986f20dfc5a0885910be2cec1b88b2e86ff09ac430886b07ca0b045c943798cb2194c325865d173a2cd4431826b075a0dc61f282c086cf248c3e140978ca6192c35c854f012e1b5a1adc66100050d3e21e85b704b10c4e3c5811a862321ac43389df06c6279a177c3c3067e0d9a15bc70705610a3621882b6848f0f0c0d341c9926206fa0a8c0b9051901060a884310486046402081c9089608120e4c1510862090c0208119048d054608c8017004a054407288790392117c00141c9823201041028119002e00940a880e50392090a0a8c04102320bbc188815104850c460208119040a0bbe020811906260d3c22f824790f207fa0a8c433040d03fe30f82468087105c0404041808210cc07f81190c163dd40f690b703ae23540e98363041e005c014820d22da0bbc0a880430eda095c1c992a704e505463b4804281ff03fc0a8417b86f20fa20a8c04103f22852020c11911460e640a8835b02f62cd452c831100823f4c29391a7164901061cc817b14b20c440a88b350232228c1b88431115e0c5c5928ac90a4e090c53f82ef00810dc608c815102f646ac19d4311816e02e454f88af164905ee108842704260464451834f08be10242f681510c16140c1b841518232228c0a88335069d0546250839914b20464451817b05ca2c947ba8a9f046a22dc3208603073a0d8c305864b0cba212442386e90f7e0c44148862b163e1584290815082f70e6408c88a304260834216915302f60dfc50a8465069d05ee00b802902f50e760a388bc8303060458a83c315f90e6607f84570232019a1c9c017003e0264264851a81ff0d8c07f8a3c872303dc1c1c5270c7a18ba1bdca6710ce29aa01ec017004a0bdc1ad803d119a039a1b8c6590c960764193871686c7224c160435b8422083417b834f007a10c4157434f8422083421382af00050c4e0d98448851b194407b8568833b084c106842906fd06061e483c715d5051e05b80b915510276521809d10ba28f204eca4311d6128416080170052084c106887b013a18ac303817b070e206491e409d90f6005c0148213041a171c412834e805710a415b4005841e0834002819d03020c4c0fb809d07ca208c1388141005628c41468146805710cc015409d800628540c0831303ee027451e431386260d6c51e435d85f2116a1adc003033a1e2c00283e507be0d6c3d38a151416283c4fa811b14490d6e1898005000628f41f282c1086a090c100431380060d6c1898a14848706cc121435b828e0d6c22884e501fd0d6e1ad814706ba0674002800306c60dc43da89fb141e28ac512837383161aca1b8c7f307d10d6e0a3835d0fe6067400283c1000608041b883d706e60d8c47786e90002461c4338a0113ea28dc229863106b50dc6325865d05721efa1aec18103661fcc0ce80050006090c22a837310a60fa41d2810b8216052a0c0c181137906760c0835d033a222c4de419d833a21a40a3419d833a28f21b1c43d087229f21aec147033a060400283c1147a28044fd89bd087a21a442e88671462290c51b81f70c16223c8b689f506b72884503832f85f2069a176c43b034d0ae62dc9292833b000c50a8003000a0f94160819d0402075c518828d90c6290a0cec005033a083c00f8029041a0eac0638969103a071609d8270833b00141f282c10302000c4e5820713be075c43189ec8303000c50a8119000a010c00183e5058208140c08819018d06060e28119000a010c00183e50582081410383df11ae0f0415c8d5b04860724518828d017a060458788611635060632c864b0e2a000c08c803d041a10e419f845b122a06040ce428d90c62c020cec863158506060ce818106c63b6c76b8fc5051a42aa0e2c11911ae0014021800307ca0b041028207038a090a15cc119000a010c00183e505821e0a021c0050086051c15c800302320bb40fe8a3d06f2075c189c85d14850bb61b8811911ae090a15cca3d02320ae4021842d028e005c01282ed0c32074c074842d10ce18c451b42ed8232235c001824303f90ae65218a3d10ba051a135c26b1746219c5ce426b90ba21845cb426989a209ac267424388aa461a021c043000a000c1f4422b8e4a2e3c42e8b92843721a44358b968087010c0a3c0031429010e51e8147008506763aa910a83270cbc5124181a09e3ee414a9056828f02f407fc867146d017e0e484088087000c08c81fd08a221e4433885d09ca2e72004c453041e08442a240058006285402f80050a9e1ae4001820f041a28f450d80970da6133426589bd007a28dc0a3820d078e0f2407f8181008642a400490a48303))) (q (ReplayFast.packedGroup 6 0xc18f402b80060c62014c00305e1009600182de803f000c16e40178006060a004c0030575001e001802c800b322c62782f918c9000e0c98003000e00ac0028009056e0122004c0070456000e003802b000a084410680170006007c1578431001222841db4009842200ac002801f0012005c001820d055e10c4003820f004a09c409d8146804b1b441bc401f802e000c0048007026e051a001c02b041e083400183e7028209b200bc009000e00ac14982068013001c01580050422083421780d700120a4c121820480130024003801703d608aa00bc02b041a084400280d7000e064c102400980560834108800501ae001c02082b713be279c43289e0800f00ac0028211041a001c02082b708620abc004801703ee086a00bc02b000a001c466820d042210c4157880906c60adc04b801f05621ba40008213089a00241e08437015e2854147837b0c0610440e4400983f207ec45140078056001400b800903f2001a004c009058205e2004c02b000a005c106821122ce1c2401283e1041e157c0044025842200ac002917f041e0834012826d033a050447b40178056083c106801704da00a401e812a8053083c106802b002e09b40028029007e02741f0842900ba033a00bc02b000a00a400b803f80561964325842f01c61d6a00bc02b0052050400b809d019e00f622e835a805300ac0028211000645fc0954017807a00ac329864b041e083413786d7099a132c00b80030399005e01e86530c9600ac107820d04de1b5c24d8097000a1964108804b002e20243898562802f192c32e87bb0056001414480170052138c07183cd007d012e01e86530c9600ac1068097000a1964108865d22ce067438981c3013a033c0f9839f04521f0a01ec02b000a196432582110052084c10682c106e2012c11f401f8056001432c864b041e08440148213041a00f400f836305820dc411f855f0097459c0ce917f0f5e012c389401f803e00f40158005041e0844106819f01ae080411883b7028e1b440e242318862090a10dc3111395067e00f802b000a081c2bc8204803f00f4015820f002e007c106800307ce09bc13686d50c6900f601e81938056001421182b10dd200041c7403d805600140c98041056e10c402482b10dd200048c38453007a07dc1bf89ca807b00ac002819308620adc1068211055e02bc15886e9115e0a3c107803d028204dc138804904ae153c28b84d9142a0dec301866b116e190451b876309ed064e1158179839a002650a802b0012001432c86530c96084432e820d013a17440cf81b1085e183411482b1055e18ac0e181790e660e4a0bcc2310056194c325820f04221974109820d04da09c41f48767070e213c3dc85b9090d033e4e58041005607341bc80ce82570b040e6403f8c9619743dd8017005205e410681930256414c01f9060800f07ec00340038056084410692550005067e0fb809c828f007c014814704010606206834e8093086c59a8b2f10ca2cea015c049066e00aa076c13f0a3500ae0cf8049005621b40c0845f08c603b48aa41818092051414682f7030209aa146c211041a0a32135d0b704d603141908b35164a2a7c14a83ab10ad0c86135833523560c8219acb5b10d62d82190c33515be10ec3418320866b1964329864b0cba21ac56d8a6302e60eca190cab714ce2bdc1238b0e84d70a3c8d584250437086c32c86530c9619741d68867171d060602490b703e20d8c30588ef0c560fd42168431051e0c8417b8425030209aa147cb2516c2219c5b3426b884a0cd41bd81a7156e219c55e402b833e0124108820d028a21b4147826b039a0edc8d581f7013a0b04230802b08490a3e0248463065a0a3c2ac43b78cb2194c325865d076d067e0248329033d0ede1358b2f077e2e4a0cfc049028a012409f86590c96067c38b833700910ed606085490469067e32c864b236e185437087690e290606107801f0052084c1e08181076e0ed42c7819e8a9f194c32584c70dad1186592809d16b5109659a8a59153e05cc56443ab966a2cbc2918b24866b10ec21e8a78852b2a7c52c80c1164909d62e08142809346ac0244147875625a2024c049028e153c50a88eb148509ae135886308c109ae5a0886b173901261938048846311448c341cd84d62cd45a088591675051e195804881db179c8c34049839a118c2b4854f0cb2194c32580170cba0094212838f04860394114909104ea03b454c87330e2a2b7c376804881db0734231838f2122197432586590ca6090c1148017004a109407285690a9e0bdc14a8a77149603dc7338147066a1c5411880ec852b09d432c864b041a17b452480f71d16399c14a87330e2a01222f6c27b04a202dc45b8e6711ca03dc4488733151509d65748ac314e22a5405b80f71ccd07362a7833b039a2d042f68274839b0cec2a781cd0c8e18f405e8a7f10ba2a3a31ec6d105820f94399863c8c8f191c43180bd14fd191e05e8a88839b07540e682048c7b0b0432c864b041a1dbc42a884f0e361d4c40b81428ad3153c4f685690676272c43189df0bdb17440e6456988be118c42a87330ad1073632e864b0cb2194c114801f07a61c6c0e645d183da02720e6c73301fa02ac91e81cd0edd16ee19f835e884b06c4212838e8af310bc121456993c2153c4f686590c960c9c38a89c30dda1566024838e8623) (q (ReplayFast.packedGroup 6 0x21641a78a6c86f306bc1bc838d0f92278a1c6c5210f922d321bcc01f09c60c7c3e48b9f13c629a41a7c46908da24d219ac27308ca09c2192c193069e27bc1c5885913d10c7e1928a730c062dba18cc7370dad0a760a18a228327064c14e8a228583136c8d585eb234d0a761608a39053a21741bc8a448583219c14eca3f0326288c304829d0b4618aa14ec29d0326288c304846f08d607c44fe86830c5628442e08a2d0c420b7214ec19314460c6405e831f053a0c6422b8335148a0c7c51f85c705810c4639983d3013e46a431b42c19066289c4fe8a2d0bfa10f431082c103160c421bcc4db0e0a140218fc1430326288a18cca3906f20c7c0c9846f08da288c51f89fd0b82171c0d68a2d144e188418c88bf0d2a0e3218cc5c1063228b218fc193144628e418f81430c1206bc430838f0b8e07345d2438f8b9e0e360ce8a44863f050c14ec5c1147d064e18f8a3903260e3412b91b505390e360c981af01fb1ccc91e80fd0c560fbc35291a8856316bc51f419388ae11a4236838d073a0ac47ba8193071e26fc0f88a0313ee180c0608235116e190427c86e911de26b41fa881710a50e3e1d689f683270eac1ce82b11eea0e3c0d785cf1406180c234846d018208d445b864109f21ba40c943ad835e0eb450e43ab871a27da158c38d071e168c0d7846f08d628745168a4513ee0eb44198601035626fc0f889fd0c420ac421e83aa875b1484178438d871a0e3c1ce83ad035e173c52281d7007e205c1d9c72f109d0eb63008833071a0e3c0d785cf0d0607b44fe843d145a0eae508862103160b021c6c38d09c60eac1ce916d03ee07b442e8a451eea075c85b85650f3e019401e87330ee648f435280aa87571fcc1c781af0b9d0e3e0d785c1071e0e7450e8a3f137e148442e82f1148a27dc1d2c1d7216e19ec1cfc6f3042248f21cec31f14710e3e18f8a390b7217042d18a270bf60e3c234846f016245b40fb8a5714a629b421c83c710ba29143058f75149a103c17c845b122e029c2aa878b07271ccc91c8846871f170451f885d148a02c48b68f75142228245018439078e0cba14ec29d14890e362e38a3e863f2184522831f10ce0db451f436f89e208242aa436da16e075c33d860d0f32084c42788170c550c7e0d78a1d0a3e0c7c4308a44863f27dc301837910ce28fc305836d072e1a0c2e08a0d14220c7c516436d86de0db21bfc51f0a4e274a1b7c9fd06de07c44df437990c20de21bdc0c1118e08d218fc46908da09640c088bf0eb20c7a1bcc25714890d6e20083fb03a10d5622981d0835f06bc0f88354835f0d6c52281af04ad0dbe29382f0835f0d6c2d185c90b8a0dbc51f81af08de291451389fd08aa07442168a0d06e31e4424f436f835e0db64fe81ed13ed0d6e1ad85c906d90d6e1b7836d137e050c302835b035e11a4236886106e22a0c54680b90c5e1b3c45b86410e6613e4374876e86e311542728a3886df18ac30689f686db0d6c0d7836d10ba2a421b6c35b10c2217405e8b9886b70d6c50b43638c0a11a423785550f1a28fa1adc1f306ab06bc4fe434f803e2732178c46908da18bc3018924835f06bc30582f0866b18c421981fc863f165c27842c1835a11bc23684990efa07720d7c2c1148a06bc19a843d035a11bc236834f0d2a22fc0ee885d147e1a0c18f8a11031628b21a7c621145a0c7c14ec85d147d06be14e8335142e07ec0fc89bf13ee06bc3108a2d091e18ac8d580b10bc613420d7c41f0bfa20cc0d6846f08da1a5423e88bf116226bc090874923da02cc5048551140602bc3e786e9035d0cd61488a26864b18143008a5e85830b045168a45063e0c8651f885d142e1f2442c8a38863f0a743ed8657247d0b0614e82c1148a0c7c2f8862a863f20cc31081ad08de11b424c877d06330964188c68314210bc614e862a85830b0451f42df88de11ac16ec18b0afa255c3be8258858311bc16087c70882062c09e42c194222914160860513ee07e442e8a16858306b4310883308de11ac158c46d07e6254c160857a853b06b42d185c90b7e17145168a3f144e18841b98a11053a29142fe82b0853b18840d6846f08d60b042bd8953053a17fc4fb8433056d0b063e281a485771e342fe8554856f11440e842b188d211bc23688330f1a25fc242429d88da11bc34a8a450c16029c23485550f161e442eb8a0c852b1084902414d829a256a149c2210d850a3e236846f07e50a3637c800885130f1c1e28c7a836f182c412881f036e211a142cc870786329a137c07511bd09b641186770efe0e941f587bf07d209ae308822a83231ccc19881908463112c21386150461093e63e8c2102ce32b2124c68d043d090e33d86df0011000e00184a08463000c1ce422b80060f3a114c0030869049e00181268437000c2754213800614aa108c0030cbd083e00184fa841b000c27f408d800602320f3c0030c6507460018530819b000c0664019800600620e6c00308fd0726001838c838b000c4094089800602220cfc00307710076001801c833b000c0f3419380060a720c1c00306a905e60018574828f000c23a412b800611ca06bc0030491021e0018086819f000c238409d80060fda029c00300a5025e001828480ef000c03b405b8006016a02ec0030779012e001824e8093000c0e8404180060dba01fc00306d900f60018324805b) (ReplayFast.packedGroup 6 0x40c15d85f908de11ac46c8388863f040c15d85f908de11ac11888ad071a0e248cc89710c4e14bc29181ef13b1060e15d81030c3a187c1d58183150e2cb422a8231212646ac0438b5915ae1ff40b98aae83070e2c4208a8080a728e40298003017a46d43e4923d165a2a043e282bb0c3a11bc235831e80a71a0c0294161830620ac362834d0011014e0018b030f922c42001c003057621ac8da8a3880070aec431886b0006014c5cf8b7f170e169430e8683163a0b7c05e8a9680a7000c15d886b020611bc235805317062ddc30e85a506422be41cb80c50d0618545888b6305be2a3406380ef0f8a1b741c4805b12a61ff445982351571014e001816107d60fcc15d81af0c3a0c941908a9d0ffa014c3418a7b05be2bb2192c2bb0c3a2ab43fe80530d062a1416f8b08835f2dcc1908af482c30fcc0b083eb079e2bd41f981af247a040c15d85f908d211bc23587c50fa61f641c4803d12a60c9442141af85761874081846f08d618543418aef15da08d416f88b1035e29ea1f9c397018a10b43d485e30dfe1bcc0c4805b07fa1e24427872f00790f3e1f5810316e60f3c57988b1072e08d430a8b5687d70a3c15d4161945a0aec147810306420f3c458823516ae18c40b083f507f2137402d8852879f0aec237846b12a218e41c443218576040c4428167116a252c1904003857621ac1e7800314710f3e15d8863148906be0d780c6879b1f7c3ea80088327064c4a7872311090f1629f834880ef215491683f500ee17bc36f884882db0cfc1e2816c877f1cac096439f8e1a212a0c9c10308d211bc0b3855a8207064c0818a32873b01040a5431f8316096484785828207040c4fb428f863e289a081c103051e0e7c1df839c81bf10cc1418147007e1b7404640d181a2037c00343bf80720eb21decb3d0b622caa074c4970b3500e630c81b1033a075c85b809f041a1e643d282430426079c2f78169004600540aa8065007203a21cecb7f0b6216945d28b87073a0eaa1cfc39f051e4794522439f851e040c5228a3f0b5a0e7c51640cf88aa033a1d6ca270b6228fa1c6ca2707160c7e2d28a2c851f0c7c431861f106617dc0d6828f117e217c1c689bf03ea285a1c6c1d50326046432882050f9246ac570437986f22e142d88b7286f316b42d28b7a86df2cb42d28b2a81b30364172432188d211bc2f985568577064c519410393ee0aec0c9838d06420de45ca8b81032618641158b311722040c4338b8a8207064c30c822b166210cc234846f0c620a941de916d06de2acc0eb80b116ea2b74207878b161a0be42aa83c7129e220c081437993ee0e3419083ad06f22e9430c822b167a21ac1d28b98873f184c11583bd069d0de64328869071a0c841cf837916850e7e1d6838d13ee186485b81d7045619ec1cf834e877b42dc0eb86f3004a0ee6397811c876f14342d043ad85760e341908b87170a0eb44348b2c875b27dc1c7c61904550e364fb82bb03260e341c783ab075a2e041c58b30875b0eb459687c910be2e0a1d6c38b10be46d459b43ab970e0e2c5a1438f83260e3c5ca8b87073b46d44358b9e871f064c1c7886317010e3e430819310c646d45c5438d88660e340c9839d071e2e045ac863107550e7621988a7071a064c1db83b9073a17cc1b7823116610e760eb90b70cf6079c0eb878b08de11a421988a7076e1554053896f023e064c5c083ad07390ee61c6838f170612b45ac438f83ae0e3c85b43b796ae08c459543ad83ae42dc33d852f03ce2cb40fa89dc873b159c543438d8866064c234846f08da138c1c690b703ae229c374878b06de0e3c5c08b73073a2e0a1d5c86b17050e762aa8523124225321c7c67b03cd0e3604f803e86ff1cbc141436f83260dbc5ba85fb16b90de63e48b9e86df17cc2fa8b5686c70c140c0434f869e21ac4348b98869f2cdc4328b3c864b1e2c2bb42bb832628cc4fb82bb0be617d42fb8a271446291421981931466229c2568a3f05bb219451c42bb832628cc30e846f08d611b415d87c50712254c16e8a4510660fcc0d6831f93fa218c0f58a1685bb10cc0c98a3308d611bc15d87c50712255c3e58953014e11a408f90b703ae27f43c5877f0aaa289c4539153147e283443286b7147228443f6803c85770aec522819314661874237846b023e27f4429845105ba284215dc1931466217c91e8a38856318c45cc41af92a21f141c44193832607e40f981af13f90826234846f08da082214ec5a70aad06be00f8a45053a28b441981ad05d61f140d7846f08d611b43108a1d13ee181424c828f0efa254c12c857b14221a0c158429d853a26fc0fd8192841317ec27982090aad0a7618f8a23053a16e4513832503260a742e085a306de17ec1bc894d03f20aec1b1834e857729cc15d8a6c86f30c940c9846908da190427980b903f227da1b7c5fb03260a742d1846908de11b40ec86d90dd21e2c1b74325835e287418f852114450c7e14e85b9144e064c14e85c10b4606bc192837906c628fc4a6863f0f920c7a1bcc29d0b8228fc192834f148a253431f8193053a168c0d7880d063f11a42358a1d147214b418f434f8bfe064c14e85a308d211bc2aa878b0db22912192c32513ed0aee234846f05750c960fc8192863f1abc26241938326285a14ec193142e0a7427181af003e0e2c0fd81f9063e0de41bf8325148a))))) (q (q (q (ReplayFast.packedGroup 6 0xebe4328cd2829b034c3fe814d01550e460ef85d50241018604b8060871b1f24055425d81a60e3c055414d8896021a055c0d304ba182c0a680ab06f31c144dc419f9fda3f842a98fbc81570534033825d029a034c0f6860b0c5642dc37986ff03ae10cc7ba916d0e6648f400e86a50d4e1dfc34c851b015613bc495806900ca0ebc437827283371e8401580d70d761a74248925d00d2145403284e1033d05361bc81fd01a609740cd837909b6182c0d985ef033a073406380ef04ae048c3c2873d054605a43f8814d236e005491943798336034c12e837909b606c430581d704ae42dc8d885610e161be400485cf070b12444054379833a034a10bc431114d066e8d58cd119760fe40cd8bbd077a328410b88671a2236b41c88d3c842f3284069825d0c16219c6888dad02e6048c6b9419b977a0fe4293842519420e14069825d11262ef41de83f90c161a0c0c9833b01d60e347398379033633d46bf8d4f048e361a0cdc21701ee0e0c67c8cef033633fa1bcc37919c91096069825d177a0ef43058123067603ac1c68fd287f3034c12e8ca106da219c669412d8e66139491e809f025a0fd43e9805b007a247a10cc7fd00b5078e471840d087609ec0f18414842f10442068cf88007085c10c800287ef115414743ef8c32064a1f6c8651bf105663c2815902d10fae38686fb00110976102825d040d0f3e6fb88691c61097608f80d2839f073c39a84530da2097442887d300b90ef61de8d91061636aa1dec2ff060637da0a8c52502a10eb62938120833709ec07b843b07860da40cd400385ce000a1c6c38d017602e4677438d9ace02dc684432190be002a069c0d319a9020644e889f01ba22cc1f6808081a70c845de80d3071a32ec42e886119a63344188c36f06210e362098833071a310442e886119a63344341916d192231bc17f80f70206316412583ab84f60da4470438d90c202f466843898da220aa001c00309f90b9e00182e6870b10f421d8d2681a746ac65087c90642328466880d310b2334a069ccd1070a2ef463781f9184e18140f98c4101ee0dbc657852d01a624dc62c438598de2ef418181f9184e181465d86eb0a4e0dec0f98c4086f702e409043799a4e34ec0b98d1c84970bec13d824a86df1824192436b8b92135a18cc67506310c962e4862a824303dc097889d113e45a42cb898f02410c861908bbd064a02f4005434f90c63282190c34f06420c9405e834c869f0c941908dfb017a21ac719434d90be218c6fb43218642333a179c2f3090d0c961028321177a1f2400543218f920c7e66a885f19a10b7e20e82de846f0cfc15841c3844245fc0e1823685bf09ec01842bd8d321dda15dc6e907690ac645f88c106be23fc15e429f842a0a7a147c7fd010d093630a8711133d021e42987d3010d082636788de8327027c1064103a47a1ccc3e9809f00ba0724362876e80a714e4308884310921ec41fa83fb04521b8c42a400385620a3c00180530e662e62029c05308960ac4147824d0206000c15d82091522187c109864f0caa064c1148379170a0b7c58b82f1812e0692104c05308960ac4147824d0206000c15d8231018e09ac5b487c50412148c17882dd17090bc615d861d06490b7639c8228851f4244029420980060eb415d410380a6190c3228103049a064e213808882070aec10481030b62219402987c916ed040e15d82090c4a191432180530006040c2fc846908da0934213808916f6064c1d386e90e1a1c2c55f838916d1064e08182bb0bf21e2c015819315fd093614782dc84130a3c0018a3f0c8a0b743218053084e02241048103057617e4234846f08da21941268b7705e20e9c374867509e224ec4a58555100244aa178c64505ba190c029842701120aec4328b7700560c8457c42dd85ba0aea104c2bb051e082416ec2dd10b621945cf42dd80060aec5d2885f17310826147805300060aec21382b11732148c1048b6885630a3c16e82ba851f1f24029424d80a6000c15d8b9916c6216c5cf842704131854385884883231bfc1d3405380a6000c15d84e5069d060e30880251085014e00182bb069e1d0c1fa805310d2218c5d282b108aa11445b48a91162e187c0c886250a3a0b7c5a981831709064600182bb10d2218c5d281030bf211a423682f113d206441bd8abe80a710041fa800305760d3c59e885b16861154228845315022c0c5658053077a16b43088b2d108e212481087330f3e047412140538576187c3188b2705be2cb4029851d1642060e399923d091e047409683ef002d014e08182bb0c3e17e4313896d12de45a44598651046a27340c88aa08007000c15d810300a6217c0c1857107160bd414187db07560ff42298acb013e0674593817315421ff410681af83ce0dac10941838576014c42f80030206285c2258183075622b45b9824d035e0e5c06283e30f52410c30a80490cfa2d643fe83850a462abc0af80c10411093600180530576217c50b8183049a0eaa0c1c00300a60aec42f8a1703062914126c8ad051d060e126818305760c7c291834d152e0b7c3418b1c869b1a0c0ce8a8305be2c1a18fca1703060e64192424d8306040c15d85f908d211b406387c5063e2cb45a1834d064a0dbc308824d0032048c3748b2715420e2635a84f0869b0aec291819d164d0c7e06387c5030628b418f8a44864b) (ReplayFast.packedGroup 6 0x32a442d885f194e46d46524289827e1dda13fcbf703ae42dc33d821d194a21940f38ca684db0dfc01f8200803b1ccc1df884f10aa04741fa801d040109a63a882108203040405e884102a1097e17c8c5c820302f44208101044721a44358cdc820304040f48223183d040608f810084b7312c11a8c18848b10b43d988448447210465388650162031c0778ca519161fac3f2872b007a060c64f816d18f610b40158844843b48f43f283b2838717d444f85e10b2e25cc27b85db0c4d06a625282ee832b37ac4328dec82af055c6ca83091a95055e18182fb1ac1052e1e38c6480b31d343d6800880af0c2c12283051aa501560ca8f7080a712ec02c401ba356006a020c001043a101a00dc0530f92188c0298327084609a402a82930082006c0ff838d0896215439c885304221f943f58423064e141c45783eb0446211433b825e8083015c0298623064e108c0d481c300aa1bdc21183270a0e112c42988550e72052c0ff86cd02ae097c13f889b0081015e02b80530036108c225885310aa1fac39c826c80af06a40298423064e141c31183e704b60f34233840109be0a4c2e182890ef6015a0d4c01b035222bc235838c83870c9c21181c3077906a6029832708461f34311846b00a611740d481ff00a6006c211885309121fac136c01d071906a6311852900a60f8400d834703d606a4135839c84d3014c00d846b071e0e320d4c5d302fa06a483242258d9a134a00dd1ab0035072e395814a8037014c3e4846b003622bc1ce41c387c221c40e140959966219465a401b80a6006c848404f8d8e0022022c67b070d006e243804f0036014c3118095008a01a421185070a22144c225885300f2119c45583bb044609a42c385ef03961c3430d41cb884607ac0e591910569088e03484230e5a07ac239404580a61f24235801b090e014c04a80690132088c02282b300f21c341ce40958036014c289809509a61b3403c409580a61f24112869700a6108c23586d70cea19dc04a42258036014c21184870a0e0ec4138822500f108a621182c308cd052e22582288037014c3e4801a80f3112c16e401b80f2014c25b862308460ef4243805508d607fc22e814b003609b433a848484db214c1368095908a0e7200dc49f0036108c2838095055a129a24fc01b11360114270858901310256211850700aa02540ff825f890a01cc24f4095808a128203cc4c500f10106211825f012a0abc1ff804103fd01e602984b70c46108c243805508d601e422e825f055e0acc140839d0e1a08a225bc4b7098b1f2402944b788d6014c225885308461cf439c801d073912be6428c2b192a05b4664439d873a219442d8cde873b338442f8cdc809f0004027821d8dd208720cac611204101060a58195073a13840204197891e22ea0aec19702b9129e13886a3236511ce12f84730565128612f9218893f0894138429388460f9c193805480af1b544178293105e20c402b867f0d85126e3218fc8893306d48e4449590ee0aca243c32700a511fe2fb85f5198511f630f87270ca1015e4878056879b170c1f3825b0b3e1b54361867f079911ae1c58052856b0ad433e82ae88c7311442f8c4887670efc10883b30011014e02980bd01090b5626184b71f39014e02982d505c62fec4328bfc85c721a44358c0e85ab014c16a81af85ea0ff414187db035d0b5616a8bfb10be2ffa16ac86b10c63042029c053115e11ac0a8c49f10d221ac4318e3c80a7188c0a8805305aa127c308812304090b560a885390c4616f442087db05ea0a0c2cc83fd08021a8416a82e30012151437142e38f561b2c414405382a221a4435886305c638f4218861100a6211c37d802508c31cf408e42e390c621ac420846105c61262230c841092a12620a8c48708c219a4231846b093e46ac3a88485078a054423e8d33093611fa235c62308d505464328ded1b2e341469a830302a1127e24f886510be381a24fce0310b63812231c4630109126e30f872688c7121c2308101108202c408f828507d21c74231911c85c7218c435886905c638f41e2c3c503ae42dc08e86fb005512668d587db05ea0a0c1fe8499035f1ff40d78192893334646db8e271a8e0bfc0a84487890e021224ac0b12356027c17a8283192a10dc39c808d1b6e37646a382ff0ca210342db448790c621ac4348623040e210408f8e3c890b03bc06387e5042511fe6ca86511a6511f670185b11be1094e2f1825285c71d343ed884f10a60b8c10940d781ae125431b4475a49a4502239c0452431109621885e30a7e211c212884888d30cac23444718a1a142a13bc1b504ed0e7e21887a5073d11be1e1888688db14942978cbe835306a45dd40e38c2e038c8db446b90820812232c2ff061631ca1e2c619085e04ac39e84a707d6083c1e2428588ca0a146454465850a11920e4c32b0e6648f408e87e500ba0724234c6c70ee1119664b83c918f1118e2318dc31c0e1e4c6f944639bea37143c68dbe88c314bc2928dea851318643ef820c850b0a24142445f8e1e1bf400443e589b6142a18bc27d062e0aba171c3fd07ca15fa0ccd1eb05b212bc89140418332010417191be889b1afc3648008886b14fc3c4417f802605fc03244258e1a1efa1fccbcd10ca2f3a1c6c38d18262194608438d90be216c607414d871a05321dec32707c201520a6ccd1029a)) (q (ReplayFast.packedGroup 6 0x1a0c64a8439197e1804209883300b62f048d5846518e603dc02c8cd10c4209640c088bf190a22cc05384290c5e30ac3068325196614840ef80af03a60a1c0af829d1991016604f8683192a10e4141838d0b821f6c39c818503b6054c8b48c85122a016422d83c11059016e0ea8683192a32fc3008413106607dc615805b18e6032412c8cd105060bd439c83f5079a0ae4642846f199103260d68439117e45a44598915037e06f4057815f04fa116c0228c85067e22141588cc9030a062c0648cd084fb0f0c0228c8480b707dc6158683192a114c13e831b235a4b5c39d885319a2016c3e282590bca22fc64288b3085208b448181be81cf42246618cdf1952219c67083bb189203bc0f68c2f01ce31840b9874118ed039e34181ed185e10444208455193210e466f8cc303e22f14293830b0c5e02e41c188b7116603c42f0891712d204cc22d801105b601f41e083c301ce32241108429062e01cc13986cb010d0eee654908919be219c6708683193210e466183d118c20eec18383e7178a149c05d91ab18ee0e4607b839087cf07dc8d58c2f02e631da1e8cca92112337c4338ce10d06326421c8cc307a22f14293830b235631dc07b8383185e18342178325196e0f9c069862104b206040ef88bf191202bc05381d3050e057c66685fb053b14dc23b829c87cf33841ecc60d0b8218aa1e8ccdf10ce33841e8830120da31da1e8c1f7185e104466186030d06326466f83d10a3e32dc0808cd504b2060445f8c89116606fc0de80af02be01121e8c68319860f4415c8101199a32dc23b832921ed0f460ea8c9919aa06840c5832920f10f3604f868305720a0c1c685c10fb60bd43a6805908ea0ff410988290cf20e1a022c429065208848bf892d092a100c02243cb83ee30aa1c6c5c10fb61672152c1f1189102260f88c3880c342dc37f82a50c320efc21981b108a20e340308088872b1b1400443939bd221ac70d417782ee01420bfc0c702fe1fc208bc333022d0e361df808d024f190c09342458fce025c01e8244824f1cbc09340398866229c01c4375823e0e4a1aec40f08760d72065c8b112a2032a1a6c34d1bf50b26225838d0cb50a26077872f0e56031c198870709560f440c1877f072a1efa0bfc0ef0e56058c063845503661dfc3c384ab081208bc16483e6814b48f4399851b22be016c36282888113049c39783cb011200f446980a502fe08ba0b0c7dd24760dd41ec872b0e5e05842e583cc87131ea406283d90dfe1bcc025838887270814076c4330c321ccc1c98849247a1dfc01e86990d4a03b43bb405780ae242a030c3bf00c21bfc42443a987520a1a179c2f307f302a411783e785b625a21f0c3330a0d062621487a9018a1ff437d818887a312ac1df80c701de1a7c015438d865a07fa156c6130ad906561568194869335844348d7a867331144328c4685670bd41ce401da3560072140cc9510ca325a114cc17189e31340b68c568397317411a8c2a832f19d438d40959a8a21a4699401d803a0e2c04a83d1032331cc4328c7480e308a40384095803a02542f885f50bee0e2c1158e2910ca1f247134095803a0e2c04a87c9032d025600e909101620e2c04a819107ce08ac135861903961f2407482fb04f605cc18486e9074e337409584ae83970e2c00d87c904d1064622588530fd60e2c0c8822b04d618640e587c907f205cc5e041cb8162006c5f18bd717be2f1c432816d17c2079c5ea41918f920e3204ac01d07ce02541c58191032f32fc4328cc0812b00741f381cb071608ac30c8095032e0a0443281ef19d50a060f78ce8832f025400e83e703960e2c311819710ca05cc140822907c10a061c5807107c1065e0f78c44812b00741f3822b0c320e2c0e5809501d330ac4328c2c812b00741c581cb07ce03a428e8197012903a630f822b0c3209ac1c580e904520d24313896f116608d4134cc5f10ca3172114c44b10a61fac3f2822b0bce0cb413483eb050208a2074c61f04561864135838b0c4601c40ab83490c4e25bc4598885046a3132038c44b10a61fac3f2822b0bc64244058826b07160cb41f583a70f7e19fc33b82b30282129c3fb807101d1072e1f3801d03230ce484881cb0dfe06441cac6770ef10b5e1ca82d687cf00741c583e6880308d406087e887cf0f441ce43e183de34821e8c7c900390f36368882e87771bac3778c6087671e640044225821246ca0cbc22b032e123c03c813b04490e561ca83d08763148c2928bc08693055c2d88c2d19ba05cc62f4157984a33240b98c56823314e4212405782ae046402b42a98e0611a203cc07921210a56222829482a3054415443218e860c821a3c83901a5053600d814c82a70f0c0a94033881e00ca184c41b0c910b762fc8626839b18440e642c3887610f469242ad90d221ac712429390d209fe05e8cdc84db10e431641e7877e10b4046802b0bc6211437f803d04220d22080c48f0b8621cc3ed88a90dea1ce422684ce811b10b40158846803b023413f886910c621ac00e8db9236a36da00ec27f10d602340808623003a09b4639401d84fe21ac434808d0202188c00e8db4811b040413f808d10d6218c43481af99c246d466f408d90d621a414991b505ea0fd41418cbf013e06bc0f38739011a317442282bb18550a4e311801d19b909fe080827e83cf1e940f3427f84fe) (q (ReplayFast.packedGroup 6 0x47c0e88c39086e07dc5da852701760e4201bd1ab006e31546358041112631fc3418c8f07860d7448a891722d222cc0258c23110a011465c404b8d06323c0f690b7187a193406f8259197501060738037a35600dc449804118963134180843b081a0db460b8683189e0f0c22d8917116622140ab80458b8e095a020c0372356182c183804b00aa0cec02280eb064a01047e940558d060c1c44981f104ae17042e3805502e630cc6368c6318ca0d9463740559836307460a8181184d012e01b860b036247940eb90b70f32193412180df0bde05a40aa806503ee1cfa01bc03710ce317a01bd1ab006e01644338078806f182c0d88433056e075c85b867b0e2e1b7436f884f0bde11e42c382568057180c3354029819200ec218860b005632940148893073e41a43d38c85109208343c58cc90df61b0401b83ef185500de442811b116a32544a5804b07be20bc2d185c10a1214dc668402998e6329465f808103ee2f0417f8cdd0876182c01481d7023e325462283c701ee0154461916911da245401b845b209a103466883c51909015608f8c4501ee10c442486fb0cf606c413381db19a2061410883c5109e015408c83b6810333746158603194a182c09181fd0862182c423878b005232541e38123188a07441ff8c2b0652040445f825919a20ae404084ae8203104445988f90cd602bc8bf82af190a0854478402b8076040444990690f4e00ac3c58cb9193a31fc08283ef1845041608d8683191d04060158c9d01cf219c66040c9807610c41aa40b5a256451c25c8faa8083147c2938bb6805f319c0a58c74805700ec218860b1092010417b82ab054e02d41f784310c16211c032815f03ee212437d867b0f16074421b812306aa00a41ad817b00b200ac142802f191630e46538c7b176a0afc29380f719420154108884f0a22408a017c867192e321c20681a8805700a421883550c16048c42381f700b2212437d802b0f4200bc0648867188e2f0c29383c50256097442786210d32431c2b540c9a2a6322c61c8ca7193e0dcc1e28ca0805f00bc353884e816b182c091832903f9010601d804107de10c41aa81f7016a182c0e883ff0052032414283e901ce0b4c5da40e780520a141f4886705a62f0a064c0b50862212437488470246454c1be82af00b202bc073886718722ed40648c9e81cf311c5e18ccb0193149c2fd8120816b02d46338465175d02d618083031769010630581930c16048c0fe8431108e1e2c1aa802900b202040208ca7192e311c6168c870236332c18081810572334a020c867191630e460f804118f50206218860b10921bec0e883ff108e00ac8bf822102821a8c42786a70d320d6202ccc6710ce31d2020c16d057e327c15c8ca08077010466d8cbd19ae00ec0058bbf10b233640408c5b00b202460b991ab18e10206225800b177e0cb403ec65b010501660fa8c28808300ec02c804100fa32fc62a8859198207e4341838b1846323c65d81fb177209440f988b10ff230f203ec03b00821c6402c807d03f631745e081f9039622dc47280c880fb1bac42c81fb03f201140f9860108ae46ac03e808101221fd41d68ba8812305cc048408183f207cc5d78081186502465d68c311896149c1bd407d83f2011407586eb0ec63faa022c045017602e460b407982e630b2022cba901822eb2020c059008232fc42c8937198101060fc804500fa07ec0228bc100b230ac3a588b111d245a4440841f106630ac0d58bc10846424422582eb23561c7c639844301ee099c0ed8cd1016201e43f28c9505ae09e4193804108ce0ad420488cf02d501f60f98c44808b01640fd885903f201140f98937188d01168d5844b00fa020402289371859020660c8c750e961a0c1c588b118ca1fe4637407d926e2f0a02cccdf198607ec5e281f9185e112c8d58c77008a07cc624404581ee0c0c05c8081012100ee84480e700b2327465286eb10b2329c01d8bb50a4e011461c845501de07b438f8c1f0e9602e445b85e10c8221fc27a91ab010e319c365830302661d9403e84bb06d6326a022cbb50a4e329c37586012356319c181837b183e18341928c9b008a0f6465040458dd61804293830306f6307c09080b5015e03dc6538683191611040d688330c4209640c58131117e230c460859711da21fc47f9199008a1c7c42787c5059a0b1c0808c9f050e31ec20c85ba8203169c3ca404585a21d9402986ad114a130c2ee84f0807701640448059194a327401d8c512356319c0b981f7183d00ee02c8ca510b2329c3418c8b0882075464e86eb0c0207dc60f841f007632840d0862104b2062c3e888bf02be22cc4d881bf020a02bc02287630e9e1d7c84c909b212e1ce446e404580b2329464e8329008a41e463d851f0f26326c02dc291193d00ee60f8683193a0a0c17a838d0572040439c83f5249a327c8a08c9b079a147c23b803b18f50166430885d197e337402c8c4503da30ac0f88bc10c5e22dc472805b18ba0326125806ba35631ca02dc68303da30ac65f81f1178218bc459891708aa325421c841307421194039845b07820f0c6428087045a1eb4365857304e620c403580470b92026202cc683192a32fc209883300b23174378805b178246ac05d830518e6469407b83aa80b73174341805b235a31cc1da83ca80b732546688259117e22cc0fb81ca80b3) (ReplayFast.packedGroup 6 0x30f2020c83305f2103c13d81ad01ee010448a835d10ba33043418c8f0062099c02c404186d203742288c8e807f327462a806719860be408f8061074a30f4647825d008206048b48c7f122a224c1ae83c7198100be017803f18ce312c5d786f1073602ec42e8c750d06319421c804304b6306445b81a70e8a23941e083c30f160a6c63182150ea61392021c1ed1866319c3418c65087248f425991b511b61f142d1834710fa31b201fc02f106600fc6288bb5083a09ec17d824b11c202f42728c3908a203dc1b48c8a807f019c21d802f0c1a07b401f885d18be1a0c6278c31096648f48da88db0b461f141a3887d18ad00fe20986f105f2217401f8683064a010c05d824b11c2239c8b48721236a236c1a382671876164c61f404393762eac5d9804304b246d4055403f84f620cc6238bc301ee092c47084e506d2114464b402f805e31446338067176a0bec05d8ca9023e018421983a51872322c0e8825d088603dc310807d03be329c290837300b6022a017c03f18ee312c5d7839b00ce2ebc08f8061074a30cc632825d087a09640c0916918c62454449802f031d00fe05e806500e20204630803f03f90206032843b05f207f403ec0710fe61d0c3068325007e2f146248cb7017603dc29081df035e188412e40718e5e024a032c06518c230c462f8bad05fe07f403083a5189e09740c08373189a454c62b406583fa01c430682f9081e10ec3158065016216fc1d28bc519c232dc64c80bb01ee14841e38591025d01c617c840f087631245d58c4700c242dc05d8c370dd20f1c23d91a480cb097417c843b008218848b4891506ba01941488071178a32dc05d80f700f314840ef407180c2454c142406584ba01048b4891506ba22fc05388e30c42183431585a305f210ec0328bc519c2333405d80f7100a17ec29b91a509d2077a032c60d0c56173c03083bf03ae42dc142867b0335010612c8267176601845e240058052009c00281f10082327402a804a80b346d465d40558e660cdc061404b90ba3302020c1f700821a0c0258c4b04b630cc60c8c650de222c406091690e8a09643c58c6f0506170417a87db06fe1cac1fe8829086a0e52025c1f70096314460f841b04f61bc420082f70e66030a025c68303ee012c6188c17189e01548da8c5880ab06b4209843b107220cc310825903161f440af805505ee1b443f0834b0e36199422c8237189901560c08c4d0da20cdc3f0866506961c6a025c6f1076a27cc60a8c1d008609648da8c26808720cc0d680430de20be413d8413087622fc46288e313620d7c01987ff053207941a080fb01f202fc33882e711a2087a020c04118ce011642e8c74808320e40208c51194e307c20d827b0de20304200874505ee1e3464f82b90e66139491e87750eee114423c81968083010442e8c5e80831bc41da885d1859001601481f10052009c002812d1952318463b8cc303ee30bc1da86e9002f0cdc3f040058052009c0028cc3193a315463582c3187a103c17c860b198232741df84e7191e0f1c22d891522d2096465d8733247a48e408e8016800b07dc00280411952318463b8c4919c230bc21e82f9034e0f1c2738c98808307dc27380451872311c6188c33186e0be41e38040808b139c1df860b03ee0cdc022808d0e5e0af4427404598f631346318c1b050a10f4197400586a207dc2738285066e001461c8c3118660be4020400586a20fa414281ad008a0014220804b194e317c1978c74809700142208351057e05b402582b9045231b41978c9e8097328462c832f18dd0016645843d000a322c0d38c4e808b307c60b8c19183a0be47858042808330e46188c1505da30ca014c029006b1f240134029a35600a465e80270082336c05e8ca318e21a4401a810318b500d64198c43035a324c0218c83001e2efc17c843b0de209ec20987f3236a48f40528ccf006a1f14241862104b222fc46088e313620d7c8cc91a5053207941a18583017e19c429b8248808710ec1e1833f047a0d72020c027025a00a201dc313198d00a601d802702c6009c65e8029040900ee6518cd9007632f40138029177e003c6418ca3081a31c421d8cd907920bfc22d89171166010c6148375004d00a68b680290a9a336a014c02918b60a246518cd90052316c01d8707086223ba014cca319b200a401dc85d19b500a66388ca305f210ec273848b034e03b46144027807600a465e8041004e002c5df804518e2111c191807c808b002c5df81ef19ae020c3378c2902e60b2462d4027805204a402081ef005200ec0208cbd188601146148cd919ae024462d832d045641b43088083004e01c46638c9306e6333a022c1f5008300a409480290076011402083f707de0802022c029197a335c62d804503d202446144045807600a40208039040101060148ca319ae00de4338cd8805300ec00f803b005200dc65f8ca518ba01044498683190a325421c83c3008a30ac0e581a711620c1417c9169178231cc0f891ad188a0964668404580821a0c64a8893190a317421981ed216e0d54622864d01be31cc66882f90301010662e8cbf0c1633748d58c7305f210ec0208c2b076a069c37483c9109210b4642404199ba46ac6398c5d197e10cc85b82b70dd232541e3835d122e238c8d280bb03ee2f0201bd1ab006e32746338c5105fa05cc3778c1f0866)))) (q (q (ReplayFast.packedGroup 6 0x38d41f1844b0666119a06ec2311975027600d87c9003a112c11882b2812b0bec91a408d8462007200dc0130036025404e8ca1011a042c61380dd085a1ea4343884505763162085c66f01bb218c66a408d8036023404a809d19420fcc4318e1c813b025404e886919a502766508095803a023600d808d012a02ac03bc4db07a61ccc91e809f021214543e9820900ed0256046801b012a21a4431868b1c690256046801b1bf2216c3458dfa811b006c399923d09ca11843f283ff005a13743b786c7042101de016876e8037004c00d807719a2007418780dd194901de4358077069a19bc1878d03072605cc0208d5e80ef0074187886b0139006e009801100360f3c43583ec8037006c00e862300ee054200dc6230406042c00d8349012a188c0a88619216e046404682e28233188c0a890b70c32006c1a48bfb011b03fc0ca86f908c20232085c62302a2454c43588651a6a042c03b801c821737cc2f98bfd0a5e0e8c23e4105831604061cc879481f7199404340e78316033e31c87948027318c0088013019e30cc07387c918e5039e42f8c77115a0e2c3418c6d01ce31bc63282eb0a6e11040c58666819f004c633886b10c631cc1f98c7681870f7410240c181620582009c011032230cc63a885b18ee454c022804b18da31941b98c6e80230304008801303de319a009c0110026318a054d19b0541004605481ef0022030463d40a9815200440608c7b126e321c3e48865190902a60088bb101820044054862318f6313460d82a1116e1f244728c8501020c8463f8231191102a631181eb023e2fbc6e280bd06423702008c0c1002607bc0088ca7017a2194652401183de02f4652801101860272008c1ef017a3294008809d90be32a2023c85f1789004e00980fb03d6108431183bc802703ec05e8047084203bc063873900260f5404e401381f602f40238421018e03bc39c81eb00260276080801d04620e72009c0ef0e7210840d98345052a027434780a9045e089c4b4801307021edc8a04047884211541c5868300e603bc043873907f21b2c3328227066a12641bb8047019d03f65dc80fd1751040634f845503660bca07ec173175903ee0608623040e047c05e80f99952217c65240c585f6031206dc0db0e121412073cc6d0b4a31ba048c73109b6140c0168826802302440f4842d08aa1ea442086ab114e211407782c50dba1c5c085801122821992048c3f30121037e43580dd90c6337a06cc11f040d0306060886b052503262fc85f31a1d031613d8308818321ac06040c388aa0622060c863017a32146398cdf085a1ea406281d708aa0b140c486e9185632fc1da8c5c817f0bfc13240178e12005a059c1ad088220cc12c88bf11660d7c14580b2814f114434184e502a1024e0498097812e0b5405a4097896212f425f8fa081271e6c7d4403b81b6093201bc037007610b404b4091808a10b4077804b0e5e05fa02dc73300b5018638283bf0c62060c1fa872f10a21a643b7403d917e0d4c20a403b806e024c6418ca30122018401e8037000a30a464986150e0a029c66c88110076210a053cc93000a1c140b68cc7077e031c077869f0305025e3188004807b00dc01e8093901a0012048c0610401022e0c2810a80c300dc06c8004807b00dc19b83bf00c2049c10080c70fce025c01e86c70ef1022626d85008103106c8a24037806e08c40024037994600dc66b407d9166152c0dd85d903c501de30a84db00ee09dc03cc10900e101de30a84db0f8609dc24b8071819a46da032d11f2469009622486152386122439e820f04260094202850280bb1be43858096806f00140ce803680b748f482086e10a361a9403b40598e6608743de86ff1089012e1dc81e6808b0efc0d287ed0489010e02191950381010e0b3879105dd01063fe8431013e0a3c0c983fd0082420c1d988448083178c37d83eb107e08643c4403586ae08d2015c5370b520dc2014c02904be3292014c30105fa3142013c42d03a100261378518800b00d4013916d0052009c0028009020632747ba804b198500260148027000a00ac0818009007f02f461c400980120754653873309ca1144645832b03920fc43ba8777015603f435e82bf03fa173c02e8c7b02ea14ec3d182ac801302240818c670886329c0fb8c1f06623dd4654873309ca48f40e482a907e21ddc2288ca108f203f435e8c8b0c420afc31485cf0012062c63d853b0f4624143e8402b8052009c002802b020600fc7ba804100861d0c0fe885d04fd010e0f68058808302f4624403f9eea00fc0228c76807f00fc02082ff10ba2f0a020c03f09ce217464b8bc303aa0cac39981c907e202ac0d08cb50316148483c403f9eea2f1417f80f71eea2f1421e832b0e66072401f83f1015602bc65b862100f100ae0148027000a040c020805b0055010621e802b03ee0cc439984e5247a072402083f10eee114409b80fd0d7a1fc482086e10b9e1dfc02140418662139491e81c907fe11443e2917f10ba334c64b85e5190d00ae7ba82a51eea07dc6178041015e00ac458916909ca07242288cd504b2326202dc1f100b32174623404390ba15b46168cd3192e057c4444041866200fe7ba84e5247a07241ff84510f8a33548bf8c990bca3222002c02722da0012017c7a1007900160148027000a00bc64e8c5518d62ee401f8041017a) (q (ReplayFast.packedGroup 6 0x1cc00188ad046203ac03c803f008e021c36587a5074e1ba402d835102fa1fcc30e805900a6312c63680778b4a02a2029c30300a501661a8817d1846305c61280bb033d014e0628c5718aa059c2d280b903863eec0998fbf00a63eda01fcbaf01fa2f02001c01d01de1c7c00d86ab03d600f4311803f008e0c8464c8c77185e000c6304047985631746398003192900fe00c80471781007600d893700b20e3c8d5803d08c6006c02c853305ee0074311803f0642424438f8c6118ee194407b844300c900fe03b801d007a311466f8c7318ba20cc01f40778d06006a01fc651117e110c0d6811b0829007602c801d10be00641c78bc4803b006401e8bc0803700f400d862302a2007408f8019040d0076311801b0032081200dd1ab00ee00fc118826b03d600f400c801b029a09a400e80e918de32ec66880811989006e03b803f046209ac0f5803d003215c407480790902187400d82dd10ca25bc45c8cca800710fc19f841703560a8405b827b05f622c445b88fd11d223942ef8835106e0254167829701e203cc07a820b046625a40018185029d01de01f838f00b300644d9403f873a00f63e480bd00320212019c40d0d61006601e8033011a00fc00c4033807e01641ce401980b20064019405b825632ea02cc03d08960e2c00c803f022e0c7a01fc7c9007b00f407c803f10d200f400c807700b2334a01fc01900ee016c01f4077819e00f601e8077033a007201ec019007a02844358cd0814300646504077807a037a01fc01d194100f609691b501f600668d58018803733740158cc88033006400d803d084e0f8201ec03d007e0e7201ec6830037006c01f803d00ee02766428865190d01de01e8019007e01dc1ce81ef01d20ce414082bf06ca09ac665403d803600f463c803d003202744568013087e006c0948c8103161694080409d807a006c01f808b990a217c644403d803200fc03b808b007a319404e88ad183230cc1b28c6c813b31cc42f8c76807b006422581170ae2022c0d08019007e01dc49b833311ea0274205843f067e00f442f8c2f03563124630818b04b20bf413d80a0807b0cfc205861d1856317466f8c450166062c01e816e813b325442f8c98811707bc00cc03f01f201dc053801910d6307c6338041033a027200cc0a7007e01dc0738c2b01f21a0c045821717ee0044136801918e632540148c5d048e32fa045c08b025e3112045c011018e11543e28cc90116032a073c03f194900d66e68dbd006a3562065c0cb1109029e01f80de807b110c41981ab03ba00f43e8403f8f9200fa052c259031606b4206818107860cfc08e403f807e01dc601403f807e21a4052812d017a311a052c0bd01cd01de0fa80a500ee00e407c40a581da01de03b81f501bd01de0fa80cf00ee07d406781f52356006c0f480e702420294431843d1912330c0538cb70e6648ec18e8c9905ee0602053c6230b561474246818b014e3262052c0a50d9e042619b8692814b07d40f48c9d2356319c07385710c46326c28e80a70e66029404f81a1191601ec0e3818b0212426c7ff82cb20e504be0608c85192a30ac1b28cc8825731bc6138cd1198a020462c41298036004461a411981be422202dc11900b501e603c8004812f168c04b4127a36a0c42082c60f0209048e0849156824311fc002401b86a2006a08ec43f0561046e19f8c9482331ccc17281390231016627283f500b10466382877480ef46d403b408987f6140c109870b011102064ae8535010104160da853d125d03ee1a78cd481cf31244318c38819f033c653886319c1033e434885b1951032621e84411915030e20d87e90a9502a605482dc81830d448d5801a80f30ec42368bb88067334c4328cd0803700cc3e48011002600cc00d80c90896196c19986230192030c2318683089607fc03c817501f501e62b880790b4a030203cc44300f2217c64a8105199101e66668bc500f2039a061c0c30ec103263e480cf08420e7419c915303ea110c1f085710902188c2e68339034204644328c970192062c2468763066641ea08cccdd192a0dcc66440cf8f92033a073c5f308f9033e31181ff071e0e72061c44b0666196a060c5b310be332203cccdf0a5e2f12022c60f00f100ce00d80130022188c08c80c3087621a4431804507e631240608c9904b2062c45f88b3019e1ebc0198c61075230bc8b0815f04c500ce3d786230182326412c9169122a23048cc88c5031606b421d861d06ba0f0436888311056168c3e2813d0b02177c241803301e21ccc28d40cf8ae216cc0678ccc808b15c46238ce1008a454c64b848101ce332a061c1190036004c00886231872110c08e8ca7024632a40608121023622fc06183a90401030e47187af106630e422181ad0c46314413d841d06be0cf4100841d0856030c1438175193a02bc1c386f1053d048e34586870cde0e2464e8c51183e201c08d4121993e15c43118239187203040738c8a823b216c6549153008a327c1b98c8a8233037c00886230232080208dcc3904b2322a08cc619072e03e61118ca510ca329a06fc0df01f1042e61c8c4501bb2184624409d993a05cc628401b813a1f2400d409d8022006c04e80dd029a188c0fa8cd105920eba06ec0130022006c04e8c4101ba334462c80ff02e62ef40fa8c2681bb006c04e80dd19a2034c210885f10ca) (ReplayFast.packedGroup 6 0x103c018801d006621846224033831600e200ec40f1d82218464a8c4504aa03dc04f801c80633264624818b035a188407b801d1d8a00c40f0402f976a2f0401788611789005e38f80651872311401780dc801f049c002400b810e023c04680790016022c8d5808900aa01040508059083a005c042800f003a01943408046802f015403080408017021c00581cf006641b4005c005115e0164419808f00f20234044800b07ea0ffc2258451010a01dc0528081001e0904049400b800a002c00b807080170104272800a810f02f4038800509b6031422a80870e1e264a062c0c508aa00140f880ef06de182404781ed010e46dc365875d0036248c02140c5817a01c2061c27b0c0a1bb4061402f833a0012001c02f00050306178872b0add02fe34c877f0ade1fc2028c051000d015602a8070817701c4002813f07a502e68d880b4803312ec00c40b78a5a0062032c2fb00c9004605f80108057007c01540a98b2a0562001c0a9000502ae4498002814f02ac00f80d2811f029c04740a1825a002a047d1b500e301c403940838d2e182c0d185c50dae1d9c42181830aba1b8a025c04b0031009601284d7003101f600c85cf004900ee01d80048007000c00740718e86002c020800302321d0c00580410006016442c80710e86020c225865b00a501c63a1800b06660102030c7c90015012e05d8f931f2212a4887404780ee0f0c040404389a6023c00c403380160102015c4db0286004c0e680c48033006464d804b008e00ac6108033176e007c65b825118a6010c49b8cb48087011c00f8043196d012e023801f009632dc65a80438f92010a025c8b122d2011c0f98c3b00660e2c34180cf01a5010e42c8cb2806707ec023402b808e07e400c8c9a804f136c3a085b50c6e146408981648033011c00c835b0c16009c0028257033a004c49785cf0a82048c0384027804e006600c8861196d009e0238257008e00644338cb511261a0c64680c1036e10ec00c91ab231a1d0c22b800518fa22bc01983c3067e0cec62989171e0e3c2c20a4019803232d442e8cb3004e00142568cb6804f009c05e804b008e009c1608004804f009c00c80de804f30840028019196a012c8d5804708ae22bc02180ab005610ec03080a1180a359403e88bf122e099c0c78d39079211540138c8480c300140238019028601842e7402b800a006465a91ab1b3e1a2c0308d7d0056366a021c005115e308400c8cb5009646ac0588c8d01722fa46cf8d4d0d16018405b8d7d0086366a05cc005115e012c05c8019196a02c464683c72356360c61084110096116c48b88b30196301403ec005115e3594459807d031a32148a98e0c8197308420880050d161c14030824f0d0a141200cc005003232ca060d1ab18d1012e02580551965012e07480d7196a032c023845701ce095c0fb85cf184202c420888cb08b6245c4598cb30096036412782350376030405782e481d3035c65980610009036e06d800481cf10ec07340df81d232d2065c0cb01be035a074c85d1c29039e8d58047087a07c469140d781ae32da06fd1ab18d232cc17c810318a5032e06591ab01b20be463440d9808e3dd462940cba356367c17c80cb1ac9035e42e8cb4819f096464640cb915e0012062c35b0ac2075c0fe40c19b8e221470440b985fe1fea04fc83305bd024e430807280b7027c02c8005012612b402d4093800a2034049409f8172016204dc09b09b6027c112851680fb06ac20680b700f9013e35e804e8177444488a84a31f2900b638080d7005902e60018040801f003c02040b58e160a32059c0b31952216465340b390ce2184670408f8166066416c808e8167066405984b5093a3e9a059cfa10952449a054c60b0bad029e13a8004814330146cf82ff1bc902763ae8366812f18244dc4065888603dc0328266812b050c0024093837218ea022c105008a0f4a01bc0f7088647b426a80948007000c01b40838006020a046c0031885022e0018c5a8113000c63840858006328a040c003190501e60018cce80ef000c64940738006335a02dc003185101660018cda80a7000c66c4047800632c2020c003177d00fe08681fc807b05f40ae85ce800b000c002403990c2325201ac06f038d00960498097004a02d425a912c804b130436d400f8006003a00ec2ff08760b84133400b8006002a009c1050026011404491c280270414022802480230e6c5d74003a35600d400e80130006004401c4035807a004c06f401d807a004c07c40198e6648f404f879d0fa600b2009c0c1003246ac029838b00b222b402380130f92000c0088d2f1a56346c696852f003a0e3c67140138026006602c804100a5004e8d58059071e006400180130ca222fc459805900a622b43e4838b0d0600d46ab82a119f100d601f852f19fa067401a403f802619448b4896d0c3e016c0ce803e80b733b46aa85a505b9014e3e480030139006602c87c9000600645f9807300a6000c00c886517ea016c0208bd480e70e3c02c405b8032000c4328bf5179205cc0ce8bf080b31f24001808a80a746ac0094047800600645d8403f85f603dc07f86a919ed00ce1e18032803b187403b401b8eba4602001c01d0006006c00c862301b200e600c86230072080a00ec0030c4600f408c4003803624dc8d5801d01de1c7c00d86ab03d60e2c225803d0032))) (q (ReplayFast.packedGroup 6 0xc40018071004a115c00e8089235607f400b800b0f8624ac0b4878103ae00da005c0310006213c0d291ab0052131c249803b0072002c0688899001a19f4253403d8062151c26d802900c6005406380a912d10096012801f0062000c5e082eb002e1f94024402580062ed200cc043004a00647a8850a8033142c72c80191e65005600b801480771324037400d836a0032018c0310006019404680048063000c3e48066805f005c2e7402d8a7e01c400b863700861a5c26d808b008600b4018401d80060c52007c1fd0007000c04e800e801b00a402a892e8007013c002800d00b601740018017005e0074050807b007602441388087001646dc3eb8082803b016c001858500d9003602d805d001a0de4002400d800a00bc00686e90002016c02e80030e1602248db80a5026e086c034400d80b6005c001805d00b2011c47783fb001a173c1f28004801b005c00180a715ca0072001c00f008a016400680950ece005c06d8002801b005c02c80950ece013c006804b007a15bc1f4403d802e028402c8047012a1d9c027800d009609841eb80750106005c050802f012e08ec0838177000d000e01787750cea0034042805b009e020c020804b015618dc11d915f0e361af4130800307d205f401e8050810704dc034d1c30009013e002800f02760f4a022c109001d00fe034803e801b003c00b83c100b2139c1428083009e0214017809b021248f4022800d011e11e4227823f013d026e00b82e92479020e027801700b6020c002404f801e013c00b809d014101b601c8089024606d4066404f80b6013c91e800e809f0f043f2858b001e01b4027872b22bd01b68b680b1005e0d2c3bc806d042101e6002805380a601e4021405380a6010a03cc03901364602029c0530009012622b8bc310b201e45e2870b009102ae0838096814f1a6c0184083805e18c438283fb0eea020c3bc40a5802e14fc29d85ce8143173c02d409f818216342f492290fe2213a04ec05b00e2005c399923d09ce48b404e8479000a00a426d81790c6d027627382e8811f48f439980be8007000c047400989b6002431b403b801600e404381370075026e03487c2812f00bc0a440918ef21ddc3748001012101be0378471124501e65da80791789004e00f8012812b002c0024075834205c41f4403b87b6470a010c697006100760358061010a00ec021806b00ea143c01081c70ac20074421403b807601040178149024a01dc02181c712461a94427409380f609c201bcbc110c200da005c0970015023e8d0800a802b0054005408d8582002a015c02b0015020e041800a8117264c0054089815a002a043c30d0015021615c800a81030a44005407d8286002a03cc1d9001501de2dc800a80e7171400540718b7e002a035c607001501960f6800a80c318ac005405d8c52002a02bc60b001500a6304800a801f003c008401d8c9a00ec24d400f80160014304800f238604dc8db400f8016003c00e4013802e00a2007c00b000a18248db814100c2015c02185130016001402b805d005e07ec0f886e90002136c304800f239e01f400980b280c3002c002805700ba00bc37480010c1217242df801f00c2010c2488493019a24bc2a180b501650186264805280bb050401240578e86015c34b805b002e002c0028031098e469c09b87c280b70254005405983f6002a02bc0050016470c09b91a680ab150c1094053801618248db81350f85011e0f8800a808307dc0054039a34e002a018c0390dad002e03887c900b6002c018403f80ea010a01cc6c700e219d400e40379782304c4338ca8805f02ec01780048063021442e8052803f007c3e48070803f005c8d5803103e607ec00f9091014e1f2438f8011006e00e442c8c4718ea019462f4039989231dc0328c60806f00dc00b8bc2806f216400f8bc48067045401f4011800a136c03980330c1200e41ad801110a6213c1fa873d109202e449c4011800a01cc0198039006e0d6c05682570b4600ac00b87c50b0e02a4008801512d100de30481a500ba26e2019c07303e601cc0fc8c2b003e337c302807321221c7c0fd8bc103f230ac622803318ba00dc035403999be329400b885d19b9005630481b309b617bc07780c70b0e144c34f878503e218240f6810f022246dc01c85c5227e26e400a845f01c900e622a872904a60c64021403383fa00c684882eb0d3e0014304801d0dd21bf438784db038a0c9c00040298166337466f885d1949007604b8004802f021c005800fa356003a008cc95188a33444468cc8801f00143418609011e003c0fd862b11b607dc2d18011024e067404d802f021606840d680c9002e00a400e84ed006620cc4308c5d192a3344664827b031609640188794806706b46308c9919aa333413d818b04b21e547628031a0de061c45f402f8c1205148db401d802e00a40028c51183e32a465280c3015e469a00bcc6718ee21846394011801e0c34002400f800a003c071893703f9003e002800f03f242441b78609011e46dc41e809c801f023c05380050d06003c6278c3118a200440c08c4d01563184430812718b9003e04780a7000a1a0c0078c3318ce2ebc632836318c602ac63b8861024e31ca007c08f014e1a0c0d0800506de003c02b833b005e005c42788550fb20fd421b8147003a322c61c8ca5031602dc83c401d84f6) (q (ReplayFast.packedGroup 4 0x15c26d91b1070a02d2001c00f000e000c00240098002004a001c0c7036601f400a808912d21e14151400180b601c400b8095000a0004010801b0c6d00063748039000600241558000801300e426d802900e2473c2858003007e010c07080228007136c014807100720024001801900160042004c03909b600a413b81b101a200fc8e74007810a02040358017000a136c00f801d0bde140c129853d0072001c00d80530d42035403d821b08be19f413880270019001e01c86372386002406a807b014600fc0688007006601340128270804300c4053401b80620082009c0310025004601880108007000c00d400b816e002a012c00300622262011c0030131003601880030675002e002807d000600c401184db002e009422b800d005602240058027014a094c01c889900fe008439e821300f200d433e80928057115c00e400d8046009422b807100ee0032011c4db005206cc01680310006005c005802508ae00bc0158036801700c4001800b002e00945e0807310ce302a005c4db0052151c005802f004606cc016d1cf002b00c400a40238a8e002c0128457001b0074001802f09b600a4044850b239e009c331802c801700f42a3800300e2009422b801d03fa46ac044800b227e008c495815b02aa12248e18361045e213402f80388017) (ReplayFast.packedGroup 0 0x2007c00380010012015c030802f003a000c85b81d7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39582 : (runProg 6 (evenMask 217) (s39582,get4 s39582 0) p39582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3063 64),Z7062,(R u1 Z3 1)⟩,⟨(R u80 (R Z826 u76 76) 80),(R (R Z4062 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1491 93),Z4859,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z5745,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3337,Z7341,(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1077 93),Z4211,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,(R (R Z4984 u12 12) u76 76),Z1737,Z1737⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3579,Z7655,(R Z323 u39 39)⟩,⟨Z1210,Z4462,Z1210,Z1210⟩,⟨(R (R Z1971 u98 98) u104 104),Z5133,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2772,Z6434,Z2772,Z2772⟩⟩,⟨⟨Z510,Z3797,Z510,Z510⟩,⟨Z1355,Z4675,Z1355,Z1355⟩,⟨Z2214,Z5516,Z2214,Z2214⟩,⟨(R u113 Z2927 113),Z6736,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3092,Z7119,(R u65 Z27 65)⟩,⟨(R u84 Z920 84),(R (R Z4086 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1527 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z5808,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3395,(R Z7493 u104 104),(R u1 Z207 1)⟩,⟨Z1121,Z4327,Z1121,Z1121⟩,⟨Z1821,(R (R Z5006 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6158,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3632,Z7725,Z359⟩,⟨(R u84 Z1233 84),Z4515,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2043,Z5219,Z2043,Z2043⟩,⟨Z2791,Z6498,Z2791,Z2791⟩⟩,⟨⟨(R Z561 u76 76),Z3854,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1394,Z4716,Z1394,Z1394⟩,⟨(R Z2241 u111 111),Z5548,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2979,(R Z6842 u98 98),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3202,(R Z7149 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z969 84),(R (R Z4112 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z5907,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3463,(R Z7542 u104 104),Z267⟩,⟨Z1155,Z4360,Z1155,Z1155⟩,⟨Z1837,(R (R Z5026 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u84 Z2663 84),Z6245,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u80 Z390 80),Z3679,(R Z7774 u104 104),(R u80 Z390 80)⟩,⟨(R u29 Z1266 29),Z4546,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z5304,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z6570 u104 104),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z696,(R (R Z3976 u12 12) u76 76),Z696,Z696⟩,⟨Z1413,(R (R Z4747 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2274,Z5604,Z2274,Z2274⟩,⟨Z2997,Z6912,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3279 64),(R Z7254 u98 98),(R u1 Z101 1)⟩,⟨(R u84 Z1030 84),Z4156,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u80 Z1644 80),(R (R Z4964 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,Z6014,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3527,(R Z7607 u104 104),Z292⟩,⟨Z1186,Z4407,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5054 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,Z3733,Z465,Z465⟩,⟨Z1324,Z4606,Z1324,Z1324⟩,⟨Z2174,Z5460,Z2174,Z2174⟩,⟨Z2859,Z6642,Z2859,Z2859⟩⟩,⟨⟨Z750,Z4034,Z750,Z750⟩,⟨(R u84 Z1450 84),Z4809,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2312 45),Z5698,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3034,(R (R Z6993 u98 98) u104 104),Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3067,Z7089,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4067 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4872,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),Z5754,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3353,(R (R Z7354 u98 98) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨Z1095,Z4234,Z1095,Z1095⟩,⟨(R Z1788 u39 39),(R (R Z4989 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),Z6106,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3589,Z7668,(R u103 Z333 103)⟩,⟨Z1217,Z4487,Z1217,Z1217⟩,⟨(R Z1975 u98 98),Z5159,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2776,Z6450,Z2776,Z2776⟩⟩,⟨⟨Z525,Z3821,Z525,Z525⟩,⟨Z1359,Z4694,Z1359,Z1359⟩,⟨Z2219,Z5527,Z2219,Z2219⟩,⟨(R Z2942 u125 125),(R Z6756 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3099 u128 128),Z7123,(R u65 Z31 65)⟩,⟨(R u84 Z925 84),(R (R Z4096 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1531 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2474 80),Z5814,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3422,Z7505,(R u65 Z232 65)⟩,⟨Z1135,Z4334,Z1135,Z1135⟩,⟨Z1825,(R (R Z5010 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3641,(R (R Z7741 u98 98) u104 104),Z366⟩,⟨(R u84 Z1239 84),Z4520,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2047,Z5230,Z2047,Z2047⟩,⟨(R (R Z2813 u39 39) u63 63),Z6514,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1401,(R (R Z4733 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2245,Z5572,Z2245,Z2245⟩,⟨Z2985,(R Z6856 u104 104),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3208 u125 125) u128 128),Z7158,(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),Z4122,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1582 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z5962,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z275,Z3488,Z7567,Z275⟩,⟨Z1165,Z4378,Z1165,Z1165⟩,⟨Z1853,(R (R Z5038 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2668,(R Z6254 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R Z402 u104 104),Z3708,(R Z7798 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1287 93),Z4554,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z5419,Z2138,Z2138⟩,⟨Z2846,Z6586,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z711 80),Z3996,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1426,Z4755,Z1426,Z1426⟩,⟨Z2285,Z5613,Z2285,Z2285⟩,⟨(R Z3020 u63 63),(R Z6951 u104 104),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3283 64),Z7285,(R u65 Z115 65)⟩,⟨(R u84 Z1034 84),Z4175,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6034,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z3536,(R Z7635 u104 104),Z296⟩,⟨Z1192,Z4414,Z1192,Z1192⟩,⟨Z1936,Z5069,Z1936,Z1936⟩,⟨Z2734,Z6382,Z2734,Z2734⟩⟩,⟨⟨(R Z481 u12 12),Z3741,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1335,Z4611,Z1335,Z1335⟩,⟨(R Z2184 u98 98),Z5476,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2870,Z6662,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z805 80),Z4039,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1462 u76 76),Z4816,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2322 109),Z5719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3041,(R Z7009 u104 104),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3071 64),Z7107,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4075 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z4899,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z5780,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3373,Z7366,(R u84 Z177 84)⟩,⟨Z1108,Z4243,Z1108,Z1108⟩,⟨(R u103 Z1797 103),(R (R Z4996 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),Z6126,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3595,(R (R Z7689 u98 98) u104 104),(R u103 Z344 103)⟩,⟨(R Z1224 u20 20),Z4499,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2019 103),Z5180,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2780,(R Z6462 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z537 u12 12),Z3829,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1369,Z4699,Z1369,Z1369⟩,⟨Z2229,Z5536,Z2229,Z2229⟩,⟨Z2962,(R Z6829 u98 98),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3104 u128 128),(R Z7137 u104 104),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4102 u12 12) u76 76),Z936,Z936⟩,⟨(R u93 Z1535 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z5857,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z249,Z3451,(R Z7522 u98 98),Z249⟩,⟨Z1143,Z4350,Z1143,Z1143⟩,⟨Z1829,(R (R Z5016 u12 12) u76 76),Z1829,Z1829⟩,⟨(R Z2650 u20 20),(R Z6202 u104 104),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z378 u16 16),Z3647,(R Z7750 u98 98),(R Z378 u16 16)⟩,⟨Z1243,Z4535,Z1243,Z1243⟩,⟨(R Z2051 u39 39),Z5253,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2819 103),(R Z6534 u98 98),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3874,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1405,(R (R Z4738 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2254,Z5578,Z2254,Z2254⟩,⟨Z2989,Z6876,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7207 u104 104),(R Z87 u98 98)⟩,⟨(R u84 Z1022 84),Z4134,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4955 u12 12) u76 76),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2513 113),Z5982,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3495,Z7575,Z282⟩,⟨Z1171,Z4386,Z1171,Z1171⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5043 u12 12) u76 76),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u84 Z2672 84),Z6274,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R Z7805 u104 104),(R u65 Z434 65)⟩,⟨Z1307,Z4578,Z1307,Z1307⟩,⟨Z2152,Z5426,Z2152,Z2152⟩,⟨Z2850,(R Z6606 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z715,Z4010,Z715,Z715⟩,⟨(R (R Z1438 u12 12) u20 20),Z4775,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2293 u76 76),Z5635,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3024 u63 63),Z6973,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z7323,(R u65 Z125 65)⟩,⟨(R u84 Z1038 84),Z4182,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4974 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6054,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3545,Z7640,Z300⟩,⟨Z1197,Z4442,Z1197,Z1197⟩,⟨Z1945,Z5097,Z1945,Z1945⟩,⟨Z2754,Z6402,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3760,Z495,Z495⟩,⟨Z1345,Z4616,Z1345,Z1345⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨(R Z2888 u128 128),Z6681,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4044,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1477 29),Z4829,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z5734,Z2329,Z2329⟩,⟨Z3049,Z7017,Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3082,Z7111,(R u65 Z23 65)⟩,⟨Z901,(R (R Z4080 u12 12) u76 76),Z901,Z901⟩,⟨(R u29 Z1507 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5797,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3385,(R Z7372 u104 104),(R Z189 u76 76)⟩,⟨Z1117,Z4314,Z1117,Z1117⟩,⟨Z1815,(R (R Z5000 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6142,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3617,(R Z7706 u104 104),Z353⟩,⟨Z1229,Z4504,Z1229,Z1229⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5188,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2784,Z6478,Z2784,Z2784⟩⟩,⟨⟨Z556,Z3849,Z556,Z556⟩,⟨Z1380,Z4711,Z1380,Z1380⟩,⟨(R Z2236 u111 111),Z5542,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2973,Z6836,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z7143,(R u1 Z40 1)⟩,⟨(R Z959 u20 20),(R (R Z4107 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z5864,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z262,Z3456,Z7532,Z262⟩,⟨Z1147,Z4355,Z1147,Z1147⟩,⟨Z1833,(R (R Z5022 u12 12) u76 76),Z1833,Z1833⟩,⟨(R Z2654 u20 20),Z6222,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z382,Z3672,(R Z7769 u104 104),Z382⟩,⟨Z1247,Z4540,Z1247,Z1247⟩,⟨(R u109 Z2110 109),Z5273,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z6550 u98 98),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z671,Z3892,Z671,Z671⟩,⟨Z1409,(R (R Z4742 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2269,Z5584,Z2269,Z2269⟩,⟨Z2993,Z6905,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3275 64),Z7235,(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),Z4146,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u64 Z1624 64),(R (R Z4960 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),(R Z5998 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z3501,(R Z7590 u98 98),Z288⟩,⟨Z1177,Z4401,Z1177,Z1177⟩,⟨Z1871,(R (R Z5048 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2681,Z6354,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3726,Z7835,(R u65 Z447 65)⟩,⟨Z1318,Z4599,Z1318,Z1318⟩,⟨Z2159,Z5439,Z2159,Z2159⟩,⟨(R u64 Z2855 64),(R Z6622 u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z742,Z4015,Z742,Z742⟩,⟨Z1443,Z4802,Z1443,Z1443⟩,⟨(R u45 Z2300 45),Z5648,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3030 127),Z6985,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,(R Z7335 u104 104),(R u65 Z129 65)⟩,⟨Z1042,Z4198,Z1042,Z1042⟩,⟨Z1729,(R (R Z4979 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z6066,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3564,(R Z7645 u98 98),Z314⟩,⟨Z1203,Z4455,Z1203,Z1203⟩,⟨Z1949,Z5121,Z1949,Z1949⟩,⟨Z2768,(R Z6418 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u76 76),Z3773,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1349,Z4662,Z1349,Z1349⟩,⟨Z2209,Z5501,Z2209,Z2209⟩,⟨(R (R Z2892 u104 104) u128 128),Z6694,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4052 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1486 93),Z4840,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5740,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3059 64),Z7029,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3064 64),Z7083,(R u1 Z5 1)⟩,⟨(R u80 Z827 80),(R (R Z4063 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1493 93),Z4862,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z5747,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3339,Z7344,(R Z163 u12 12)⟩,⟨(R u93 Z1082 93),Z4219,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R Z4986 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3581,Z7657,(R Z325 u39 39)⟩,⟨Z1211,Z4471,Z1211,Z1211⟩,⟨(R (R Z1972 u98 98) u104 104),Z5142,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2773,Z6438,Z2773,Z2773⟩⟩,⟨⟨(R Z511 u76 76),Z3799,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1356,Z4679,Z1356,Z1356⟩,⟨Z2215,Z5522,Z2215,Z2215⟩,⟨(R u113 Z2928 113),(R Z6740 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3093,(R Z7120 u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),(R (R Z4087 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1528 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z5809,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3401,Z7501,(R u65 Z221 65)⟩,⟨Z1124,Z4328,Z1124,Z1124⟩,⟨Z1822,(R (R Z5007 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6162,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3633,(R (R Z7733 u98 98) u104 104),Z360⟩,⟨Z1235,Z4516,Z1235,Z1235⟩,⟨Z2044,Z5225,Z2044,Z2044⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6502 u104 104),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3855,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,Z4722,Z1395,Z1395⟩,⟨Z2242,Z5554,Z2242,Z2242⟩,⟨Z2982,(R Z6848 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3205 u125 125) u128 128),(R Z7150 u104 104),(R u1 Z45 1)⟩,⟨Z988,(R (R Z4114 u12 12) u76 76),Z988,Z988⟩,⟨(R u29 Z1567 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5935,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z3464,(R Z7543 u104 104),Z268⟩,⟨Z1158,Z4362,Z1158,Z1158⟩,⟨Z1838,(R (R Z5027 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u84 Z2664 84),Z6246,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z391,Z3689,Z7776,Z391⟩,⟨(R u29 Z1267 29),Z4547,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),Z5305,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6574,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z708 80),Z3990,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1414,(R (R Z4748 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2276,Z5605,Z2276,Z2276⟩,⟨Z2998,Z6927,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3280 64),(R Z7257 u104 104),(R u1 Z102 1)⟩,⟨(R u84 Z1031 84),Z4170,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u80 Z1646 80),(R (R Z4966 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),Z6018,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3528,Z7625,Z293⟩,⟨Z1187,Z4408,Z1187,Z1187⟩,⟨Z1924,Z5060,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z6370 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨Z1327,Z4607,Z1327,Z1327⟩,⟨Z2175,Z5464,Z2175,Z2175⟩,⟨(R u64 Z2860 64),Z6646,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4035,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1452,Z4810,Z1452,Z1452⟩,⟨(R u109 Z2314 109),Z5700,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R Z6996 u98 98),Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3068,Z7098,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4070 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z4886,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z5757,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3355,(R Z7355 u98 98),(R (R Z167 u12 12) u20 20)⟩,⟨Z1098,Z4238,Z1098,Z1098⟩,⟨Z1789,(R (R Z4991 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3591,Z7679,(R u103 Z335 103)⟩,⟨Z1221,Z4490,Z1221,Z1221⟩,⟨(R (R Z1976 u98 98) u104 104),Z5160,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2777,Z6451,Z2777,Z2777⟩⟩,⟨⟨Z531,Z3823,Z531,Z531⟩,⟨Z1360,Z4695,Z1360,Z1360⟩,⟨Z2223,Z5528,Z2223,Z2223⟩,⟨Z2946,(R Z6798 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3100 u128 128),Z7125,(R u65 Z32 65)⟩,⟨Z926,(R (R Z4098 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1532 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),Z5845,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3424,Z7507,(R u65 Z233 65)⟩,⟨Z1137,Z4336,Z1137,Z1137⟩,⟨Z1826,(R (R Z5012 u12 12) u76 76),Z1826,Z1826⟩,⟨Z2628,Z6186,Z2628,Z2628⟩⟩,⟨⟨Z369,Z3642,(R (R Z7742 u98 98) u104 104),Z369⟩,⟨(R u84 Z1240 84),Z4527,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2048,Z5240,Z2048,Z2048⟩,⟨(R u127 Z2815 127),Z6518,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3866,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1402,(R (R Z4734 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2247,Z5573,Z2247,Z2247⟩,⟨Z2986,(R Z6857 u104 104),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3209 u125 125),Z7160,(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),Z4130,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4952 u12 12) u76 76),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2510 113),Z5966,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3489,(R Z7568 u98 98),Z276⟩,⟨Z1167,Z4379,Z1167,Z1167⟩,⟨Z1854,(R (R Z5039 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u84 Z2669 84),Z6258,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z406,Z3710,(R Z7799 u104 104),Z406⟩,⟨(R u93 Z1292 93),Z4556,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z5420,Z2145,Z2145⟩,⟨Z2847,Z6590,Z2847,Z2847⟩⟩,⟨⟨(R u80 Z712 80),Z4006,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4758,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2290 u76 76),Z5620,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3021 u63 63),Z6954,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3284 64),Z7311,(R u65 Z116 65)⟩,⟨(R u84 Z1035 84),Z4178,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4970 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6038,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z3538,Z7636,Z297⟩,⟨Z1193,Z4422,Z1193,Z1193⟩,⟨Z1937,Z5070,Z1937,Z1937⟩,⟨Z2748,Z6386,Z2748,Z2748⟩⟩,⟨⟨(R Z483 u12 12),Z3756,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1336,Z4612,Z1336,Z1336⟩,⟨(R Z2186 u98 98),Z5477,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2873,Z6666,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z806 80),Z4040,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1469 29),Z4817,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z5721,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3042 127),(R Z7011 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3072,(R Z7108 u98 98),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4076 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),Z4901,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z5781,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3375,Z7368,(R u84 Z179 84)⟩,⟨Z1111,Z4244,Z1111,Z1111⟩,⟨(R u103 Z1798 103),(R (R Z4997 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R Z6130 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3613,(R Z7690 u98 98),(R u103 Z345 103)⟩,⟨(R Z1226 u20 20),Z4500,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2022 103),Z5183,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2781,Z6466,Z2781,Z2781⟩⟩,⟨⟨Z550,Z3830,Z550,Z550⟩,⟨Z1370,Z4702,Z1370,Z1370⟩,⟨Z2230,Z5537,Z2230,Z2230⟩,⟨Z2965,Z6830,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u29 Z3115 29) 45),Z7138,(R u1 Z37 1)⟩,⟨Z954,(R (R Z4103 u12 12) u76 76),Z954,Z954⟩,⟨(R u93 Z1536 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),Z5858,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z255,Z3452,(R (R Z7523 u98 98) u104 104),Z255⟩,⟨Z1144,Z4351,Z1144,Z1144⟩,⟨Z1830,(R (R Z5017 u12 12) u76 76),Z1830,Z1830⟩,⟨(R Z2651 u20 20),Z6210,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z379 u16 16),Z3649,(R Z7751 u98 98),(R Z379 u16 16)⟩,⟨(R u84 Z1244 84),Z4536,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2053 u39 39),Z5264,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R (R Z6538 u98 98) u104 104),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3875,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,(R (R Z4739 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2259,Z5579,Z2259,Z2259⟩,⟨Z2990,Z6889,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z88,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7212,Z88⟩,⟨(R u84 Z1023 84),Z4135,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4956 u12 12) u76 76),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2514 113),Z5986,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3496,Z7576,Z285⟩,⟨Z1172,Z4388,Z1172,Z1172⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5044 u12 12) u76 76),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u84 Z2673 84),Z6278,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7806 u104 104),(R u65 Z440 65)⟩,⟨Z1310,Z4579,Z1310,Z1310⟩,⟨Z2156,Z5427,Z2156,Z2156⟩,⟨(R u64 Z2851 64),(R Z6610 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z722,Z4011,Z722,Z722⟩,⟨(R (R Z1439 u12 12) u20 20),Z4799,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2294 u76 76),Z5643,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u127 Z3026 127),(R Z6974 u104 104),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,(R Z7324 u104 104),(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),Z4183,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4975 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6055,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z303,Z3546,Z7641,Z303⟩,⟨Z1198,Z4443,Z1198,Z1198⟩,⟨Z1946,Z5100,Z1946,Z1946⟩,⟨Z2762,Z6406,Z2762,Z2762⟩⟩,⟨⟨Z502,Z3761,Z502,Z502⟩,⟨Z1346,Z4651,Z1346,Z1346⟩,⟨Z2197,Z5496,Z2197,Z2197⟩,⟨(R Z2889 u104 104),Z6682,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4049 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1483 29),Z4834,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5735,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,Z7019,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3086,Z7112,(R u65 Z24 65)⟩,⟨(R Z904 u20 20),(R (R Z4082 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2381,Z5803,Z2381,Z2381⟩⟩,⟨⟨Z194,Z3386,(R Z7373 u104 104),Z194⟩,⟨Z1118,Z4316,Z1118,Z1118⟩,⟨Z1818,(R (R Z5002 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6146,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3618,(R Z7707 u104 104),Z354⟩,⟨Z1230,Z4506,Z1230,Z1230⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5209,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2785,Z6482,Z2785,Z2785⟩⟩,⟨⟨Z557,Z3850,Z557,Z557⟩,⟨Z1381,Z4712,Z1381,Z1381⟩,⟨(R Z2237 u111 111),Z5544,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2975,(R Z6839 u98 98),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3169 64),(R Z7145 u104 104),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4108 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),Z5866,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z263,Z3458,(R Z7539 u104 104),Z263⟩,⟨Z1148,Z4356,Z1148,Z1148⟩,⟨Z1834,(R (R Z5023 u12 12) u76 76),Z1834,Z1834⟩,⟨Z2660,Z6226,Z2660,Z2660⟩⟩,⟨⟨(R u80 Z384 80),Z3674,(R Z7770 u104 104),(R u80 Z384 80)⟩,⟨Z1251,Z4542,Z1251,Z1251⟩,⟨(R u109 Z2115 109),Z5299,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),(R Z6554 u98 98),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z3973 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1410,(R (R Z4744 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2270,Z5588,Z2270,Z2270⟩,⟨Z2994,(R Z6907 u98 98),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3276 64),(R Z7248 u98 98),(R u1 Z92 1)⟩,⟨(R u84 Z1027 84),Z4152,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1627 u16 16),(R (R Z4961 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6002,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3503,(R Z7597 u104 104),Z289⟩,⟨Z1180,Z4402,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5049 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6355,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,Z7844,(R u65 Z452 65)⟩,⟨Z1321,Z4602,Z1321,Z1321⟩,⟨Z2161,Z5441,Z2161,Z2161⟩,⟨Z2856,Z6630,Z2856,Z2856⟩⟩,⟨⟨(R Z745 u16 16),Z4016,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u84 Z1444 84),Z4803,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2303 45),Z5669,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3031 127),Z6986,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,Z7336,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4203,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1734,(R (R Z4980 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z6070 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z3566,(R Z7647 u98 98),Z317⟩,⟨Z1204,Z4456,Z1204,Z1204⟩,⟨Z1950,Z5122,Z1950,Z1950⟩,⟨Z2769,Z6422,Z2769,Z2769⟩⟩,⟨⟨(R Z507 u76 76),Z3793,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1352,Z4663,Z1352,Z1352⟩,⟨Z2210,Z5503,Z2210,Z2210⟩,⟨Z2893,Z6713,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4054 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1487 93),Z4855,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5741,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3060,Z7047,Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3065 64),Z7086,(R u1 Z8 1)⟩,⟨(R u80 (R Z828 u76 76) 80),(R (R Z4064 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1494 93),Z4864,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z5748,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3351,(R Z7345 u104 104),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),Z4227,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1786 u39 39),(R (R Z4987 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2577 49),Z6090,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3585,(R Z7660 u104 104),(R Z326 u39 39)⟩,⟨Z1215,Z4472,Z1215,Z1215⟩,⟨(R (R Z1973 u98 98) u104 104),Z5145,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2774,Z6442,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1357,Z4683,Z1357,Z1357⟩,⟨Z2217,Z5523,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z6754 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3094,Z7121,(R u65 Z29 65)⟩,⟨(R u84 Z922 84),(R (R Z4094 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1529 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2452 64),Z5811,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3405,Z7503,(R u65 Z226 65)⟩,⟨Z1133,Z4330,Z1133,Z1133⟩,⟨Z1823,(R (R Z5008 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z6170,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z3635,(R Z7734 u98 98),Z363⟩,⟨Z1237,Z4518,Z1237,Z1237⟩,⟨Z2045,Z5226,Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z6506,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z563 u76 76),Z3856,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1396,Z4723,Z1396,Z1396⟩,⟨Z2243,Z5555,Z2243,Z2243⟩,⟨Z2983,Z6849,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3206 u125 125) u128 128),Z7152,(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),(R (R Z4115 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z5954,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z269,Z3465,(R Z7544 u104 104),Z269⟩,⟨Z1160,Z4364,Z1160,Z1160⟩,⟨Z1839,(R (R Z5036 u12 12) u76 76),Z1839,Z1839⟩,⟨Z2665,Z6247,Z2665,Z2665⟩⟩,⟨⟨(R u80 Z393 80),Z3690,Z7789,(R u80 Z393 80)⟩,⟨(R u93 Z1281 93),Z4548,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5307,Z2133,Z2133⟩,⟨Z2844,Z6578,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z709 80),Z3992,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1417,(R (R Z4749 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2279,Z5606,Z2279,Z2279⟩,⟨Z2999,Z6947,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3281 64),(R Z7265 u104 104),(R u1 Z103 1)⟩,⟨(R u84 Z1032 84),Z4172,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u80 Z1649 80),(R (R Z4967 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2524 49),Z6022,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z3531,(R Z7633 u98 98),Z294⟩,⟨Z1190,Z4410,Z1190,Z1190⟩,⟨Z1925,Z5067,Z1925,Z1925⟩,⟨(R u113 Z2720 113),Z6374,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,⟨Z1329,Z4608,Z1329,Z1329⟩,⟨Z2178,Z5469,Z2178,Z2178⟩,⟨Z2863,Z6654,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z756 80),Z4036,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u84 Z1454 84),Z4814,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2315 109),Z5713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3037 127),(R Z7001 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3069 64),(R Z7099 u104 104),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4071 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z4890,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5770,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3357,(R Z7362 u104 104),(R u84 Z173 84)⟩,⟨Z1105,Z4239,Z1105,Z1105⟩,⟨(R Z1791 u39 39),(R (R Z4992 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z6118,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3593,Z7680,(R u103 Z336 103)⟩,⟨(R Z1222 u20 20),Z4495,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2015 103),Z5173,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R Z6454 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R Z533 u12 12),Z3824,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1362,Z4696,Z1362,Z1362⟩,⟨Z2224,Z5529,Z2224,Z2224⟩,⟨Z2958,(R Z6821 u104 104),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3101 u128 128),(R Z7128 u98 98),(R u65 Z34 65)⟩,⟨Z927,(R (R Z4099 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1533 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z5854,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3427,Z7509,Z244⟩,⟨Z1140,Z4343,Z1140,Z1140⟩,⟨Z1827,(R (R Z5014 u12 12) u76 76),Z1827,Z1827⟩,⟨Z2640,(R Z6194 u98 98),Z2640,Z2640⟩⟩,⟨⟨Z372,Z3644,(R Z7748 u98 98),Z372⟩,⟨Z1241,Z4531,Z1241,Z1241⟩,⟨Z2049,Z5241,Z2049,Z2049⟩,⟨(R u103 Z2816 103),Z6522,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3868,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1403,(R (R Z4736 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2248,Z5574,Z2248,Z2248⟩,⟨Z2987,Z6863,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3255 127),Z7165,(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),Z4131,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z5974,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3491,(R Z7570 u104 104),Z277⟩,⟨Z1169,Z4382,Z1169,Z1169⟩,⟨Z1864,(R (R Z5040 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u84 Z2670 84),(R Z6262 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3712,(R Z7800 u104 104),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z4575,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5421,Z2150,Z2150⟩,⟨(R u64 Z2848 64),Z6594,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z713 80),Z4007,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1435 u20 20),Z4764,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R Z2291 u76 76),Z5621,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3022 u63 63),Z6956,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R Z3286 u63 63) 64),(R Z7312 u104 104),(R u65 Z117 65)⟩,⟨(R u84 Z1036 84),Z4179,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4972 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6046,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,Z3540,Z7638,Z298⟩,⟨Z1195,Z4423,Z1195,Z1195⟩,⟨Z1940,Z5089,Z1940,Z1940⟩,⟨Z2749,Z6390,Z2749,Z2749⟩⟩,⟨⟨Z491,Z3758,Z491,Z491⟩,⟨Z1337,Z4614,Z1337,Z1337⟩,⟨(R Z2187 u98 98),Z5478,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2879,Z6674,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z807 80),Z4042,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1470 29),Z4822,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z5722,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3043 127),(R Z7013 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3080,Z7109,(R u65 Z21 65)⟩,⟨Z883,(R (R Z4078 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1505 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5784,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3378,(R Z7370 u104 104),(R u84 Z183 84)⟩,⟨Z1114,Z4246,Z1114,Z1114⟩,⟨(R u103 Z1808 103),(R (R Z4998 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z6134,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3614,(R Z7697 u104 104),(R u103 Z346 103)⟩,⟨(R Z1227 u20 20),Z4502,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5184,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2782,Z6470,Z2782,Z2782⟩⟩,⟨⟨Z551,Z3843,Z551,Z551⟩,⟨Z1374,Z4703,Z1374,Z1374⟩,⟨Z2231,Z5538,Z2231,Z2231⟩,⟨Z2967,(R Z6831 u104 104),Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3124 29) 45),Z7139,(R u1 Z38 1)⟩,⟨(R Z957 u20 20),(R (R Z4104 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1552,(R (R Z4924 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u49 Z2494 49),Z5860,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z260,Z3454,(R Z7524 u98 98),Z260⟩,⟨Z1145,Z4352,Z1145,Z1145⟩,⟨Z1831,(R (R Z5018 u12 12) u76 76),Z1831,Z1831⟩,⟨(R Z2652 u20 20),Z6214,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z380,Z3651,(R Z7752 u98 98),Z380⟩,⟨(R u84 Z1245 84),Z4538,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2055 u39 39),Z5265,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u127 Z2822 127),(R Z6542 u98 98),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3879,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R (R Z4740 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2265 u12 12),Z5581,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2991,(R Z6893 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7215,(R u1 Z89 1)⟩,⟨(R u84 Z1024 84),Z4136,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z4957 u12 12) u76 76),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2515 113),(R Z5990 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3498,(R Z7588 u98 98),Z286⟩,⟨Z1173,Z4394,Z1173,Z1173⟩,⟨(R Z1868 u98 98),(R (R Z5045 u12 12) u76 76),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u84 Z2674 84),Z6350,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z7810 u104 104),(R u65 Z441 65)⟩,⟨Z1315,Z4584,Z1315,Z1315⟩,⟨Z2157,Z5436,Z2157,Z2157⟩,⟨Z2853,(R Z6614 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z724,Z4012,Z724,Z724⟩,⟨Z1440,Z4800,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z5644,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,Z6977,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7332,(R u65 Z127 65)⟩,⟨(R u84 Z1040 84),Z4184,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4976 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6058,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z306,Z3547,(R Z7643 u98 98),Z306⟩,⟨Z1199,Z4447,Z1199,Z1199⟩,⟨Z1947,Z5109,Z1947,Z1947⟩,⟨Z2763,(R Z6410 u98 98),Z2763,Z2763⟩⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨Z1347,Z4655,Z1347,Z1347⟩,⟨Z2198,Z5499,Z2198,Z2198⟩,⟨(R (R Z2890 u104 104) u128 128),Z6683,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4050 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1484 93),Z4835,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5736,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3056,Z7024,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3087,Z7113,(R u65 Z25 65)⟩,⟨(R Z906 u20 20),(R (R Z4083 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1509 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z5805,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3392,Z7390,(R u1 Z195 1)⟩,⟨Z1119,Z4319,Z1119,Z1119⟩,⟨Z1819,(R (R Z5003 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6150,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3619,(R Z7709 u104 104),Z356⟩,⟨Z1231,Z4507,Z1231,Z1231⟩,⟨Z2041,Z5216,Z2041,Z2041⟩,⟨Z2786,Z6486,Z2786,Z2786⟩⟩,⟨⟨(R Z559 u76 76),Z3852,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1383,Z4714,Z1383,Z1383⟩,⟨(R Z2238 u111 111),Z5546,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2976,(R (R Z6840 u98 98) u104 104),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3183,(R Z7146 u104 104),(R u1 Z42 1)⟩,⟨Z962,(R (R Z4110 u12 12) u76 76),Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),Z5869,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z265,Z3460,(R Z7540 u104 104),Z265⟩,⟨Z1149,Z4358,Z1149,Z1149⟩,⟨Z1835,(R (R Z5024 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u84 Z2661 84),Z6238,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z385,Z3675,(R Z7771 u104 104),Z385⟩,⟨Z1254,Z4543,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5300,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z6558 u98 98),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z3974 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1411,(R (R Z4745 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2271,Z5594,Z2271,Z2271⟩,⟨Z2995,(R Z6909 u104 104),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3277 64),(R (R Z7249 u98 98) u104 104),(R u1 Z99 1)⟩,⟨(R u84 Z1028 84),Z4154,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1638 80),(R (R Z4962 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z6006,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3505,Z7598,Z290⟩,⟨Z1181,Z4403,Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R (R Z5051 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3730,Z7846,Z455⟩,⟨Z1322,Z4603,Z1322,Z1322⟩,⟨Z2165,Z5449,Z2165,Z2165⟩,⟨(R u64 Z2857 64),Z6634,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4027,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1446,Z4804,Z1446,Z1446⟩,⟨(R u45 Z2306 45),Z5693,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3032 127),Z6987,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨Z141,Z3333,Z7338,Z141⟩,⟨(R u93 Z1070 93),Z4206,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R (R Z4981 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6074,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z321,Z3572,(R Z7652 u104 104),Z321⟩,⟨Z1205,Z4458,Z1205,Z1205⟩,⟨Z1960,Z5123,Z1960,Z1960⟩,⟨Z2770,Z6426,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u76 76),Z3794,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1353,Z4666,Z1353,Z1353⟩,⟨Z2211,Z5511,Z2211,Z2211⟩,⟨(R u49 Z2895 49),Z6719,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4055 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1489 93),Z4856,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z5743,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,Z7056,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3066,(R Z7087 u104 104),(R u1 Z10 1)⟩,⟨(R u80 (R Z829 u76 76) 80),(R (R Z4066 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1496 93),Z4865,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z5750,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3352,Z7351,(R (R Z165 u12 12) u20 20)⟩,⟨Z1091,Z4231,Z1091,Z1091⟩,⟨(R Z1787 u39 39),(R (R Z4988 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),Z6094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3586,(R Z7662 u104 104),(R u103 Z330 103)⟩,⟨Z1216,Z4479,Z1216,Z1216⟩,⟨(R Z1974 u104 104),Z5148,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z6449,Z2775,Z2775⟩⟩,⟨⟨Z524,Z3818,Z524,Z524⟩,⟨Z1358,Z4687,Z1358,Z1358⟩,⟨Z2218,Z5526,Z2218,Z2218⟩,⟨(R u113 Z2934 113),Z6755,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3098,Z7122,(R u65 Z30 65)⟩,⟨(R u84 Z924 84),(R (R Z4095 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1530 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),Z5812,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3413,(R Z7504 u104 104),(R u65 Z227 65)⟩,⟨Z1134,Z4332,Z1134,Z1134⟩,⟨Z1824,(R (R Z5009 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6178,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3639,(R Z7735 u98 98),Z365⟩,⟨(R u84 Z1238 84),Z4519,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2046,Z5229,Z2046,Z2046⟩,⟨(R (R Z2812 u39 39) u63 63),Z6510,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z564,Z3857,Z564,Z564⟩,⟨Z1400,Z4724,Z1400,Z1400⟩,⟨Z2244,Z5567,Z2244,Z2244⟩,⟨Z2984,Z6850,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3207 u125 125) u128 128),Z7155,(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R (R Z4116 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z5958,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3467,Z7559,Z270⟩,⟨Z1161,Z4374,Z1161,Z1161⟩,⟨Z1852,(R (R Z5037 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u84 Z2667 84),Z6250,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u80 Z396 80),Z3691,(R Z7797 u104 104),(R u80 Z396 80)⟩,⟨(R u93 Z1286 93),Z4553,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5308,Z2136,Z2136⟩,⟨(R u64 Z2845 64),Z6582,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z710 80),Z3994,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1420,Z4753,Z1420,Z1420⟩,⟨Z2280,Z5608,Z2280,Z2280⟩,⟨Z3009,Z6948,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3282 64),(R Z7267 u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z1033 84),Z4174,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1654 u128 128),(R (R Z4968 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),Z6030,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z3533,Z7634,Z295⟩,⟨Z1191,Z4412,Z1191,Z1191⟩,⟨Z1935,Z5068,Z1935,Z1935⟩,⟨(R Z2731 u125 125),Z6378,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,⟨Z1330,Z4610,Z1330,Z1330⟩,⟨(R Z2183 u98 98),Z5475,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2867,Z6658,Z2867,Z2867⟩⟩,⟨⟨(R Z776 u111 111),Z4038,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u84 Z1457 84),Z4815,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2317 109),Z5718,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3038 127),Z7002,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3070 64),Z7101,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4074 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z4898,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z5774,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3359,Z7364,Z174⟩,⟨Z1107,Z4242,Z1107,Z1107⟩,⟨(R u103 Z1796 103),(R (R Z4993 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),Z6122,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3594,(R Z7688 u98 98),(R u103 Z341 103)⟩,⟨(R Z1223 u20 20),Z4498,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2016 103),Z5175,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,Z6458,Z2779,Z2779⟩⟩,⟨⟨(R Z536 u12 12),Z3825,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1368,Z4698,Z1368,Z1368⟩,⟨Z2225,Z5532,Z2225,Z2225⟩,⟨Z2959,Z6826,Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z35,(R Z3103 u128 128),(R (R Z7129 u98 98) u104 104),Z35⟩,⟨Z934,(R (R Z4100 u12 12) u76 76),Z934,Z934⟩,⟨(R u93 Z1534 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z5855,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3430,(R Z7514 u104 104),Z247⟩,⟨Z1142,Z4347,Z1142,Z1142⟩,⟨Z1828,(R (R Z5015 u12 12) u76 76),Z1828,Z1828⟩,⟨Z2645,Z6198,Z2645,Z2645⟩⟩,⟨⟨(R Z377 u16 16),Z3645,(R Z7749 u98 98),(R Z377 u16 16)⟩,⟨Z1242,Z4534,Z1242,Z1242⟩,⟨Z2050,Z5243,Z2050,Z2050⟩,⟨(R u127 Z2818 127),Z6526,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3873,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1404,(R (R Z4737 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2250,Z5577,Z2250,Z2250⟩,⟨Z2988,Z6866,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7203,(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4132,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1591 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z5978,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3493,Z7571,Z281⟩,⟨Z1170,Z4384,Z1170,Z1170⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5042 u12 12) u76 76),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2671,Z6270,Z2671,Z2671⟩⟩,⟨⟨Z429,Z3715,(R Z7801 u104 104),Z429⟩,⟨Z1304,Z4576,Z1304,Z1304⟩,⟨Z2151,Z5425,Z2151,Z2151⟩,⟨(R u64 Z2849 64),(R Z6602 u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z714,Z4008,Z714,Z714⟩,⟨(R (R Z1437 u12 12) u20 20),Z4765,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2292 u76 76),Z5633,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3023,Z6971,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z7320,(R u65 Z118 65)⟩,⟨(R u84 Z1037 84),Z4180,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4973 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6050,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z3542,Z7639,Z299⟩,⟨Z1196,Z4435,Z1196,Z1196⟩,⟨Z1943,Z5096,Z1943,Z1943⟩,⟨Z2750,Z6394,Z2750,Z2750⟩⟩,⟨⟨Z492,Z3759,Z492,Z492⟩,⟨Z1342,Z4615,Z1342,Z1342⟩,⟨(R Z2188 u98 98),Z5479,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6678,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z811 80),Z4043,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1474 29),Z4827,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5733,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u127 Z3044 127),Z7016,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3081,(R Z7110 u104 104),(R u65 Z22 65)⟩,⟨Z900,(R (R Z4079 u12 12) u76 76),Z900,Z900⟩,⟨(R u29 Z1506 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5786,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3382,(R Z7371 u104 104),(R u84 Z186 84)⟩,⟨Z1116,Z4247,Z1116,Z1116⟩,⟨(R u103 Z1809 103),(R (R Z4999 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),(R Z6138 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z3615,(R Z7705 u104 104),Z347⟩,⟨(R u84 Z1228 84),Z4503,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5185,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2783,Z6474,Z2783,Z2783⟩⟩,⟨⟨Z554,Z3847,Z554,Z554⟩,⟨Z1375,Z4710,Z1375,Z1375⟩,⟨Z2235,Z5539,Z2235,Z2235⟩,⟨Z2970,Z6833,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3125 29) 45),Z7141,(R u1 Z39 1)⟩,⟨(R Z958 u20 20),(R (R Z4106 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1553,(R (R Z4925 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z5863,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z261,Z3455,(R Z7531 u104 104),Z261⟩,⟨Z1146,Z4354,Z1146,Z1146⟩,⟨Z1832,(R (R Z5019 u12 12) u76 76),Z1832,Z1832⟩,⟨(R Z2653 u20 20),Z6218,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u80 Z381 80),Z3656,(R Z7761 u98 98),(R u80 Z381 80)⟩,⟨(R u84 Z1246 84),Z4539,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u45 Z2084 45),Z5272,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),(R Z6546 u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3881,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,(R (R Z4741 u12 12) u76 76),Z1408,Z1408⟩,⟨(R Z2266 u12 12),Z5582,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2992,Z6904,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7233,(R u1 Z90 1)⟩,⟨(R u84 Z1025 84),Z4143,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1606,(R (R Z4959 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5994,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,Z3500,(R (R Z7589 u98 98) u104 104),Z287⟩,⟨Z1174,Z4399,Z1174,Z1174⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5047 u12 12) u76 76),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2675,Z6353,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z7825,(R u65 Z446 65)⟩,⟨Z1316,Z4595,Z1316,Z1316⟩,⟨Z2158,Z5437,Z2158,Z2158⟩,⟨(R u64 Z2854 64),(R Z6618 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z741,Z4013,Z741,Z741⟩,⟨(R u84 Z1441 84),Z4801,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2299 45),Z5645,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3029,Z6979,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3324,Z7334,(R u65 Z128 65)⟩,⟨(R u84 Z1041 84),Z4194,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1723,(R (R Z4977 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6062 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z3550,(R (R Z7644 u98 98) u104 104),Z308⟩,⟨Z1201,Z4454,Z1201,Z1201⟩,⟨Z1948,Z5118,Z1948,Z1948⟩,⟨Z2764,Z6414,Z2764,Z2764⟩⟩,⟨⟨Z505,Z3767,Z505,Z505⟩,⟨Z1348,Z4659,Z1348,Z1348⟩,⟨Z2199,Z5500,Z2199,Z2199⟩,⟨(R (R Z2891 u104 104) u128 128),Z6690,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4051 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1485 93),Z4839,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5739,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3057 64),Z7028,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3088,Z7115,(R u65 Z26 65)⟩,⟨(R Z907 u20 20),(R (R Z4084 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1510 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z5807,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3393,Z7489,(R u1 Z206 1)⟩,⟨Z1120,Z4326,Z1120,Z1120⟩,⟨Z1820,(R (R Z5005 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6154,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3620,(R Z7710 u104 104),Z357⟩,⟨(R u84 Z1232 84),Z4514,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2042,Z5217,Z2042,Z2042⟩,⟨Z2787,(R Z6494 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R Z560 u76 76),Z3853,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1386,Z4715,Z1386,Z1386⟩,⟨(R Z2240 u111 111),Z5547,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2978,(R Z6841 u98 98),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3201,(R Z7148 u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R (R Z4111 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2503 49),Z5879,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z266,Z3462,(R Z7541 u104 104),Z266⟩,⟨Z1154,Z4359,Z1154,Z1154⟩,⟨Z1836,(R (R Z5025 u12 12) u76 76),Z1836,Z1836⟩,⟨Z2662,Z6242,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z387 80),Z3677,(R Z7772 u104 104),(R u80 Z387 80)⟩,⟨(R u29 Z1255 29),Z4544,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5303,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2831 127),(R Z6562 u98 98),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z3975 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,(R (R Z4746 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2273,Z5601,Z2273,Z2273⟩,⟨Z2996,Z6911,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3278 64),(R Z7250 u98 98),(R u1 Z100 1)⟩,⟨(R u84 Z1029 84),Z4155,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1640 80),(R (R Z4963 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2521 113),Z6010,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3506,(R Z7605 u104 104),Z291⟩,⟨Z1184,Z4406,Z1184,Z1184⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5052 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6362 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3732,Z459,Z459⟩,⟨Z1323,Z4604,Z1323,Z1323⟩,⟨Z2166,Z5458,Z2166,Z2166⟩,⟨(R u64 Z2858 64),Z6638,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4030,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u84 Z1448 84),Z4806,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2307 45),Z5694,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3033,(R Z6992 u98 98),Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z148,Z3335,Z7340,Z148⟩,⟨(R u93 Z1076 93),Z4210,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R (R Z4982 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6078,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3575,Z7653,(R Z322 u39 39)⟩,⟨Z1209,Z4459,Z1209,Z1209⟩,⟨Z1970,Z5132,Z1970,Z1970⟩,⟨Z2771,Z6430,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u76 76),Z3795,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1354,Z4667,Z1354,Z1354⟩,⟨Z2212,Z5515,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R Z6723 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4056 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1490 93),Z4857,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z5744,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3062,(R Z7060 u104 104),Z3062,Z3062⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39582 ok39582)
