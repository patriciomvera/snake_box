import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s30782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 1360147563759878158) (lf 136350381572180) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 140753998102536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 3211601) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 136350985551916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 138004279394312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 882795692287361060) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 16912449620) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 140747555692566) (lf 17114587351) (lf 17114587351)) (node (lf 8121147497) (lf 9076897092324469669996) (lf 8121147497) (lf 8121147497))) (node (node (lf 88859811120685952352403462) (lf 819744752982736926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7379472340983537303592) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463)) (lf 141304359002353))) (node (node (node (lf 1204363) (lf 3391789) (lf 1204363) (lf 1204363)) (node (lf 1974447) (lf 109961632350236) (lf 1974447) (lf 1974447)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 140753326931980) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5570207763) (lf 3514795) (lf 5570207763) (lf 5570207763)) (node (lf 11437233557518980268054) (lf 105565196386356) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778333) (lf 127553751547916) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 7231952430489609371686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15100797085) (lf 12215148598) (lf 15100797085) (lf 15100797085)) (node (lf 2056347) (lf 139654889193596) (lf 2056347) (lf 2056347)) (node (lf 942187) (lf 1130504672680280102) (lf 942187) (lf 942187)) (lf 136905641238713)) (node (node (lf 31338833158153) (lf 1144006675268616232) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 9298059825442386935848) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820872) (lf 140754334580840) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 9482770506747171569856))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 112160789856286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 1080976068271833164) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 8560027921910960783380) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 698140415546802196) (lf 2056403) (lf 2056403)) (node (lf 69826975260759) (lf 7305793459875714990136) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 7527136358968959959068) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1130511270958104632) (lf 7047258181) (lf 7047258181)) (lf 68727329366077)) (node (node (lf 15637881001) (lf 98966985932852) (lf 15637881001) (lf 15637881001)) (node (lf 118210990497927) (lf 9297969755648862617644) (lf 118210990497927) (lf 118210990497927)) (node (lf 8855486620552901755048) (lf 140747420631048) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 117659019165736) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 10401988616) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 6789149499130388987926) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 123158724870216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101305037) (lf 140754333892628) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 9076861041537218084932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 774704902311346204) (lf 125905692565637) (lf 125905692565637)) (node (lf 9371810785588483047582) (lf 9150666010240467468316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547845) (lf 138001863278660) (lf 16443547845) (lf 16443547845)) (lf 9335178535360133824700)) (node (node (lf 11068316684945203691532) (lf 1080969474624847936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 8855446056262632734764) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930661) (lf 101160438923272) (lf 68727060930661) (lf 68727060930661)) (lf 3424531)))) (node (node (node (node (lf 90119) (lf 3260709) (lf 90119) (lf 90119)) (node (lf 12819226791) (lf 1144031964036055126) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 1116991671688134708) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1071938082556772364) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797121271134789642) (lf 3277145) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 138004682096648) (lf 5839167561) (lf 5839167561)) (node (lf 68727329415253) (lf 1044925280483409956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164998020038606868) (lf 10469531676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 136353804124246) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 828752501791981604) (lf 17114587295) (lf 17114587295)) (lf 66528306077753)) (node (node (lf 6715398561535624495238) (lf 1144003926154002462) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 8264925063722461151272) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 138004547862608) (lf 16577847527) (lf 16577847527)) (lf 141304358969569))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 1581229) (lf 123155772080156) (lf 1581229) (lf 1581229)) (node (lf 129756131049668) (lf 9371864829330008408128) (lf 129756131049668) (lf 129756131049668)) (node (lf 69826572574823) (lf 140748494503950) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 3228003) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 134150821412876) (lf 778267) (lf 778267)) (node (lf 139104933028021) (lf 1153022670817132582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843357) (lf 13422362691) (lf 1843357) (lf 1843357)) (node (lf 4362575917) (lf 9371657643955939688476) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 137999850012710) (lf 1990885) (lf 1990885)) (lf 1153058410315284664)) (node (node (lf 10920940896786378440740) (lf 94568939421740) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 918844288368394372) (lf 9298077839840896450600) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 1108015261108060268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 131951999451166) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884082760) (lf 9150666036628746534988) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114718383) (lf 747678907372978196) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966516703378) (lf 3482023) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113039213253971786519593014) (lf 1153049060304551992) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 55528894341157) (lf 16107044931) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091037) (lf 9371846795140289593372) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605)) (lf 14020088513050138345532)) (node (node (lf 3020251147) (lf 100066497560630) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 8265006130714777223212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 140747554865160) (lf 1925227) (lf 1925227)) (lf 3211529))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 138549740404776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 137998775795720) (lf 7986667591) (lf 7986667591)) (node (lf 141303419347177) (lf 1153029266813255702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353181) (lf 828747553654112278) (lf 16980353181) (lf 16980353181)) (node (lf 140204310192311) (lf 140750776565830) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412490009117514285188) (lf 918823944650850332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011896) (lf 8264916051025648255006) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455)) (lf 1720444884832141422)) (node (node (lf 11068532865973856010252) (lf 963880277192015907) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 9298239971626505338924) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 891820483057057800) (lf 68727060930605) (lf 68727060930605)) (lf 3227927)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 11745468585) (lf 1144052852273938499) (lf 11745468585) (lf 11745468585)) (node (lf 59928551710733) (lf 9298059833138968330294) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1062940778772611084) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879698046982) (lf 3391835) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772796967) (lf 11677630510) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256201) (lf 138005219033096) (lf 6510256201) (lf 6510256201)) (node (lf 66528305913909) (lf 1107975676206120996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832345237) (lf 11275624488) (lf 14832345237) (lf 14832345237)) (node (lf 1564851) (lf 136354475212896) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1044925283906158628) (lf 140752589668572) (lf 140752589668572)) (lf 141303956300021)) (node (node (lf 8486322024707295297670) (lf 819747502097350696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 8264961092519480180776) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 17181925456) (lf 16577781927) (lf 16577781927)) (lf 141304224751857))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1974465) (lf 139648446742556) (lf 1974465) (lf 1974465)) (node (lf 16040845511) (lf 1080973869248577608) (lf 16040845511) (lf 16040845511)) (node (lf 69826438291503) (lf 127550328799246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 107762541953038) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 1071947978161913894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 7527046286976412385308) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (lf 2056315)) (node (node (lf 101716168335525) (lf 1008900885470511148) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 1134999473396285480) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1099009161364930670) (lf 136905372803301) (lf 136905372803301)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 94569274638376) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1117015860944044116) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 8560117993903508357140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 123158187999296) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538359) (lf 9076897063737167347768) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 9150503880653881835548) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304034852) (lf 1130534360702631992) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304224719037)) (node (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1044925280483049480) (lf 15906726059) (lf 15906726059)) (lf 3326217))) (node (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 101165472088072) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153054011731837160) (lf 747687703466000420) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870386419851398) (lf 3506557) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136901614297257) (lf 131955086458956) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 1108015258624950352) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30239724216359) (lf 1008895937198424092) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248559295) (lf 7896125284738862252062) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 1107993270875504708) (lf 7047274535) (lf 7047274535)) (lf 141304358887615)) (node (node (lf 15906218149) (lf 112155823800387) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 1008901980485746734) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630956) (lf 140750776483848) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 1138823) (lf 1138823)) (node (lf 12953444521) (lf 95667980976156) (lf 12953444521) (lf 12953444521)) (node (lf 59928820162573) (lf 9371909859828724056118) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 17180524556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215997190170861574) (lf 3375457) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 30239992635415) (lf 136351119769646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549291054145634376) (lf 138001057775628) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 112434676557187077582389300) (lf 1153051257985663012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1288081172555055118) (lf 11677319203) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1466539) (lf 138554572243056) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 1130538757407031332) (lf 827427) (lf 827427)) (lf 141303956299961)) (node (node (lf 57727112241189) (lf 1008898686447255592) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 900812290088566824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 1099005862830047336) (lf 66528037642341) (lf 66528037642341)) (lf 141304224686273))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 3557187603) (lf 98966650126366) (lf 3557187603) (lf 3557187603)) (node (lf 15973728458) (lf 9298122893429356281928) (lf 15973728458) (lf 15973728458)) (node (lf 16175194343) (lf 140753326931982) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190509573) (lf 3309929) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418967) (lf 112162400469046) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 129752774836238) (lf 1827019) (lf 1827019)) (node (lf 1135043461982748852) (lf 1153051258119880742) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351843) (lf 14362001443) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 8264925057125391384604) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2089211)) (node (node (lf 128105521160359) (lf 1144008874291871788) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052551) (lf 9298167911833444024360) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803241) (lf 140754334695542) (lf 136905372803241) (lf 136905372803241)) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 105564391079976) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9298276029010826690656) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657386792662171728) (lf 8781713109969049321492) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47832447049751) (lf 3277175) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 139650862661696) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820701) (lf 1098963531162615828) (lf 6241820701) (lf 6241820701)) (node (lf 136905775440087) (lf 1153030369411907652) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229469349) (lf 17046683715) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 9298122869240100470812) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 1130538758749208632) (lf 15638241445) (lf 15638241445)) (lf 9445872513900345131228)) (node (node (lf 8633859947400709554314) (lf 1144014371850010678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 91264834125832) (lf 1941613) (lf 1941613)) (lf 3326221))) (node (node (node (lf 42333143932939) (lf 3342667) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859493557) (lf 11543412780) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 108862053597192) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 828752496758816804) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 3408255) (lf 253979) (lf 253979)) (node (lf 1116998273120780468) (lf 14362001492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321431) (lf 1098963531296833558) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 1153052362060709992) (lf 2039929) (lf 2039929))) (node (node (lf 56628003266567) (lf 1144003926019784732) (lf 56628003266567) (lf 56628003266567)) (node (lf 17248559289) (lf 9371909846634584522782) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1062958374113345606) (lf 7986798663) (lf 7986798663)) (lf 9445881521099733975230)) (node (node (lf 25841409253391) (lf 1080976071694614604) (lf 25841409253391) (lf 25841409253391)) (node (lf 15570903236) (lf 7379517383576880857140) (lf 15570903236) (lf 15570903236)) (node (lf 132507057873101) (lf 1108015258624950280) (lf 132507057873101) (lf 132507057873101)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 1360147563759845390) (lf 1117010366271782998) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 81365202747404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3244369) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6936804533563976614036) (lf 138550008840236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 129752774836232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 1153029267752779812) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 1335363) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 17046683732) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 140754333909014) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295481) (lf 1153055660864077932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100617059377319) (lf 864780749256523806) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 7527046293573482151976) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 140754334302278) (lf 16577798375) (lf 16577798375)) (lf 141304359002337))) (node (node (node (lf 1335435) (lf 3457325) (lf 1335435) (lf 1335435)) (node (lf 12953428137) (lf 112160655638556) (lf 12953428137) (lf 12953428137)) (node (lf 130306960629957) (lf 9298059838636526469184) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 738671705165299726) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3539297) (lf 3422740499) (lf 3422740499)) (node (lf 11437512781245968695334) (lf 109963242962996) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1007709) (lf 138004279394316) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 7305739406784581795878) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1581215) (lf 12885426211) (lf 1581215) (lf 1581215)) (node (lf 9224227824150015983770) (lf 6641539521041959993372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303956185273)) (node (node (lf 57728185999397) (lf 783720904101576748) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 9371846801737359360040) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820840) (lf 1071986464089030764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 9482770506746634698944))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 10603888670) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1135019264605585484) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 8781388850795878055956) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 3375473) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 1130485979774369812) (lf 1728667) (lf 1728667)) (node (lf 69826975260727) (lf 1153029269094957112) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 15033172035) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 8265006121918684200988) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 1130512370469748792) (lf 7047258149) (lf 7047258149)) (lf 14020088513050675347548)) (node (node (lf 1044936279962468516) (lf 963869287243235380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503909063) (lf 7896026213243641315372) (lf 15503909063) (lf 15503909063)) (node (lf 9150634525732254580904) (lf 747680004065902600) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567))) (node (node (node (lf 108862792450183) (lf 3260741) (lf 108862792450183) (lf 108862792450183)) (node (lf 64325255864341) (lf 123156577386536) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 16844439560) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 7305658333195195957270) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511308765289750364200) (lf 131954818023496) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 738675561106538518) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 1153051260133146692) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229436549) (lf 783715955829489692) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 8264898036627138740254) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1044942876092203076) (lf 16443547813) (lf 16443547813)) (lf 2089087)) (node (node (lf 11068532865973856059428) (lf 1135012670153392192) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 9150593961442522431532) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722662989) (lf 1044936275599491080) (lf 62129722662989) (lf 62129722662989)) (lf 3178773)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 1135030262339436640) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162635) (lf 9150593965840568942644) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 90165322481676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121271134789636) (lf 3293529) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857884217955877012) (lf 105564793733166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885333) (lf 134150821412872) (lf 8120885333) (lf 8120885333)) (node (lf 68727329415221) (lf 1062939679261327396) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478164998020038606860) (lf 10940039198) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (lf 8121131065)) (node (node (lf 8486322024707362447522) (lf 774711505823563816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047)) (lf 141304358969537))) (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 1974445) (lf 131951865233436) (lf 1974445) (lf 1974445)) (node (lf 129757137707210) (lf 1116998268757901376) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129856897071) (lf 140748628738062) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 135250333057036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 1153029267886997542) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 13423370312) (lf 1843393) (lf 1843393)) (node (lf 4362575901) (lf 8264898035527627112476) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (lf 1121531563521933496)) (node (node (lf 10920940896786378440712) (lf 963864884028997667) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412634141899923931268) (lf 963862685006069800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1108015258960576620) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 136350046027806) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756684) (lf 1135024762163740756) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9372026984762366017710) (lf 8707610881700160389140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966046916740) (lf 3539313) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 112163071557696) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 828747553519894548) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 9076861034940148318264) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 55528357404677) (lf 16644333688) (lf 55528357404677) (lf 55528357404677)) (node (lf 9298023808193998979228) (lf 918820091528314908) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549)) (lf 114852565098911132447113276)) (node (node (lf 3154468875) (lf 963870386754863158) (lf 3154468875) (lf 3154468875)) (node (lf 1646665) (lf 8855301941074556616748) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 747687700647411720) (lf 7449976939) (lf 7449976939)) (lf 3227913))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337364) (lf 139649252048936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 90170355646472) (lf 5839052823) (lf 5839052823)) (node (lf 16175177961) (lf 140747555340310) (lf 16175177961) (lf 16175177961))) (node (node (lf 963857191810515078) (lf 3416479) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107974313) (lf 13690896460) (lf 101717107974313) (lf 101717107974313)) (node (lf 1135030266232406172) (lf 1130504671606538262) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 135805189939383) (lf 1153049061244076102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526037914533249156) (lf 918820090991370268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475369020) (lf 8265006123018195828766) (lf 21475369020) (lf 21475369020)) (node (lf 7449944167) (lf 1071964473856475204) (lf 7449944167) (lf 7449944167)) (lf 1720444884832141406)) (node (node (lf 11611234469) (lf 963880277192015939) (lf 11611234469) (lf 11611234469)) (node (lf 5436416009) (lf 7896026214343152943150) (lf 5436416009) (lf 5436416009)) (node (lf 62129722466349) (lf 107757508788232) (lf 62129722466349) (lf 62129722466349)) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 12953444525) (lf 86871887822876) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162629) (lf 9371846809433940754486) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 140748628738060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1215988393071165446) (lf 3490139) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967253) (lf 17181138952) (lf 8120967253) (lf 8120967253)) (node (lf 68727329300533) (lf 140748494864420) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 990895282651873428) (lf 11543085091) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 138553498501216) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1062939682415673380) (lf 843877) (lf 843877)) (lf 136905775554793)) (node (node (lf 1384489) (lf 864783498371137576) (lf 1384489) (lf 1384489)) (node (lf 55531042021381) (lf 7379562412976084877352) (lf 55531042021381) (lf 55531042021381)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959)) (lf 141304224751841))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 1080969475363537064) (lf 92369580261406) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130856783528134) (lf 1135017065582329928) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735787) (lf 17180524558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004465171) (lf 3178857) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 139650057355316) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 138001997414414) (lf 2056413) (lf 2056413)) (node (lf 1135043461982863540) (lf 140748629082150) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 319523) (lf 688163) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 8264916049926136627228) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891)) (lf 1024123)) (node (node (lf 128104447402149) (lf 1008913530458210348) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664485213765386246) (lf 8265105207707556298792) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899593) (lf 1108016360619688046) (lf 136904835899593) (lf 136904835899593)) (lf 3260675))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 95668786282536) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 1144037459110920276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913489) (lf 1153022669609173012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650327059) (lf 3162487) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1130531059751780372) (lf 6510321693) (lf 6510321693)) (node (lf 140204444672231) (lf 1153055657374416952) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413531813) (lf 16912449603) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 9298077833243826683932) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 1098979474550980664) (lf 15906709733) (lf 15906709733)) (lf 141304224653501)) (node (node (lf 15772000427) (lf 1080963973643788342) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 918828887621337132) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 140748494503944) (lf 16040943819) (lf 16040943819)) (lf 3178765))) (node (node (node (lf 2885787659) (lf 3342663) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 138001057775624) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 8560036937906308562980) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 136353133035596) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523604055) (lf 1044920335768289302) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 140753326932048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 56628003282983) (lf 1080953531236483100) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581245) (lf 963857187447930910) (lf 1581245) (lf 1581245)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231)) (lf 141304358756543)) (node (node (lf 15906349229) (lf 963882481382768716) (lf 15906349229) (lf 15906349229)) (node (lf 127556839325892) (lf 8855446057362144362542) (lf 127556839325892) (lf 127556839325892)) (node (lf 110016382146554406048989228) (lf 127550328799240) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 1433769) (lf 98966515908636) (lf 1433769) (lf 1433769)) (node (lf 59929625468997) (lf 9150666024534118629430) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855504637150434525356) (lf 140753058463756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 138550143057966) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248285167688) (lf 107762541953036) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 112434676557187077582258228) (lf 1153052357497307172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12819095703) (lf 11678277678) (lf 12819095703) (lf 12819095703)) (node (lf 1466523) (lf 139654083887216) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 140748495478820) (lf 942183) (lf 942183)) (lf 136905775456441)) (node (node (lf 31338833174537) (lf 1080956280485314600) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 7896107275837910876200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 1130537662458789992) (lf 66528037642313) (lf 66528037642313)) (lf 141304224555201))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 7717953587) (lf 100066161770526) (lf 7717953587) (lf 7717953587)) (node (lf 15973728454) (lf 9372026963314640552008) (lf 15973728454) (lf 15973728454)) (node (lf 17114734831) (lf 6125057704176870785044) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801187861) (lf 3342697) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 12214501430) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 134150821412878) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 1153052357631524902) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7896026204447548293148) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (lf 2056435)) (node (node (lf 12416524453) (lf 864786796906020910) (lf 12416524453) (lf 12416524453)) (node (lf 15503794375) (lf 9371954888128416448552) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 17179967496) (lf 136904835670185) (lf 136904835670185)) (lf 3375365))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412501) (lf 109962437656616) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 16844980251) (lf 7852433477) (lf 7852433477)) (node (lf 1657386792662138960) (lf 9076861015148939018260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256777031044682629126) (lf 3309943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524816023605) (lf 112163608428616) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 1130537656821645332) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 1044942872669454404) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905424130181) (lf 734173611149213724) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 8855446047466539712540) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 140749837656120) (lf 16443613413) (lf 16443613413)) (lf 9445872513900345131196)) (node (node (lf 1417261) (lf 918839888039215168) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1008900880974118956) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 1044926379994693640) (lf 68727060930667) (lf 68727060930667)) (lf 3162383))) (node (node (node (lf 24740957888517) (lf 3375437) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 138001997414408) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 8560118002699601379364) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 3441023) (lf 1286299) (lf 1286299)) (node (lf 1116994424628740264) (lf 15033172052) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843423) (lf 1130537656955863062) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 1153055660595642472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88858040197222780681601030) (lf 1144000075715338268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559289) (lf 8855446048566051340318) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631)) (lf 9445881521099197104318)) (node (node (lf 61026049777679) (lf 1135019267223158860) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 140753326931976) (lf 132507057873069) (lf 132507057873069)) (lf 3359007))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 11745452199) (lf 1135024764781297750) (lf 11745452199) (lf 11745452199)) (node (lf 1925323) (lf 9371846808334429126708) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 129749619949580) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797112474035109892) (lf 3293521) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 138004547862536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 891802891542118436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537050976269) (lf 10469269532) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750432842235930) (lf 123159664394326) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 8121147449) (lf 1153056760375722092) (lf 8121147449) (lf 8121147449))) (node (node (lf 100617059360903) (lf 963859941058854942) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 774711500521963560) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 138004279394384) (lf 15638257863) (lf 15638257863)) (lf 141304359002305))) (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 1417385) (lf 10469670940) (lf 1417385) (lf 1417385)) (node (lf 1062970472097464516) (lf 9371846814931498893376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574827) (lf 1062930883167813646) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 82814444134824463330082835) (lf 3162467) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512781245968695318) (lf 112162266251316) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 761883) (lf 129752774836236) (lf 761883) (lf 761883)) (node (lf 139104664576181) (lf 828753596270444582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1843359) (lf 12886237248) (lf 1843359) (lf 1843359)) (node (lf 1548349) (lf 8264852999531353325596) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581)) (lf 1153058410315284712)) (node (node (lf 57727112224777) (lf 864785697394393132) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840311429) (lf 918826688598081576) (lf 125907840311429) (lf 125907840311429)) (node (lf 108807456308923179341512744) (lf 1130534364192292972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9482770504547611443392))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9371909871923351961676) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 1153011674492731412) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733704834072708) (lf 3408241) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 138550679928886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 1153030368606601272) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139809902597) (lf 16107044899) (lf 29139809902597) (lf 29139809902597)) (node (lf 12684992669) (lf 7527172387765978988572) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 138001057972280) (lf 7852630117) (lf 7852630117)) (lf 14020088513050675347516)) (node (node (lf 1400875) (lf 1116991674574110772) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 9150404810258172526636) (lf 14430036103) (lf 14430036103)) (node (lf 9150666052579047833768) (lf 828744798566531080) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 3293509) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64324987297813) (lf 131952670539816) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667603) (lf 85222083428360) (lf 7986667603) (lf 7986667603)) (node (lf 16175194345) (lf 1153012774138593302) (lf 16175194345) (lf 16175194345))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 11511308769138242404392) (lf 136352864600136) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353229) (lf 747682760361295894) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 1153055658179723332) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6641602578041397330052) (lf 864780749122306076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 7379472335485979164702) (lf 175926223011896) (lf 175926223011896)) (node (lf 15369543845) (lf 1130531062973005892) (lf 15369543845) (lf 15369543845)) (lf 69826975227999)) (node (node (lf 11068532857727317475340) (lf 1135012667535679552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047028805) (lf 9298167914032467279916) (lf 7047028805) (lf 7047028805)) (node (lf 62129722662957) (lf 1098979471933243400) (lf 62129722662957) (lf 62129722662957)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 1135039058432458864) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921869) (lf 9298167918430513791028) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057627309) (lf 1062939679260966924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 3342681) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 138005084798984) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867093) (lf 1071946878650286116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 10603749406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 90170356006948) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 8121032761)) (node (node (lf 8486285992611741450374) (lf 783718705078321192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138005084799056) (lf 16040911015) (lf 16040911015)) (lf 141304358904033))) (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (node (lf 1581225) (lf 136349911810076) (lf 1581225) (lf 1581225)) (node (lf 129757137707204) (lf 9371954901322555981888) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826572574767) (lf 140749836845070) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 3342691) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 131953475846196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827037) (lf 85222083428366) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 1153030367398641702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188507292) (lf 13690830883) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 7084324429206577840156) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (lf 1153058410315186360)) (node (node (lf 10920940896786378424328) (lf 963864889196724268) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1026930679425286276) (lf 1008898681950863400) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 1130538762238869612) (lf 136905372803303) (lf 136905372803303)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 138549069316126) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1144031961552699476) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 8781397857995132813332) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 3195253) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 12885590080) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672243) (lf 1153051259327840312) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274378863047984037892) (lf 16643981379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 7896125283639350624284) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517)) (lf 141304224719085)) (node (node (lf 7181033515) (lf 963870381587324982) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 9298023798844391161900) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 828752495148040200) (lf 16040960235) (lf 16040960235)) (lf 3260681))) (node (node (node (lf 1188989886728839174) (lf 3227975) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 91269867290632) (lf 7986667543) (lf 7986667543)) (node (lf 17248952557) (lf 9076861016248450646038) (lf 17248952557) (lf 17248952557))) (node (node (lf 963870386419851410) (lf 3441021) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614297269) (lf 117661435084876) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338135) (lf 882790749182656534) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 9076861042636729712710) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526040113556504708) (lf 85767544659996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 21475369016) (lf 9371810767442782191646) (lf 21475369016) (lf 21475369016)) (node (lf 7986815079) (lf 1130534361507938372) (lf 7986815079) (lf 7986815079)) (lf 1720444884832075870)) (node (node (lf 15906218155) (lf 963880284506996808) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930162339885) (lf 140750642249736) (lf 59930162339885) (lf 59930162339885)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 1433773) (lf 92369446043676) (lf 1433773) (lf 1433773)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 140749836845068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997189164187654) (lf 3539291) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424767508519) (lf 123156980039726) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120868937) (lf 17181925384) (lf 8120868937) (lf 8120868937)) (node (lf 68727329169461) (lf 1153049058962374692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 139653010145376) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 1071946881670430756) (lf 942181) (lf 942181)) (lf 136905775554745)) (node (node (lf 31338833174565) (lf 918826693899681832) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943860034904130) (lf 8265006128515753967656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304224751809))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 14899822790) (lf 1144024264971288648) (lf 14899822790) (lf 14899822790)) (node (lf 16175194347) (lf 140753058463758) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509587) (lf 3211625) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 127553751547918) (lf 1810587) (lf 1810587)) (node (lf 1117027414004498612) (lf 1153049059096592422) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 352291) (lf 1335380) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 9150359765465805717532) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283)) (lf 1040507)) (node (node (lf 12416524455) (lf 1080958479508570156) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 8855446054063609479208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835899561) (lf 1130538762373087342) (lf 136904835899561) (lf 136904835899561)) (lf 3293443))) (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579221) (lf 98967321215016) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933445) (lf 9371954913417183887446) (lf 5704933445) (lf 5704933445)) (node (lf 62129722695761) (lf 8781532965983954173972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836371475) (lf 3211639) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 1062934734143586324) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 1153056756886061112) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125905692598437) (lf 17046683683) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 1008892084881096732) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130537659237564472) (lf 16443580645) (lf 16443580645)) (lf 141304224522429)) (node (node (lf 11745452171) (lf 1116992774085738550) (lf 11745452171) (lf 11745452171)) (node (lf 5436416071) (lf 8265060173910305767468) (lf 5436416071) (lf 5436416071)) (node (lf 16040943787) (lf 828753594659684360) (lf 16040943787) (lf 16040943787)) (lf 3195149))) (node (node (node (lf 111062084173963) (lf 3195211) (lf 111062084173963) (lf 111062084173963)) (node (lf 103916265447589) (lf 109962706092076) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 107762541953032) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 1153012775078117412) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 138552156323916) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957162926262) (lf 140753863868496) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724199943) (lf 1116978477548462108) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559293) (lf 1008893184392724510) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 138001997496390) (lf 7449927751) (lf 7449927751)) (lf 9445881521099734106334)) (node (node (lf 1062952877763674276) (lf 1008918477656555596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13490503876) (lf 9150593962542034059310) (lf 13490503876) (lf 13490503876)) (node (lf 110016824868412175078228012) (lf 17180524552) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 16174669993) (lf 100066027552796) (lf 16174669993) (lf 16174669993)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 1071986461069115404) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 139649654702126) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956272712) (lf 138001863180300) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 112434528969722038816768052) (lf 1153055656032239652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 999903581552459926) (lf 12080021539) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056371) (lf 138555109113976) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 140754334023716) (lf 843843) (lf 843843)) (lf 141303956283625)) (node (node (lf 57728185999399) (lf 1116985077504344104) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 8855337967672552390696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 1108013062084804712) (lf 66528037642281) (lf 66528037642281)) (lf 141303956250849))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 3691405331) (lf 105563719991326) (lf 3691405331) (lf 3691405331)) (node (lf 130856783528134) (lf 9372081006510169096264) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735727) (lf 6789140490831622602772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981046450943836164) (lf 3195245) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 138005219033102) (lf 1826971) (lf 1826971)) (node (lf 69827109511255) (lf 1153055656166457382) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 8264961085922410414108) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 140748629696550) (lf 7315726437) (lf 7315726437)) (lf 2056427)) (node (node (lf 15637749925) (lf 918829992434565166) (lf 15637749925) (lf 15637749925)) (node (lf 13490512007) (lf 8264925065921484406828) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 17179983880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 33538930286629) (lf 112161460944936) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704818709) (lf 10401972232) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792527921232) (lf 6789140491931134230550) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10256777044238822162438) (lf 3342711) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279119913) (lf 13422461000) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241755165) (lf 1107970730417373204) (lf 6241755165) (lf 6241755165)) (node (lf 136905775308983) (lf 140750642348100) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517413499013) (lf 756694358065217564) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 9150593952646429409308) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 140754334187576) (lf 15906676933) (lf 15906676933)) (lf 9445872513900345000124)) (node (node (lf 59926403964941) (lf 1008911876090232867) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712141) (lf 140748628738056) (lf 62129722712141) (lf 62129722712141)) (lf 3211535))) (node (node (node (lf 42333143932933) (lf 3391821) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 16844980232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 1153022670682914852) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 3473791) (lf 1302683) (lf 1302683)) (node (lf 1116998273120780456) (lf 16107044948) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 17114603743) (lf 1107970730551590934) (lf 17114603743) (lf 17114603743)) (node (lf 8121147509) (lf 1153056760107286632) (lf 8121147509) (lf 8121147509))) (node (node (lf 88859811084653856798556166) (lf 756694358199435294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2105537) (lf 9372026940224896368670) (lf 2105537) (lf 2105537)) (node (lf 6912794663) (lf 1130534361642156102) (lf 6912794663) (lf 6912794663)) (lf 9408965512754617893054)) (node (node (lf 1360112928808026126) (lf 1144026466477916236) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12175328511995280900106) (lf 7527172400960118521908) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639757) (lf 140753461166088) (lf 139104127639757) (lf 139104127639757)) (lf 3408159))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 1144031961552699427) (lf 16040452267) (lf 16040452267)) (node (lf 1663115) (lf 1008905279020630068) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 747678904554258444) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797121270128132100) (lf 3211609) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 130852286480392) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 1153030367264423972) (lf 2007157) (lf 2007157))) (node (node (lf 10478020865789331144716) (lf 10940022812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 131955757547606) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975)) (node (lf 8121131113) (lf 1153056760912593012) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005875364007) (lf 1008895937332641822) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 8264916056523206393896) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 129752774836304) (lf 15638257831) (lf 15638257831)) (lf 141304358969585))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174653609) (lf 117658213859356) (lf 16174653609) (lf 16174653609)) (node (lf 120960038027460) (lf 9298077853035035983936) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856929839) (lf 90165322481678) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 12080283700) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 778315) (lf 138004547862540) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 8560118003799113007142) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1581213) (lf 12885450816) (lf 1581213) (lf 1581213)) (node (lf 4362575925) (lf 8855148809891132719132) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349)) (lf 9445854497302812360888)) (node (node (lf 57728185999369) (lf 918828892922937388) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878649893058) (lf 8855355982071061905448) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807751456828358694338600) (lf 1108015258624950299) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 9482761497348356702400))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791060552) (lf 8855446073854818779212) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040911023) (lf 6789149498030877360148) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 3457393) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519593046) (lf 140749837041720) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 29140078338053) (lf 16107462768) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 9298059818845317169180) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637)) (lf 14020088513050675216444)) (node (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 7379562415175108132908) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052578913616040) (lf 891795194289242120) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178761))) (node (node (node (lf 1188989884648439812) (lf 3342661) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93089501971846011145191444) (lf 136350717116456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151127) (lf 85222217662472) (lf 5839151127) (lf 5839151127)) (node (lf 17248952559) (lf 1153022669743390742) (lf 17248952559) (lf 17248952559))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308769138242388008) (lf 138551887888456) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 14832738461) (lf 1130494776001740822) (lf 14832738461) (lf 14832738461)) (node (lf 140204310323383) (lf 1044943972181082182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113757855906) (lf 900805692213452828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223011896) (lf 7895981169550786134046) (lf 175926223011896) (lf 175926223011896)) (node (lf 9003074085041038983332) (lf 1062957274601717828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544902529118)) (node (node (lf 11068532865973856059404) (lf 1144019869408149568) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899512329) (lf 9371954890327439704108) (lf 4899512329) (lf 4899512329)) (node (lf 68727060930637) (lf 140749836845064) (lf 68727060930637) (lf 68727060930637)) (lf 3211543)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 1144050655733727352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 7896071254737473241142) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 140748494503948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750407) (lf 3359067) (lf 25840603750407) (lf 25840603750407)) (node (lf 1499191) (lf 112161863598126) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 135250333057032) (lf 8120967255) (lf 8120967255)) (node (lf 68727597867061) (lf 1098968476817162276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12684861589) (lf 11274616867) (lf 12684861589) (lf 12684861589)) (node (lf 2056381) (lf 131956428636256) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 137999715794980) (lf 17248821469) (lf 17248821469)) (lf 13872496543863466164280)) (node (node (lf 8486322021408760414342) (lf 810740302842593320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 7527091329569755938856) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 138005219033168) (lf 16577781959) (lf 16577781959)) (lf 141304358904001))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 1974441) (lf 138548935098396) (lf 1974441) (lf 1974441)) (node (lf 16040681671) (lf 9371864833728054919240) (lf 16040681671) (lf 16040681671)) (node (lf 69826438324271) (lf 140750642249742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 136351522422836) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 138001057775630) (lf 1810643) (lf 1810643)) (node (lf 1135043461982863588) (lf 1044926379995037734) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1335331) (lf 13691543628) (lf 1335331) (lf 1335331)) (node (lf 4094074925) (lf 7379472334386467536924) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887)) (lf 1153058410180968632)) (node (node (lf 11342766245) (lf 1008900880973791267) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878448541828) (lf 1080956277062533160) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915977) (lf 140753327317100) (lf 136904835915977) (lf 136904835915977)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 139648580960286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1080987063388209236) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 1153012774004375572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966516703364) (lf 3277173) (lf 98966516703364) (lf 98966516703364)) (node (lf 31339772813353) (lf 117660629778496) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538391) (lf 1153052358839484472) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414891845003001860) (lf 16912449571) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 8265060165114212745244) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1071957876786708536) (lf 6778560549) (lf 6778560549)) (lf 141304224719069)) (node (node (lf 90068884478223274941366282) (lf 963877534855512118) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528773) (lf 7527172396562072010796) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 90165322481672) (lf 15906726091) (lf 15906726091)) (lf 3293449))) (node (node (node (lf 1188989886728839172) (lf 3260743) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 137999849668616) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952553) (lf 6789149506826970382372) (lf 17248952553) (lf 17248952553))) (node (node (lf 963870385950048390) (lf 3473789) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 123158993305676) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523620447) (lf 1130511268676403222) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 140753058463824) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1368103) (lf 963856087935901724) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 8855337962174994251806) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1098986071620747332) (lf 7047274567) (lf 7047274567)) (lf 141304358953199)) (node (node (lf 12684992677) (lf 112161125466188) (lf 12684992677) (lf 12684992677)) (node (lf 7047028745) (lf 9298077843139431333934) (lf 7047028745) (lf 7047028745)) (node (lf 68726792233005) (lf 108857020432392) (lf 68726792233005) (lf 68726792233005)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 16174669997) (lf 94568469331996) (lf 16174669997) (lf 16174669997)) (node (lf 51132727140365) (lf 9150548930943806783542) (lf 51132727140365) (lf 51132727140365)) (node (lf 9298240007368016167116) (lf 140750642249740) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1215997190170861578) (lf 3318163) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 65424767508503) (lf 131953073193006) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967241) (lf 85222083428364) (lf 8120967241) (lf 8120967241)) (node (lf 112434676557187077582389332) (lf 9076861023945032040484) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1288081172555055126) (lf 11543273516) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 2056383) (lf 136355548954736) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 1130537657895387172) (lf 827459) (lf 827459)) (lf 141303956300009)) (node (node (lf 22542605918217) (lf 963862690173468712) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926090784102505085681668) (lf 7527172394363048755240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841)) (lf 141304224686305))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 95668115193886) (lf 3691421747) (lf 3691421747)) (node (lf 15973564614) (lf 9150548940839411433544) (lf 15973564614) (lf 15973564614)) (node (lf 140203907735783) (lf 1108015258624950286) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004465157) (lf 3260777) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 109963377180726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 138004279394318) (lf 1827027) (lf 1827027)) (node (lf 1135041812513980596) (lf 9076861025044543668262) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 688195) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 9297933718055750565916) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1098969578946330662) (lf 1990819) (lf 1990819)) (lf 2072827)) (node (node (lf 15637749927) (lf 1135001675037114412) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9150593959243499175976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 1130538762775740532) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 100066832859176) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852433491) (lf 9372026976508780085344) (lf 7852433491) (lf 7852433491)) (node (lf 1657386792662171752) (lf 1071938082557263892) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 47830836371463) (lf 3252619) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672183) (lf 891820483728162884) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517145063557) (lf 17046986878) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 1134992876326518812) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1107986673805738040) (lf 15638241477) (lf 15638241477)) (lf 139104664527069)) (node (node (lf 15772016811) (lf 1135007172595253302) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 9150503889449974857772) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 891803990382395400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244301))) (node (node (node (lf 24740957888523) (lf 3244363) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447573) (lf 112161729380396) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 138001863180296) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852679219) (lf 7231952429390097743908) (lf 7852679219) (lf 7852679219))) (node (node (lf 237595) (lf 3383707) (lf 237595) (lf 237595)) (node (lf 864792845495992488) (lf 139651667968076) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523603999) (lf 1062934734277804054) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 9076861061328427384936) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540203047) (lf 1134992876326379548) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581241) (lf 9298122870339612098590) (lf 1581241) (lf 1581241)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (lf 9445881521099734106302)) (node (node (lf 1433647) (lf 1008918479804039244) (lf 1433647) (lf 1433647)) (node (lf 15570903238) (lf 9298167915131978907694) (lf 15570903238) (lf 15570903238)) (node (lf 139104396091627) (lf 140753058463752) (lf 139104396091627) (lf 139104396091627)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 1597575) (lf 1597575)) (node (lf 1581231) (lf 105563585773596) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 9298276005921082507318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1108015258624950284) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956256328) (lf 16844980236) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 112434676557187076642734132) (lf 1153056755543883812) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1302685) (lf 12080930868) (lf 1302685) (lf 1302685)) (node (lf 1400987) (lf 139654620758136) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 828753601303609382) (lf 843811) (lf 843811)) (lf 141303956283577)) (node (node (lf 57727112241161) (lf 1134999476013858856) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9150485872852442087464) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 1130538761970434152) (lf 62129453998121) (lf 62129453998121)) (lf 9482770506747171700928))) (node (node (node (lf 78582687194285503361908741) (lf 3309881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7717969971) (lf 109961766567966) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 963882476215369804) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 738671708118220820) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645083369476) (lf 3244397) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 17180876814) (lf 1728715) (lf 1728715)) (node (lf 69827109511223) (lf 1153056755678101542) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 15033172003) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 7379562406379015110684) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 140754334040102) (lf 7852597349) (lf 7852597349)) (lf 2072701)) (node (node (lf 128105521160357) (lf 1008901984982138926) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 7379508371979579588652) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 1071938082556772360) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 11274977320) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 16844423176) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 738672807629848598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023593) (lf 117661166649416) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 1130538756333289492) (lf 8389369885) (lf 8389369885)) (node (lf 140204310421719) (lf 9003074065242245660740) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 774708756574732316) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9298167905236374257692) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901)) (lf 9445872513899808129212)) (node (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 9371909854331165917228) (lf 5436416069) (lf 5436416069)) (node (lf 68726792478765) (lf 882806686598234120) (lf 68726792478765) (lf 68726792478765)) (lf 3244303))) (node (node (node (lf 42334217674757) (lf 3490125) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 127553751547912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 7305793448880598712356) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 3506559) (lf 1269907) (lf 1269907)) (node (lf 1116998273120764072) (lf 16643981396) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827031) (lf 1130538756467507222) (lf 1827031) (lf 1827031)) (node (lf 66528440393785) (lf 9076870070726705397868) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120682653817520134) (lf 774708756708950046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 108203214782563847118569510) (lf 1130537660177088582) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 141304359002361)) (node (node (lf 1360147563759878182) (lf 117653516222499) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1679563) (lf 900818887158333492) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 140753863868424) (lf 139104127639725) (lf 139104127639725)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p30782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fa83bc5871f1d41b68368068a0eb04cc1498fd59faa01b2839c381026615f40bf83b7051e118c37950719d0a3fa60278e911fd241aa837c87120ba05f2833ce8520ce39c4027806d20db1f4442688731fc1419e742804f00da1f44426887320d63a442c3813b20ce397c15e8f48a0d70e042bc8469076d41a638b8e92a0cf3a14027806d0fa2213443983b3870211ac1d9506584163e0a831c25105c540ee81d8816a0c3070c52d5059833e15c437c806b1d261f443e7884d112e22ec40a85a50c9a193c82c8e8ca0bf0ddc17e505d912e205282dc4b908494166099817f207a05f41478e9103ee415e2c4876f1fea4156299864aa0a714f42d350518b4e413e7ef904d9f7a22ca825c37f0a96412622d839aa08f1dbc749448387020eca240c481096e120a822c6790ac214e2821c45d07353c761c38f1ca083012c06e800500d540fe018806aa07b0a7c810503b909a22ec2d150398e1a1c1c73c827f1d1d40de017802b1c1540d62358adea06715e423783b6a063403c027902f917201ac163c8970f9d0b161628311058d40b62aa87210b8540ae028807100193ece0988fb2a04304cc810502982660a540ce817f1f9e16a2408c811204f235c3ef50258026003c07450238266066c0be8fd300d540862b8805702fd0c2633c87150de50a3646087ea85130a341848288a03f13fc1dc847a9e9b01847a6501d8a461b1c45388e511a9406e282863b0ee93d6e1ae8f5a97830cb41938329178103c625984ad06b21de2076c0f1003603b280cc6d71f0d1ae616c86b8a02f15b429f86750b4222cc47188d30d911ae655782df15411ace1ff84348c431ae429486b28c3b1884293861ca02b0c3c18387830ef5404e0f3901191de208e4648822a01f15bc2d3500d8e223a4a805c1c7040140262b2816ca00f1494293864aa00b213445d50038aba3cfa0a6c131006a077c0a65001814e032a7ffc7390e6e1e827fecf3706461a0412746f58cf21ad2378c6f10a5e1bd27e1c3051f86239a7fdc59103213fe6480884b860a216c4254ff791f620de47088369feb16243b786ee9fe71ce479b4ff188be2a9a466c8e511993fbe09e81d1004d3fb63b7864a9fd73f7c7f4cfcb00d93f9e37e8c8a9fcb013c7e64fe3852a05fa7f0c57d1fbf0e041da420d841a1dc43254ed18e0e1c347684fdd8702016c1db4fdb9012233e46088ce9fb3010c0634fd78276163429c4fd582fe3f4e78d87c69fa323943e44fcf9e3622ca442c89711093f361c083b500d23f2e43488e30f8d336e6aa825f19b519fe29c873b0cfe13227e4c04307593f1e2c085be9f8b0c144278fc391ee21020a8c1311e8e054246fc32b06d11ef63de88de9f830cb43a2474389a21d0a7dfc37f07313ef647188689f7712d426384269f7304c40a647458e661d123a1c7330e853ede39983330e8919ee39d867a9f6b0dfc2a083e107311f5e3eb88068cf719ec2644fb384be150c01c814e9f6315041f285a690730b8c40688e310713ebe05380c69f5b14241af877a9f571ce428086e90ef13ea619b85ef0e913e9e2768fa58a1a0dac7d1c89f1142215a462c4db0bce23127d0c3530ef53e7e07b845f02111d7e272875e9f3b101439e85050c821dec18985d6819f1cdc3ae875f0cf2156c29c40c98192004c0674f9b8f921ebe00687af0f593e6639c86cd0ef212dc3424f978a1a1db47cacf0f11313e4e1ae877c9f23155c1d34f8f82760ac40dc818e9f1b22243e64f8b8a8605327c4c13b036a0ac40c74f8786b21dda7c2c71f0f493e0e09d8587036e06327c0c6cb0a2a169a7bfc4c9015a114a7bec24b06453dee12182c09ef30cb41b54f778086032a41dc80510753dd605380ee8efb1ce43be483d918220f27b9c55d08460eba3dbc7b711a13dc62b2804507553dbe44b8864900b23944024f6d88c6126a7b5c25105f13da614080ca9e9306dc0c74075820201d2104c209040a0c8a444c8c111111fee7a487fa9ecf13847b2c3ff084d1f163fd87c5113214327b1c739032216342c8877c9ec316440c74f5f814e03a27aecf4b0a193d6e39c85050c921dea7acc13b0b2606427abc5d903c53d5643087d791ae1f5a7a9c8630fcb23043f248bf91ae22fa7a8c7370ebd3d3e472885e9e9b164c0c7482191d620827a5c8e911353d2647b88e69e8f219444b880a9e8b217c47288868fe720cc47087f28eef1ce43bb4f4390be239445a4f418d1e0ccc3a34f3f8b9a18622e3c8c30cb117162e285250b8d3cf63e088f091eb162437748c391ea23dc46148c79e5217a447786590f7f1efc4634f29866a3ca279dcf0f11cd3cc61988f309e730b2418c820e9e6f04f409f83229e6b1cdc1a386150ec13cce2ce865a9e3f1ccc78f4f318e66137c3478746903b21443f8c8eb0fe11eae7928366839f1eac40e81ce906323ac4184f2f87160e342644f2d82ba07d2795c5e903cd3ca626f85e90e912d1e196832b168d3c9e07b84df02113c9647488509e470b6c5514f21846e0a9278fc4df0e8d3c762b083ac9e37238c4064f198fee0db278bc90110b30d9c3e1c7c310b122963d588a50a4520a64648828904b23dc41248c58cb21d2446288e991d623a278ac84f1e2723dc3fd4f1191fe200645088009e1f23dc47a4f0d86d61fde47a88f7109d1f063e087f69e1703dc269832b02113c2607c84f1022d) (ReplayFast.packedGroup 6 0x39c4237804d052a3f5215dc2bb1d1601b47f48e8520fa161c29d81b70b820fc47498e810e3a152c7475069884213227f4c6f51fd13fae7e580008deb41a403643998d9a14e215dc06d0a8a427a036c5190a260e647f586f51d220aec738804d00da1f3c44b881502fe0a548495067851e064237ac51307323fac28c82bb1ce2013403687c90f9e239444b885f102a05fc14786f5210a39e423c90751cbd0aee7f58585073214ec0db90a4856f0adc15d832285c309441b182e09fd73a1402785131fd50e6628c85131d16151c740839921360fc48388e9120ce01348398e70a0cf01b43e78897102a41cc738817f052a419a839c1b91cf21c1457250718b0a0e1c1f883c9213611e472f804b036e39c483a9067838239e21ccce850732160c8384399809e3a2c2a28e8f00021f44426887320d63a4433c85170a261f443e7884d112e21cc40a83b720e6118c23590671ce101be744839900dd15e61f885c087330e642bc9095a12a11ba83dc04b20f542562a98193033639c42c3866b0b82389c02483b51d0a0fc484a8e808af30e642a981930af2161484c50a9909a23722bcc399214e3a440c98e85009e15e485485870b0239c4746819b1cf241ac4388897102a417c099828f030306040fd8e26a15723944538522a153154c0c99098a14f154c0c98583214b19ac2df48d38276063a432c03108b6412c34b87b78f6e2192468c8e311a50e661cc88d12107064c7138049212a3a041f885572105425601880670f92239442f904b213d420e2c28f6d0b8123461cc85851d16064c84d8e810062420c748886b1ce201340cd8e79212a3db42df85551d1e1bf433a845b2096219444b88d10d3a094417d50959d2215ec099837f051e3db42df85270aaa3a3c37e86752096219444b88ab102a236c29181810d92172c0fb87630c963a32841c19321363a0401890951ce201340cd8e792092420a84ac585032604ec84a818ea13716141f885570b8521ae713804910d5425615e8e5f009621ae43585570aaa3a04747907b8062412c824cfd100cd21ae83d8e9287333a141cc886b0b0e39c40cd846e90d70ed4237d08d1cf10ed602783810326066c738813b031a41940fb8e8d1c4e15d41da886910da238c46b87c70fbe019c001809487333a147458193073239e42378e71209214bc29285810b063a342e58e910afa04cc027838120d621ac43488e511c6229c3e3852300ce19d40168e8f1c7e422e13f86b4a093064c2378e710afa417c437c28f009e21bc72f82b51d2241ac43488e30f8e019c0188e810aae3e3a437c04f070211ac43783b69f1f16fc7b6c66f1d2511be02783810276161c7c7818f1cbe0a3c1598e91206611bc437c86910de238c46087c70fd60016033800501b90e66742804f0702064c0cd8e710276161c0c6906503ee3a347138575076a21b446b87df012a01c4705406f9d120e642a9909500de1be48248e790e423a3c8458e71009a01b43e487d111ca213442f888d1ed9422e38d8e910b0a3e3c0dc8e5f08da29841dc8a5aa09301bc37c855300021f243e887cf11ca213444b885f111a205484d8e71026601347b68e8f0e263d247484f6d8b0a3db41f88e8106fe00c48244f6d87120f248458f6ca13f3a3c84ec71d1d25426e03780010f92239442f85850aa641f40db85c107e23a040188e9306fe0e6c22d871d1d1d01be03790939cf21bd633585850aa64272037c6f51d2200043e78897102a01bc7388fe3826601347a4c57b1fc501be00086f51d221c142c2813b1e92424a000c06d000201ba849c7c90f9e239444b885f107e0b8c128907d0b0a154c2de83f11d0200c48258e8f1d261d3431046f58b0a154c84d8e71009a01b43e487cf11ca225c42f8815107e1bd473c90831d020fc433585bc8deb424c84f804d026616142a982e302fe09442bb86f51d1a3a0432f90a387e216f2850c2b3031d426e84d8001009601bc72f87c908f20af4472885f2109426e2c2855300da1f24472885f20fa16f41f88e810062412c84d509f8aa61c2c84dce9320fe3a3a84ad0951ce23a1481b909aa12b3a2484f8e85009e01b43e8884d10e641ac84a509f9d120e642c38553036e426284ec1c10b7d426e2be8fe4a13341f42df4f49851e3d2283fc6790e9a1aba83ec6691d25419e37982bd1cbd0e667448e8b20ce0e64738804d20fa39e4036908d21321f24472885f20fe07045cf50998f92239442f909920ff0fc483f50998b0a426474886fd1d1e070481650998df2420c74085570382170a841c37f00620e6c825845d0dea3a3c13f8e3ea0fb01342c2838900da1f243e788e5112e217c40a907d21320a4c14a8e5f1d2211e48415099826605fc84bc57b212b41a4748507d809a01b43e488e510be1f3c44b881520fa013437c87050e163a4c7488e8f0cf215548479093851e0a4c842909188f2397a847c1330b0a05fc2bb8e8d0cc61dbc2de83b90dd942363918e9287330e64745508b88b6117c7408fc91c7d42263f887fca10f075c19150858b0a0e241e486f307e219e474090811d1d0e661cc8e8107e206dc52d439980620e640378fd19fa2217a841c71307923a3c1f88e81210300c4825507da0fa41fe740839986fe00c41cc841d1c1541f61f88ae48deb00c48258e8f0aaa1bd2833d0671d1141ee2c381b70cde16fa83cc1330afa)) (q (ReplayFast.packedGroup 6 0x39c402686f920c642b40358e3f006241ec7405063800a20fc73885710fa21f3c426889710e62054810828f0612163c7428feb8702427241fc59105660c22287cdcf000a165c73c870d1fd60e242878e71038615c4026883f20ea3a442c79062a0eb373c0268f49101b43044065063800a4184740906320cf22e444b87cf2141418e488900ca0c300c48178fb0907f373c2878e71009a00142b88feb1cf21c3471f90ad0f9e225c40a8f491d22163c831450f9b9e43146e790a1000a20fc748856d1fd6418402f83890b2639e438687d1109a22ec46e85a720a616a428a8e8b0c9a143c364c13b041617340c8864b051e1d8c364450f800a3a442b688bb0b4e14fc74785a90c9a414c745853b0a2a23746878d0d1d260df43a690670f4613ec2878f7f07fe101430b4f7f8cf63dfa833c13b0ec614143648f9320cd41866e78e79000a397c02590471d2220fc738857120e9411e23690b4907f373c00080050b2e3fac03083890b260f241fc813b1cf21c346878d0d0fa21f3c4268897117620fc83185130ad616ac746864d041610c42178ffb051e411c171864b20c209442938e930e223a3c1318e3f0086032406583af09ce42fe05484c8a0c71f3c44b883f0fa2213445d80050b4e414c29d853f1d163a3c33c8e930e221d3437990630d61418682a86eca01b010c00285a720a614ec29f8e8b1d1e19e482283af0bfa40343574feb9b9e39e400285971d0a0fdc7f58e5f21923a4485f9060a193013c002856f0e1a41ac234887110d227b444b88e311721f1c2d38fb100d614ec7408029075942fe85f84369fd73a142358feaa16b1c0c14b90b51f0315b47c050c788c20e6e1bf839aa18b012471350c3826605fa838c1330ae241c285fc20b217d41be099806f03f641ba85ed0bd1d093fae002856f0702373c0278feb076d430647187c7000142e685c884d0fa2013c85050bf80ba04ec15e8ffaa17b373c85e80008303082c0c05063851e418a85ecdcf009e42ee3e8884d217321cc00290b78ade3f7a7c0c8bb11ba3e02859c00507de04ec7a6908d051e42cc72f90b5909a1f443f69040a167237445d8005051e0acc748856d0e023e02036c04b215a01b437a50b19f62169c740853f1d1e09fc7bb508d82764232857c13b1e9a0acc748846d14c142b6016806aa14340dc035509d88d60eda84bc04d212e04ec7385097809a012c7388e5f211b0ac47a6508b8ade413a83dc6790ac2422a802c59121413e3e3e890050b493db680287d09d1319247c9488b9fa201aa002ce89000a42347b648418712017c23c83c8800b21041c4800507963a246e7888b001e0f9c7c7488b9eda373c83d8e711cf23a244208585071200141e583c908c63f5484b8e8f11163a4436e83e71d02155c7e48e3f0512098c54f50979d1242747b6cdcf1d12210400283e71d023db415d488b833601342bd86ff111541ee4208e8900c2419483d4f9789de3e5a83dcdcf10823a242c2800507960e2403083c907ce3a0427f907aa11f124457f507b88720ffc7c8400b8ae6002a7c7ce810aae0eb245ec8e5117921067428841000910ee1ff84c8886f10dc25c843a914f152c230869c9073066c14a88391e9121be04a87db91c61f6a420c3db1b9d1fae47b88410609002e2e586cb11aa2374472884d114e1fb4291800b01b901b63f588c10f990016744806d008e21bc030805f1ce2397c6e7908f1f1e1be438d87211d223a3c14f857b08da19d436588d911ba230442687cd0fda00127c7d08f1b9e017c72f8585038241ec7c7508f80c239c46e7805f1cbe011c73c908f212e42b2847ce711cf2066c72f8293215a15ec2bb8e911d1a199415d8e81006201ac3e487cf11ca225c42f881520963a3c74985550cf2423a15dc585057542b60cd9074a0db027422e803b017d21be744806d20da4234437449b88be126a437ce8910de01b2854c33f051521be8368047038221bc43488e30f8e373c853d03700cd21be742906b00de3a4474685830cca21ba852c4fb0a214216842806ea0db3a1485280471cf2373c738903720d94296023805d1cbe3a146e7903708d6427c033506d833641b2851c5530b9a197c30d509f8fa221344398482a1370d0c141507b8aae1554740907b1d1d4266149907880db01b46e7488786fe221a46dc13b1e99222e7a486750d9642a440b488788ba00ec24d88871116239444b885f11b60e6c28a86caa12b027422e80dd09361fb4426888ca1270e1c1d650919fbe421604a902710d9420e2c185bea0fb12fc25c847aa0e714642899071852605fa82fc4bf08f5417615a82fc84e309dc13883229fd30ffc21c4f4982663d227eac29505264244748486f8b7e17142ab83f490d7155c2df46f5813a0372237c381053e40cc83c83b5a0ba21c215dc55721450606746806f8aea3f7a036ce8900de01b40c082bb212a3a2a15dc18100da151474787211cf2066c738858721060ed4742418180da064c29d81810b0a426c15d85be830311bc036886b1ce2066c73c81931d0a3a44026853b0a32144c7c785811d1a41ac4388897102a0604147905e8b8709fc17d446f80da21ac738819b1cf2064c29d85131a1e160c85385bf0b863a2c33786650a8a151c7478e810cf20fc4742886f06121bbc2808fa105f90aee740854720fa3a2a036c5190a2601b437a8e910576) (ReplayFast.packedGroup 6 0x12aa422c89109550ff643c83fc908721dc1fe482f90ea0ff2182c849060920b642283048fc3211c18247bb90860c12120c82f04811ece4168240814b1f84052403f8f7600fa006c7b300191ec63d8800c8f531ea400647b58f6a00323dcc7b900193436299861880df01540374c3780b641e25cfc139201105362a4814c93db1ce480d499d80b63f8246ec4fd20291d7e39b875e9177068c7d9488d8e723e823bdc3871f2102be07f80ae8d0b1cec34241d9827a07623bac7390ee91de639c87788ebb1ce43bd418d827606320c5c13b0315044e07d811282db04e40b6416b827205aa0b3c13902cd05a609c8168831304ec0c443a9870e0ea21d7c387075d175e39e85d68eb71cdc3ae47598e6e1d6a229c7370eb10f261c483c8849f04fc127438d871a114a0b2c13902c9047607e811c8ec31cdc3b0486d86723c7a1d5c38707550e9e1c383a68433017410c48698a0a3a22420c58f1081217e02e9076907f0d647d548178e723eb23f6c0611eb11f7e1c38f708f9f139479a47ad86320c4c160411182223eba13bc7530f4505fe2b8813304ee05fa3a8c4b10871127e8258f45093d1bd632785a08d8f12ac18286c711250ade1f282b68d9315b413b903c8d8f22844244673909a205a28cc19d20e111de0538faf004e139c201842a88eb0ffc21544719f9e16921e0c5011f250af62c485cd0a7109e60ce87031e9209de7e785a6843304ec15e8f608303413c2d2410fa09a1692023c4bf090900160028dcf008e064c0d38e79021e013c84b8e84821f00146e78047033e39c40d38e790326343c686818100c2164c04d82191c7e09dc08780c88433011c0c98dcf000a069c73c819f1ce20604030806d1d221c048468e5f08da0fbc09d85930ada3d341478d0d1a1e026c37a90950fda3a04426888d11ba126c3658e8f0ce6158413c86b70ea23a4a104c1f7012906060028e850ade0e046e783dd0302118c1db886911c61f1c853418f90d2238c3e38066830300146e78e8507ba011c0cf8e710276069c73c8193031e0ac402e8189030221b446b87df000a373c023819f1ce2064c02e813b034e39e415881891c4e07dc07681150131063e0028dcf1d0a0f742cb90351cbd026e09d818f031a0aa4104406d82764012023cdcf000a0fbc6e783c11ce2013400283c11ce215c485e83890136011c6e7806d08e238fc23a8e5f08e611dc10c800520ce3ec223ac4711c7e373c023809b217a0f04738806d000a15c48308e810a32169c29f8e8f206e01ac3e78897102a40f4748871520f511c66e78047013642f41e08e7100da00142b88463215a1f44426888d1176237424d849d0b4e16a4747850b0a2a19342388e5f08f23a4436387631d260de47c244719b9e011c04d90bd078239c403680050ae242b43e8884d1176169c70581330a2e1f2447287ad005a02748158e2680db118c00286f90e021c1c7488e8f1d2611e433c8e5f00da38fc81c907b1d02150401890591d16156c3a686b0878342f404d804708c6373c0da90b280db19e4002802d215a01b43e487d1051e23944268ff510be22ec746856b056e3a041e08e8b0a7a193c2d243c18ac241fa15bc37f0a82410a0c8c3871f91026e6e790c51cf242f41c48dcf000a1c34023809b032211cc23c84771d2215b483082199d02419c02180051a1e34342d390530a763a2c1d78f7320d1064673c90bd000a1c340238dcf0b2e397c8238e9103220f040308e7103863f545cf86dd1719064602380051cf21c3485e8dcf1cbe411c74882190b1e11c423a809b0712343c68685190d92144c2b585710b563a34738864d0416064436e86e90c9617542e982b709923a4c1b987550f3d1b260029061201a3a0228ccdcf0a1f22e41d6c8970f9e000210cce79000a165c09d8e7103863f544ce86dd1321026e73c90bd1b9e0014386804708c638fc85687d10f9e213444b888d1176237440a849b093a3a3c285809b08f211dc02f8e910ada3d247c085a720a616a4738828f0a2a3a2c326813b11b6164c0c886c904323e4c749874d0f45026e02384631b9e39e40028e3f215a1f3c44b8815217a397c823907100da3a44738828f0276236c030821b1ff5011e6e780050a1e20fc83180471d2215b404d80a7075a017c7c48f751ce20a3c099804d02fe205c42688bb21610eb604d8005008e3a442b69063107e143c6e785971d0a0fdc027906b08d221c44f68c371736225c17888b91eea3ec42d3800f1d0214ec1d6409b808e3a44831850f1b9e38fc7b68e851f1239c4026883f000a373c71f80471d2215b485687d1109a22ec2d38e0b0a321f3c44b88150a1e418c7b68e851f1239c40bf828f0a2e1f2447287ad00be00b4077809b001a01c47134f89836a42327b6c04f20d63f2c8564047a0c6143c6e782b51eda38fc7ba804700be42e47424f6d8a1e418c15a883f1b9e001483a8e850b1e017c1848f891d1e39c429f8571009a169c7b690aca0eb013c85d90aca0c7397c28790751ce220fc6e7804b20c6428284ec81d06c940d61fb9034a0c700142b887d10f9e213444b88bb102a169c81e853f1d22418c74750758a1e00142cb81b5215e3a141fb846b173520fe2878dcf000a1be438087071d223a3c7498679107e39c42b8804d20ea397c15a83091fea163c7468e8520de389a83ac0050e023a443838e8f107e))) (q (q (ReplayFast.packedGroup 6 0x3ef41048df89f0714cc29386b49dff37e43e38fbd0362082c2c681b510df06340308eed04130f7485b41b19c6e21bc77b81b11d2e150c8318e1f1dfe08246fc804920d116a6015804900d106c66fc8eff041206c475b804d20c6387c7c18e36836321bc77b8eff20e641c416388b920c63bfc4378ef70ad6082471f85a50b523b8429d853f0e1a01147808ecb04fa06c40b550738ca63bc2838d063041200046fc506f808a06ec13e816aa0d73f7c77650699de200ac2b586531f1f3e3c03450678aca0114849506390de3bdc6fc906187da3bc282cc1fb1f41043e2b5810ea08f010c78e50438aae0eaa80ac1bf0ab209ec0b5500984c240222dec5550e3a16f2437c2091dfe410c70f886f036e3adc2bb90469fcb153c7df4f838aee00ac7c1486f8412387c6fc8ef110de0fac7f285571dfe405c7768585202a1702804c54d029d3f967788e1f1bf23b8421483e3201121be4378e971de20f2c6fc8e1f0056410c1048eff00d21f247a78fcd1fca3b827e6c54f1cf121be6fc8e1f0056082481c886f0ad2161477690431f9a37e2437cef120b23b8481c886f0ab237e470f802b2086082420a80690f9208ac7a785bf1f7e152c782871d1e01416681c886f0ab2387c1048eff1bf241648308fe587e23bb42bac5751fc9418611585c0a0b340e470f82091bf215a42c28eed1fcb00ac7f2504f8802175a81bc5850b8121be2ac8df91c3e00ac0b4800f008a3b848278eb7206e21ba828c2430585413e77f85771c3e410c1049047a08e1f1c78d817d03f638da81bd0371bf1411e6fc90458056019241dc83b05c5410e6fc80491c6d3ca679487c6a05b16141f8902ca053155c7704f8383f601a47e9817c84133bfc10490391c3e40a477b8029001e21bc75b8df9009a019c3e387db1c6e37e4026807103f60252437cdf91f0638dc0fb804900e2019c43787c6a05300a40078df9034a3a5c02280411dc2396c70f83e9208640a477650438a8237e41f481a51d2e069c765819f1d6e064c6d68da90b2638dc04d804903de09d403381670f92158c7a790c71e01082677f8e1f041240e66fc83eb1de140de1f18ef0841337e401581931b5a36a48148eed1c6e012403387c90f8e1f543ed82091dee067c0d381a51d6e3b2c74b80610b26026c81ac1ef04ea0592104cdf900e2012481a8e97032e3adc03082091f0540d66fc802b032615640b481db010e10241d58ee12067105477843ab87e20eaa818c7231e0940ae2c9818ca053405c6fc502382d605a413a901b83d60c8a80bc575009e00ac0c78fdea02b19bc782500d8f521f4c0435009882a2e5a802c0570526430a7fdc24306aa0b0a7fac4ad08fd3fae29281689fc315640b44fd588ba0e6a7e7c83b05cd3f262b281689f67053c74b4fad80760dfc04e88e520d93eae27f8fe89f53199c7824f559eaa021a7d0c571033e05f2216c04d033e42b2214c429096210b21cbc03b072d3e7e12880c89f2701647f54f918d4214e27c5c1150259221e3828886910719d482586cb1106218a7c4c8230fc104460eb8538813312dc25f8438812f044446b40098132002404b4f85897a131c21a4f818ade15048284f7f8a0e04727bacb17091e2c1a7b9c409075d3dc6285812c9edb16042a9865f0b7d3d8e2a985be9ec3104c7da4e8f9d1e11227acc6651f8d0e5e22e83969e9b160c38985be9e8b0d641914f418a7a19542d04f3986d61fdc3b6451980ae146279ac48714c11b262a086c89e5703543d7410f9fbe194c0874f299f7a2672790c53d0caa169278fc53f0e12169a705c0371c153a4e2a5839a9d23141c1ab811c8f631ec404a4c37852630da3d8d0270f613a3e43c88608b5716ac28985a89d1b01c43d74e8b8aba11d2464c70311913a26284811c9d0b100c03a4e8186aa3ce273cc4151f7d39c62478ade9cbf3c4c08b4e3f8a821692713c58b079130de4ce83b5876a30da705c4151f69373e25b84bf0869343e203802690230254408817c91ef082c2c6818c91c312b447048eb89f61aca472c7e50019238e2c983c891c312c421a48d989a63e7a46bcf2f1efd026e0da809a90cb0f9c43248c98ae240a2463c04d204523161ee903091831ccc46248b18e66231a13cc57104f122be2ba906e9073013441c48ad8df6405a455c13b1ec522a619b8f2a9143015c839489f870e4112237c05b08dd225e1c09032912b016c84c46b986c61ae2106c667041904c60988f8a91271ccc7d4410981ee042208cc0f902311d2e399874a829f04c40a7410b81ee042a086c0f70219041e07b8106872b0dfc1ca439786fe0e5a1cec37f073922461668f20822f03e408b417b826605ea1dbc381076d05f6099817c8ed31cd43b4476b8e6a1daa3b3c7350ecd223e3998f2890b71ccc7a047478e661d1a3a4c7330e911db639a876c8ff3216c3fc48479142211a43fc8a1113d2136450887e8f7321343dc47d9909a1f623e8c84d0fa11ed644b87b490e3225c438481b9192206a2bfc8e10afd029647080a490672384419481991c22062422c8eb10891eee47587ba90fb23ac43e484991ee212241ac8f71069220e46088d89087235c421487991ae220a417c8e5105d1ece47287b28fab23943ea47a991c61ea22bfc8b10afd154645785508a4722b429148779156148a43ac8a90a4512ae44a84aa9093223c25548479126) (ReplayFast.packedGroup 6 0x70417d41b19bf200c4390904b1e0106462898df9020a3b8401890391c6e012403487c9100a029403280971d6e15c477b867d1d2e3ee40ed85690f8e3c6c0d8828f02f607dc33281c10466127417785be814b40e46fc8e3700920414770803100d21f1c78d87c9100a3d3c1bf80650162025c75b81331b4e36ac76582bb03220a3c16282c10492430c0bd80d1046a090c28981f90736032c02084551c3e3a5c038814f04ba02920c8d0391bf238dc02481051dc200c403487c70fb60b9c0c881151c3e01c404944178ae21c347d842e79d9640e46fc8e3700920414770803100d21f1c78d87c91e9e025c75b82e71cd90aee76590391bf238dc02481051dc200c403487c71e361f247a780971d6e105c14790c30a260aea20bc4171cda046c0c84417a07237e471b8049020a3b8401880690f8e3c6c3e48f4f012e3adc173c8a105773efc8198e1e837f14cc35a419180ca029c81c8df91c6e01240828ee1006201a43e38fbd012e3adc07480ed00be118c776857d076d029641680a50f5d04160828e1e831f019404b8eb71bf2065c0cd819f1d2e3b2c80a8ef6820b041477b80650086063c78e8f010a7e025c75b8df9033e38dc038802b0092424c1d4856508123a5c0c887c920c201a20c8cdf900561f544028085029e040c7cf418f812e3adc6fc81051dee15c471b819f079616a43e38f1b0092430c16388b90322063c7654191812e3adc2b88df9033e019402182930e1a39b42d380a70a8614fc74b8f691e01063e04b8eb71bf238dc02481051dee15c40cf85a90f8e3c6c861828f058e22e403285d506ee169c37c870705f209fc78041059c6e37e401580971d6e01240828eed0afa0f6c0c8818f0905064603285570321041603285570086020e1f8909280cb025c75b8df91c6e01240d88e5b005a06fc765819b00ca1f243e387cd1e9e1f6c41e80830a2615a42be85711dda3bdc0508ee10aae0fc470f80710cca025415d85c102ee1be40de82e304be3a5a050c02d07ce3f52041ce371bf2012404b8eb71cb600b40df8ecb033601943e48f4f01063b8477883e3072e105470f40839cb6025c75b8df9005a38dc0df8ecb0336012403287c701063bdc0508e970f9220140d8866520123c042c08fbd0b7902862ab81b10cca16046fc802d009201943e38fbd037a120c2e04083812e3adc0df8ecb1bf238dc0248e5b005a066c03287c71e36430c148817d03f20b1c45c87cd107a1f2440288bb1d2e028477080450aca3bc41f681050e1a0b9c2d382510a2e020c0b641059c6e396c0df8ecb012e3adc6fc819b009200b403287c71e36430c3e4880511763a5c0508ee10aca0114148817d03f21f546d38dab1c3e01c420b81050fd60ada20bcf730109028677881bf1d9637e472d802d012e3adc0cd8e37009201943e48f4f1c16387a041cdf91cb600b404b8eb7037e3b2c0cd8e37009201943e688890f8e1f6c3e487d50266369c6d581db1c3e01c404380830f5e102420a840d082e041405080b51dc2212c3ef84ab0796024c27a84f109310ade427836a837f396c0df8ef7012e3adc6fc83ef085a00b43e48f4f056e3b842ea8f0506f206fc77b80971d6e38dc6fc804907de10b401687c91e9e0adc77082c7117215c40cf85a70df21c1c780856110de41bc74b486f8ae21f1c78d90c3051e1f244028f6b029d175629d85430a7e3a5c8378f00837f025c75b8df9037e3a5c0cb802d1c6e012403281c1207206c433287c71f7a1f247a780971d6e17544ce8eec8bab37e401685d50a76155c43745d5836216047e385c10e420fc4780904b1dc106fe0d88559037e19942ea486f9faa3b8233ec041202917568188fc68b7b120c2de8f04890737e402484828a3f20f4171448387e20f2c835416b8082158c140816a8767159402283ae855721441b442a98a863e3a04bc1b10b1a38dc6fc8dad1b52082c04b8193031a062c00c800f0766199477b81a7034a3b2c74b82ab055240d419181eb086317540ec43b38362082c2c68193031a0184776818b1bf20ecc293864b0a0a0d643bc84831dee10c42ac85571d2e3b840d0802f1d960de411981db1de2387c20a80711eaa3f32241c1b1041616340c9818d001e062c6fc8dad1b52069c0d28ecb1d2e0aa41bc9035203608ca1d9c1b1041616340c9818d00ba0184007818b1bf236b46d483b31dee069c0d28ecb1d2e0aac154902287673bb41c08e6d032637e402484311c3e00ac038820980ce1f243e38fbd0fb63f7c24180930a3e3caa04bc1b10b1a38dc04b8ef720ca06dc332806100ba3bb4736843104121f1c7de8eed1bf238dc02483b2893b06c43328df90a76149c2ac85550c963a5c780850506b200bc7dc814f04c21de40ed8ecb06f208ca218cdf907960f4c81485c0812f38dc6fc809720c208266fc85a91c3d025e0d8820b0b1a37e471b80490f8e3ef404b8e97035e21ba04bcdf920c206c47d481b1041637e471b80490b1a150c01787c9100a053c1288eff1d96402478088bb1cb6082477687ed00c20e2416388b90b2e36b46d48431085e3ed432583590e1a16ac24e8e2707f2010c2b08fd70cfa025c1614fb58a4e14cc0d8842f08620b1c45c85971b5a36a438685ab093a389c1fc8043075e1adc27284c901520e3224ecef10f9a22243e48f4f08c60ee424e84431f6a411c77042098f8e)) (q (ReplayFast.packedGroup 6 0x147663f81a11a21040607f81011396273c01345138e36420a1d5c66b0aa6186a1c0c66b0aa640da154c1f11ea902460488d86841306dc10c41b591ee10e2048cca5012232e20c8c19700d102460488c8282f7018421a4091898e12f421c817b1a960244015807101fe03ec0c881b5032606bc0db85a91a26364c3e485431e9e20140a78fcd117609446b38cd5008603320dac20b009223dc815805d1af233dc1c0820882f7024426384bd087206d426384bd041640ac21a40918056012403884c7096a10ac69781330a2633dc048819b2182065c6a58d130cfa156466a817b013a1ec41bf83b31acd02460c885a91fa602420c8c4c7096a10ac1e583ed07c6364c3bd8d66812301c40248d2f0aee368c2898cf7026600ac26384b508560c5418d85a90f921f1c1638f4f100a3ef404888b9133a35e42c582a92186408428e857b1b261ebc0328665013a1f2c66a8d4b057e064468981bd04ba2e3c20a8d668323131c25a842b1f9a40246b3819100860eaa154c1f70056131c25a842b051e0a4c0bb829f1a9601943e58d931c16359c1d98d130552150c32685a71b5e1be482b47cb8b1619940e0871b04ba16fc6b3853b1cf1144e697802b00921f2c1f585a90f921f1c7a78fbd133a35e42898f1b21860a3c40845138a2615c42bd8d931b5221041f88e791acd20463e38fbd01fe03f44ce8d7900be03a22bbc1fb0aee20423e5cd2f0056012403884c7097a064c0cd90c1032e352c689855902f6025481387cb0872160433285c10796019a0bdc19303f6368c3328fc70e4636ba048c1330fb63c6c0be817b0122147406987a88553065c1f685710551431627b8118a18334bc0cf8d92a17b14f40cf85a4a177137c19c8748a1733c541b4502b80c240aa85bc82310a93f5e26384bd087115d61ec857491cb007400f8581213102fe47280be837317342c683150636154c0dc8f6d1fae1b4416150b58aa61702859c46b057519a633485bea1631dfc3ad50af9ad6335c6a7809720e236c266bcd151a9e19f466b50a78d421a120dcc13b03724262850c0fb01fa04b22dec4f70b7942662a9831b098617347b685390e421c6c34247d78fae021a7fbc0411fed425e38b8c92a12b118c075509180aa424215ac2b501d141fe07f80fb018d41ee0cd806a90cb152c432507982a23efa83bc41d07d23efa445c88b1f7d41d663a804518d541ce1c4843ca0e309f40b346058102042a2fcc5f90c0a14e2837c4d120d71eac3a44e938f223a4a834c791069213a48118f510d42411a831c2a1106f0da441b88528ba71cf42e984c8a0c303840728026a0ab13bc39a80f709a621127fbc2811fed411e30185f70a7140e635286ad0a7140d629785250d6940ce823811283d312fc25c847e83cb07a418081e4a0633c3c7b486230879011e27f804708792db627784f116d940a61a8835f0f49408e1a4875aa03713a4749501586523ada7fbc56302d93f7e1ae8fcb8daa14043bc4fb58f0e1b544f648698daa21a2419c63d10653ece3c98f5090670d743ae42698d1e0cdc2f4874511da23bc419882304d13ea63fb876a8b2316440c54fa189a2216a7cfc3c50d653dce42088e305813dae3168f6989ee1db2136c32f02860b741364f558abe05a2795c4fb1fd11f8605887e0837f156c0df861a9e3b14bc82a4f0589b61d22780c7eb103e078a77fc50511193bde2af81669de31b5c3bc4c3d8e6a1ccc61e42698286078c18182689ddb18b43b44ee1838e239c477882510461efc0ff81e30332195a76fc841086d3b2e27784829d6f071c0f34e978bde136c3a54e9386923d42449c4db112539b63c98e638d521d6a72dc40700e9181e3da88768bf7181c2fd8538909b13cc4264e3786661a543a34da789c60d1c27e878306b23d443bc875d0bfe369a437c34710dd387e16c83669bf318b43b64dd7897210aa6e3c55d2125370e3d587469b5b3c943a4445588aa107a3ffc8370ffd21be271886e9b5716340c54da78b12033a450cf0f0ed921be3cb87d4909b1af43b5484b8b3a197241dc15305090a8e35f823702e21dac7fb82a2905b0f0c29c47e18d0e0a1a2e3c62d0b8d1f563058f508b8f171c3b647cd8bd2223c80881e28d8f08dc0b887e10bab20a40ff45bd8ed615e678881188a67135c34687468a2f1a34436449d9e761d1a24cc6c50ed5120e35f876a88c308dc3f54455909a23c2226c56302cd10c606886bb058510b62ac816685cf0b9c216805b00b2370a216c2e71bae015c6e342e7809601340278e62857701341ed857d00d63f2c1db425d8aae15e20d8d00904c220ea0c8c5550aae3b7a0c7c44d0d8d04c62188322820b150c01787c90f8e201478d8131029e3e8419781c70ae201347d090c3046e080441487e0814b1c1c24d409788c23a4a032cdf9012e3adc03280a5032e063c0208e96814b029481c8df91c6e01240828ee1006201a416388b90f8e3c6c04b8eb70322430c14781b11dee15042d386f904ba0ddc17c425d814a40e46fc8e3700920414770803100d21f24402806504a209ec7d941b1812e3adc6fc8e37009240e40828ee1006201a43e38f1b0322430c14780a50f9220147a780650cfa06c40e08e9705f6153c128814e8323029481c8df91c6e01240828ee1006201a43e488051e9e019404b8eb70a2615c477b867d1d2e053c12881910362) (ReplayFast.packedGroup 6 0x18447149ab808a2e7a15ec353111a0af43bc496f9e263c3c27b876b022e1aec068847e91cb133c221850c8c0b137430248af89ba0da440e8604914f23cc444c7c31ef11f8619c84df0fe223a408487e110d912662798498910f13f41ac877891070ca41b24811874e139c81947e789ee3c4c7878117052e1daa3f2c35b02391f2e74584268f8b14141af877d1dbe0a4237ac8690da71e9c7ad467d8f0e205a334c0e71d2112a6270851085373c3c3b6876909520a6c3f5461d85a60db22e4c4390962144205fc071006602fa2e1cf950ed5161e284835f0ef1150e7d1850c8a3b1aa43ac45138c76205a24dc32d0a6511c626f810a885b191436987748843042c3fc88f30e910f960218dc6873318543af43818c8214e218fc7c502310c361ae863d0eed0ad6369839885230d7c74441fd838e0d94182829103f90ac621084230991070602183ae837314f437a40838aae020a0dac56d0df6169a087c05b021d05f60dd828682f711c40be4167852605fa080c1c10a2502862a7803d014103ce02d88ae814b00f42a78fb881433efc7a38fb8812312f418a831b09861a143a6877880db3d743a440398aa61c8c334401f812201b407984bd003e16140508623098e10ca00fc039003e02945c7866b0aa6064c2df87231949029618a80f30142188c00f866b0aa6064c18f82a903e2010407a8167020202940bd85bf05e6083c119417b8cd6154c0bd41018aa607c407a866b020205ee2968fbb0c3504062a981f102ce03d433585bf0d523eec30e40f3803e19ac2a981930b06144c2df8b8f0e260aa402080a48143007c33585530326131c18684bd096a02842e685811eda42d40798b8f0e421c8c3ad8617086a0fc47b240f38b0217343358553061a0c6c09c82a903e2010400b81670c32426481c82868143007c01c8553032634cc65c8db3032e066c15481f101ea353c66b802902ce35ac838825107ce36c485786750dfa1eda00fc193098e12f421c858711ee082c00f805d0372062a01cc66b0aa6064c01c85870b7e06d401c80a118ce01748328fd68143064c01c8587098e12f405088db0316082c21e40a1832603442a9866b0072161c2df83150636425c16140398cd6154c0c98315063631b40798c670142319401c8c71171e0afc0ca8293055241d422e8aba8073319c632809d18da015c0998597032603ec25e83150636130c165851308fe0b24647829f08da2cec06e89cd0fce0ddc607832b06ca215440d81ad18c2317401c8e8c814303cc6338c6d0cd6154c0c9831f097a0c5418d84c305622e3c289847f0592323c2bd829f08da3054050810111ca321c3be8c190c5a083c5f540a1832619ac2a98513191e00a40218c7501420ad460b85c31fcd03ce636819301e605ec5c782b180820aa20bdc66b0aa6064c07f84bd098603f4289867d191e31ac2bd817b051e0ac463a907f014200f400780eb08c611ec2c285bf056b1be4390888319150ac607f80fb1fb105ee25e84c301fa3d7c076805f08f503ce335855303260c3418d8c6501e603d45c78c6b0a26323c0bd828b1fce322c22f8265181206d63918c9282f7064c26384bd0e4240b47b6843281eb011415440f398ca19ac2a9819318ea028407a817b171e0aa40078f4d18e231b407f8315063603f41608c8f01e60a542bd8463110d05ee2a981930e4216fc29786af0e9a324a07ac0a118ca117401d837f18da04cc33585530326322c2a5904b10ba218c46780a50a26323c2bd8fe70cea229c34b88a504ca1cfc2e4881118d502960c9830d06362e3c14381f1085902860c983cb079e0e0463c406d8122064c07f80fd0a3a05ec0a0855f055207c40209071001e00a4022816704a201b4050907518fe3194645854107ca3f5438388630fca233c83688a718ce19d415a8c8e8143029407a8d2b19a236646b1804d0a960f9c82480a081eb03fc07e819f07de331c69b8ce51a46420438388631112425424d40a5814a33446cc8d630a961f2a052c19f07de331c69b80f51a4501b6048817b0abe064c0f8816704a2147483882a9008a0104014800f028212f418a84c3056201b447b877d08fe06d42a180a5196a32b465d8cb107de03d607a90808a8733cc6768cc119fa150c67c40a5814a11b46ce8d7119ba15043e5c0a101eb3d4c83640a581ea03ec0528135026e26ac4b78a07066a1cd478040a58f9633740528caa8f97012407e87cb19a233646678c9707de15b4380908108b6220c1bf807110ce2dcc06987b88f9702946508ca91936150e1f78701210219d43db40a5809201c47d68d631ade0fbc0528f8d00cd06d625e84c308fe00a483a8c6518ba319c6308c8f06fe41b422e809d00e2014423687e313fe1ea20bdc193098e12f4402817b03690ac607f84bd098603f402e82190562423423d80f28a3b1f2c2a1851d139d150e638854318fd1f2e0c982a90f96064c0078c828f971f2c63f8c6d033a31c25c7cb8f18d631b40ca8c7082f7131c25e817b100932e669981971a29329668d81971a79320e47b8fd69177131c21c48059176201463f47b78f6e229a408c1f10c311f2e3e58810971f2e3c0d0819b1a092e3e68f81971a11273e6a381a51a1114760d3851c917722ec69581971a2122ee0cf81a51a0920466a3819f1a3d2016636819918d51f2e0d3819b1a55150e0d181a718d5)))) (q (q (q (ReplayFast.packedGroup 6 0x35c268ac3590dae1e2c68a511f8f0e3f92886c339221944663f787f50fd6208c88c511d8582446e0b781fea2330c0c12981e08f5b02cc05b87b8840b08143d651179e264312865c68f0b3a3b4c8658ec8a22b443c57d5113940e2bea888c6510e91224655582dd162120de41b8890a21f0cc426c80bb021142d61b48687216944363f888e91e4e098c43647ff81b213d415287ff022d442e55f82cf1555432e2aa86b08fe742d41b2469f8fe609aa2fcc4df067217e4238469ba196213a28ac69f0a2a1a6a797c5071cb63cbc01351098652078a0bec17d0515441e19481e6a20b0d0c8678760a2070a1c0208284a2031f9c3f750ff89ee045a87ecb1115f612545704d239a462b4287dc19d1bb9311e2f78c46a1f3142487bc3ff0c9210e20eac1d51d093e367c68ad0a1eb15642aa8288a1e70ee423ec4ff08f943c678b876ca1df075472d50ed8f7e195a2bccf6909ee15e2875c55f0c31421e39e9086a1d3190c3238538a1cf038c06f8026853b13dc60b829d022d336639d8cd8a1630d0c35490b0a1cb0d7c284877d052211e421b50e389d203ec80d90950b9a205a870c6a90efe273286fc4e50ebe17f484a4d4f89ce0d046a7445188a2132286ec7f721b70ca41b5482d887210dc202882c9fa70d5c7e949f793ea27dc013443189ee3c4c78784309de30d6477850d98506158c14350d78d0e1cba86ac6bb0909434e1ab82c0a1a3017c077442587fe10e431a8424994b090c652430590020c12867c2850abe33e2866c4e50c121d82865cf0f182d181e69e81e68537209414d417582ee05d430350c9838e0782863c5030239430636b82c2a17b16dc39750b59e4a21b2857c413173d42662cd865ca12f141c7f4506f878610ca7cdc6e920a1376e3e088fe9bab3e6c0354dcb9a7a07822fcc7f920dd15861a99096834737546e581a31bb5109621c86390a7217e42b08424a12f1e3c6b3506d8b0241b2840c641210140de0a09036a12b1cdc2c388170a121624745508d84fe044a842c58d0c95420e282875d0ef2190420150818c8a40e283fc3391e4d41ee1dd8436a0eb113c36786a319f941ce2fd8cf399e614e2838c649041d38de27b8e371ed1108619c84df084141be479874a8cc7198c21b506d8b061df2832c3b920b313fc2194f999f323772825c0c7050541260b88ea88eef16fc7e385830eed40de0588282a0670e34264502d8c463bfa1c0c505085a0e043ae502789ea126406c8e36a0473aa46ee81a11ce9408612186d70581405e38e81c2a02b1aec3b34fe79b5616443bb4fe58dae161a654cca911e53f5e22d8ec29fab13cc6fc4fd38dba039c1614d638c76358a7e6c3591acd3eb66d58fac9f93136c20c87489f7701740234fb789ce11d223ecdcf08f93eb63f684369f33374c0cc8df69f2f0d7c3c38d66995702c46554f9586060a827c6cabf05a6298a7c0cfdb0d3922ae284835f11553d7e19687469ebb1ba43be4f558d523d4e3c889cc9e9b0cac1948b329e23182c3c8851c9e0b188c7f44eed8d7e3bb276fc5890ded322e19f8c8b05053b462db83f69d2f1aac0ac82889d27188c32b4e91880a19042eb4e8d87720fd23a7c74f1e5e40e2745cf2f019d359e31d8d669d1314147f44e798c121d7a738c3b9086d38de78881168863305c21881169b67141c6d8c63f1fd136be428836a9b5304fc6764da38c7a205a6cec2d313a136662568dd69b271cf40e983229b0f0cfc0af86ab05090a6e14d81fe9af3239c47987e710b135c636b8d149adf17a40e381e29ad7057c35582889acf14143ae4d638f0e40626a5c4df0672352c0844d4f8186044a6a5cf3d10d9351e80a8d3d90461fd269bc6af050934ce02e818c9a5f1abc1434d2b8182030c0134d2396220b5455f4d1b903a0daa455c8ab00ba047268ac5050ef1344e58280d9148d344618c830b050933f612386848f6f1edc01d4cf9850a0a1c0208168936726c44d9853897ab17a45ea4cf7848e1a8c7cc43c18daa0f02679c4050bad33b6122802699cb1aac3934cdd89ce044a655c6870515100e3738caa8803100420181d882233cdc088832299b3091c1914cd789b627d266ac5290a4a1bca668cc8b0515201e45f8806999f0c8c79b81d30a710e2e1c59072997701744554cb9804203ba65ac26f064532c6284835f0ef932b626b85e90e9132ae370853899531f0c1b54ca586ae0c8a650c0d909ea045a64dc5e71e09325e4e783f899270ef421b4c8f8a721b6c0c382c099170c640fa427384e607d236dc6d10db614e2643c6350c7214e2641c4ff087112061dc84808f9b0ce43e64c7f8e6a3e5a087c3d7021d15de029857698f315c485e4c75865a41ba638c04d20f5015602a908498db0f447c048118ac220423e5c3ff0f9506e62b581b8836b14fc0da426985ba09a220bc19d082d20ee19f883a98d70f6480b4c67809a4162632c0351f99318624b8e70848304dc12047b3826e1eca0e7c135039d210e1c18842905f0e0c41743fd87060ff262ec3350c09305e27b876a981f13ec254451d86861472238c33908e110b6282842c9813138423a4b9f807a3f925b9c4e91d252cee2b19070940f135c71b425d8b0a097204bc3e7210100ee01d8096912f0cdc74b405980b2225a4ffc7ab1f6d1c063808ed08fcb141c3f241c18ac207024e7c0451f912736274902291c7) (ReplayFast.packedGroup 6 0x14ac79743a3802a0e8c2014e3d996204b22aec7f118b910ce82f8432874f15741d34de386b21b848a34dcd8a162d743c7812c966f0cac194832d166d34be6978dc5891e124c57c4cb584ea32d20d1c73904863d120cccdc51ba237340cc81a5034537466e281a7033a068a6e6cdcd033e39ba6e2cdc51ba206540d081a29ba33a9c0cb8de29b8b39ec739819b1ba134f652d849714cd34de19f804319a134be5848ced890e2bfa654c31906160a2a62cc329065a26da613c4d11ebd2fde26884cf184d2d765ae83410f021e3c3c3863b0a0a0e2c21c84370962101c11782fd17ee32a462c8d2a903f23a440f4cb99e6e33b41914ca98682044a630cf2506d931661de83c516792fde09c813f17ed18363068fb698a305c47524c2b9496124c5214c0b865a32a47af4bf78a6e14ac69b4bf589360cb43d54bbd8926297a18fc4f1063d2ece26884cf099a310a5c8c48f090e30aa5aec63b0a0a0d6407d83410e72090c1918b5d08721014115822103b12d762038b5c96bf044c01384af015d2d7631d850508712d3e566849315a92cf66308b09091a2b92448caf909262c22413d0d91a5d006600c8cb8903f29cc56b889315951f3625786848eef443c8448ca08e97110484c460598ba0c9640e90da85f73c5c426426986be437a129c4f704a50956216850504aa17f47ce42538e6a0c9c0e38df911f2240441091590f864424129836684ab1d7c89883070ef1059604085eb0c09032655581270452209c11682551eb6141444686410246207c58783530ef23cfc17d8a6302ca1b7c0648325067a291c3e6874b21962fda064c35314c60bec79f8fe7148e03243e68268819311343bb80c91a7a39423e6cf011625059679f83531fce1ce40768d130f9a0cf40b24827845a09547ad8505111a19040918353103e3f9c3bc87391f960dcc0768d130d763cfc413816586ee33a47308dc51ffa065c0b28e5c904f2d8c5c887ff1765207e0938229161e08b412a85051de2298c40f833d0f991d2e5f18bf516ba302c62c8d6f0bd2137c41188ef0e961a54628481f845a09542828b0f1de2298c41f88910f9a11343bb80c91a7a207c2ce8e4102862f742458bda903f302c1bb8e3c84d32ef45fb826917e91f365888b1304d229f2098c0fd02620472363d0ed11f90b3e2ad861a84ab049c5558255024608b4114821f0d8e2c3a151c2cf05451b1e58a86c7164a2cf4599882716711b1e3e68a950e6a3adc3168a7d0662071c3638abe8f9b2d8c5c38b89104e2e4212acaab04aa048c58782cb069a3adc114821f162a28a45238a7d152a2bec27b83310c5a071c871910e84ab2c5410f8229024608b458787cd164a2ce45998b2b09ee071c0a1832f1dee2d7c19e8b4f03c6095440f4ef796562ccc0a182691dee0bbc5ae47cd961e087c114822d0f9a0cf42268a6314fa2a540a1862d1cfa0bbc588859d1d363db474a47cd961e087c114822d14c629f454a8b130286071c3e64ef78bd23bda780ca29157e29f40e3833101f208dc39984df0bd21fac78087ef11ce1d2c1328f268d3f1a4434f515f9bf23cec64d511d957e2a54413c62d09ee03e411b873522b2071c47c87fd104d442e79d8748904f209c3b3915f03fd438e39a87ef0fe244743f54ffd8022004c0ec8ffc9817302c0a18be29e7f442c5314e8b81f63a2a448c89114c5344e6898abe9d1713a474546b18aa63cfa124c5630d61005e29c801702d904c612783228043008412481309d2f0bd474b42b986be03ec39c83491e6e438a127c2b9049d45ce280875c9ca3391c72881991c7945c609f8025003a03ac164516f8c2245b63538758a2d70c1c3ad50df81fa1ce479b90de8eef0d4c19e87770aaa154c3ac424f81561a0412747ff846e1ffa75bc0f701f22c921c8c3911db9078678b8498821b03dc75b81e102193f1e1a28cdc9edb3db47e385550eb134f669e8a289def3b3477b8e7c889b113477b8758a2d31b740755167846e1a7a8b2c32704d5458e0548f76a2c3213c86d515f853e045a8aeca07189d444e42888e92225456e196874888f71b3c227847a8cff163c33f511d91f2209c3b386bb223945660e3832f0f751d2e199874aa2af23a43a2915590421eec12c81e2a2a717a419b88e9188e12943a44c47838e0cdc39988210f76094c6b74bd5988e179c5ea4c47988e2f821ccc347073145461a386a10eb5453e1a38322a29b44343fe4837859a20da34fc3310d3e443a84ac35f0e7203f479b90951ea1452e36b877ca12b17fc84a51498a0a14e420186450ef9451e12582c08ea312b43a85063846e418a89dd13b0ed9418e1669062849b1cec1268322a28b0c9c89b514386560daa8a0c3b907ed44fe3f8910ea27b443c79e8a06a2770ce447c8901221a216288ec303046a447234fc0bb0d3d44e647387ef06623c9c12d886ca22f445c427513785b60da289ac84f1e1e2132896cf0f225a3da2899c1dd0fd544c615a912989ca44a2897c3ff041610e262ac4f518a944b6311820ea257176432b51298c1e3e4635384529ebb0d647ae475f89ca1d7c3ad85fd0c1e3e42893c5850a714466272860908e93f963c085129f131dfc7f242559e1e37e20f0c25f04aa3e240f04eb7865e446269ec0bb15f5181675b8d3d0c092d3e2ec85eb0ebe2d3a892ceed157d448e12b81e0a2431e2c3bc4d7186b2)) (q (ReplayFast.packedGroup 6 0xf422d815107392eae0028ef504c23b1a5cecb4b0aa6156438d8717170f37ec74c81a11d992d7647186dd11b5127e22d849e969716d42ab85530b62156438d87130e2e2d2c5d58c0f0e2e1c4c38d85b30ab2154c2ab85b516962e7437c836316ba17a46148229170d2e762d985b10b6a2e745d78bb4979b3d1c1ce4baf89222eba5d5ca6514ba179c1b186f916bb3c0c7668e991dc6098401e8fcf20112d3622d8ee28a2b3f6c28a4b4b8b6a1c4c2a98717168a29a25a4c4e120b614425a2c33d0eb127fe19385e913fd2cf688b836c91ab3d7c37f8368919b0cb42f48dad21b51ece3548c2e8f43397446547998c121e0422942558efe0952265c33d0f3239e2157c5fd209d0ab639a81c71ff237e2138c3310211091e6798436838b142c156838b048e08ac1bc866d0442199c41587a10df20bb441584cb05960d0407d8251023e1d4421b90cb06c2044c23a8f37018603041388d0f038a2de471e8e51055e1ccc1968c0b06da213c4288f131e1e233407c87bb0cee1ecc46a8bdf0bde311246ac48719422aea3d9c11701460a7479c876b0f6615cc23688d50d9523365ae88af890e290a442c7c306d920ae1a084e9211a30ba265c4cb08ea2eca40fc2ed20411a761958bcc898f0d1c8b741fd905607f2082c19f020901b6268806c8867017c7b942ad84560ab2157ce5118ea38f2156c433048e0e2c333866d0d3a142c17687a11ffe34bc2638c83055e0ab40f4469d8cce08bc110824708660bf438c87910cde19b41c5864d21961d4417e86f9059609442858475025a2d4c07e85070872101420381d9103e1a740588271023607a47288b3706da21443f881091c7a221463a469d96a622bc1e591411ca238f459b836d18ea302c42788511e1e1fc4442810b1e16117c58184ef0eda1dac7d286750d39221650b85ef169a121c5a5469d8b96151420c84491102221445e88cd117217cc34e81b903be117c72048af965e2cdc59e8491144a29e44578aea967b29d45108ccf15b52cbe56484911599207e1fd850b025a03f45a982cb139e32d41fc811b03d2394471e8c4b16922cdc1b68c7509de213c4288fa51e1e23a43b5881f0bde3f2421f874f165d207e3f8881f20aa23642328c3e903f2d342468b448e9f0cac876443386f6091a126c0ff0499091e1158667048d0f2627f8432848f0884117866f0cda08c41c584370ea211d481583c90f220d0c61786ad048e1d3c0898281033234f23a7c75108ea10dc2858343185e1ab412386a52196026409685070872101420381d9194a2cf41e184c70dde046c23f43c9886e1d4423a850b0f42207c1a0811f0226030c1e483b920f630e21e4c7510682044c06080c301f6142c3d0843720562eac1e48d0f02723c5a1e4cb7907921d3c728805f065a0b141b586bb109e3c3c3b58c4d15d12eae21b902b21960d8479b8d0f07922eac1e38c32903f142c3a88475025a207c21b850708720fe481589cf03320ee41fd8b531ca238f452e8a1514d62cdc1b58733181603dc2778605109e212422b8b84965b25744ca898b0c0a264a40fc50b025a1e8421b8c970e561aec4208f7f06220c1c14380b1103e2cdc1b5884f10a23c3c3f88f0b17a228c240fc81f11f23fac5a98b2d0ed62c827f5c4ef15b1325e285812d0f4210dc81586870d561a8c64b81691e2f06646144c978a0e2d4c21b8389002a20b4625cf170e9d30a652f849114b5309624b908e96830cd40854b2d965a23e444d876b0a1a30a421f8c24965b23a43f08b4111262cb261cd07307f130ce0cc828102d21cac29486f687932eac1e48feb03312f3619a8bcc8e9f1d3c61c848718651d3e24684911895131e27f8343086e1d4464183c3098e101479b874e848f0e241dd8c9707f2091c87150eda13a042a871c1c105052de627784f109da2de286fc4bb0869436679e88929a1f0e2464183c51a1d432e25d84c5087141ce1d99072a133017c1e450898b2614e2123c13f048d41ce1d781c10a521cac14282430ded33ce64183c8848f0c641238cf299ab124421f8aea97572eac5cc848717352eae248848d1755159e3558566875333541d4456782be159a837c53903a641ca82fc32b1f492d265a48c4d892212346264c2f86861d822e1c5c30a192f46277876a969330945e88b490c0a30ba79cc4ef1c7a39441968f38a0670c4418382849ffb36ac0c6835701c63dfa7d1c7ed0cd2238a7b6c4ef06523e923a7c3430e9e1d827a2c4ef1f493cfe2678f2f899a2baa793cfa306d93c962748760979b0ce45e64ca581fa329278bcc0b1ca13c0683384289def33542144e7b89fe41ba739c32b021539be2af861e96bf0d046958da916bd39862aa85590509055e0ab8043051139763e190da966b0cac1948b349ca32b342438ace9c7b2c042438b0a9b9b13442668b009a6f134c26784cd169533560228d36999f0cd44574b77868640e43b04245848a0c74123903296e30d046d48287050a04e469541c3827204ec0e14b67833224425aecb6716ee17bc5b84b5389a2134c2678b5296af0cfc667438b8c7614147f4838a89d7134426984cd16ad0e8e183877c87170e2c31d87c51b990e2e31d850b16ba1e04275878f0f0e19bc110822b1c7a141421c8405080e076421b83bd0772131c1c583f9025a0a441d18cd501de004c1d743a385221ce406f83a3075e) (ReplayFast.packedGroup 6 0x5b6128802902d91b766348cf507ba3c7c681871119f50b9617283cb186d0b9639c86f10df21cdc36e87131912365c1ee904105ca30445a28c128e271ce4389846b18311c4e316846b18291b762358bea8d3334846758d4308de35622bbc0710aed1a5e6ae87031b7118a62c784790ded17d639e873b02720e1c2b285388b07151422d84130729155e2b785711a4d14866bb8d6507a6320228ac4430bce01b224fc54107a2403a244c5710b4d086613187b6841319442e581df0be505ee2b8817a836f18b463f41b389e23e92037c5c500de160c2e041b18686138c736415790a202963f888e911b221b2041c2d506d101161a99120807b1c5c104804501421c6c3898717007a06c41f58489014a020c0d98ddc81070fac6e9808304c2055c0218ff11b8106c60db8eb2807b1c5c24487170e26029401e804503620fac0de800483631c5c38980a5007a01140de8dd2814b3bd41f58dfe807b028438b83cb108206c41498045032600f437c80a5212506c673583eb1b91029601481b0808b0f2c38b804516ba1222022c7170142029410c80430e261c6c022839d051229545d583eb1bfe09846e9448989120f6c1f58ee8891337d41ea8df0873b408c0cd81951ba5086638b8208814b1c5c0528209841237b41ef8df484130fac1f38edc832326646ce89de814b0f2c01e90928143028438d87171bce0fac76340a18e361c5c6f387170e360294733804b1c2a00ac03387170e36029473380a11d8a11ac025909e81431c5c38d80a1007a1c4c1f890931da6010c02282891ca639f41328aa2814b028438d8717014a3b141f88840814b1c5c38d82091d52028438d87171e520294439899c814b1f647168ec7014a38520a2c02f0321029601585a900e2064c0cb8e7d139e03d40ed8ecd0832021a050c7170e363b0c3898ed31bce025c43387d1006202840528e670096019a052c7170e363b0c3898ed31bce025c43387d110ba3ef401880a1014a16ec10c8ea9009a019a052c8411d8a05140db80a482a315f47ee4145843202964ce8ea8807b051403784890b6a155c2a985590b6614ec38d87130e2e1be40528151073a37fc6e98de7007a116c130851520110e7638b87130e3614ec2d985590aae16d4244806f028a154c0528ded02a30f6c1f38e831dca3b0c37c802f04c2053c0d8880310120a3c78d88cf0d32146c76c884111b63aac8028e68814b02946fd83e71dc5029637c80a507b60f9c7618ed91dca3a0c420802f1cd206c4147829311b63aaa052c5e90bce374c6ff8ded08b6029401e8bcc828b01bc2da85570ab216cc38d85830e2e05141ce83e7079e238c6e986dd032a408c6f8806111a50516037855701431c6c38b8bcf1d8501be24481510b6a154c2ac85b30e2e01bc0508c231726406c28e84c722522cfc5fd8bc71842050c04085eb1c19028603784890b6a155c2a985b30e261c5c0508ba1098e44a45cc8b810c522e5a050c7170e261c6c2d985590aa6155c244806f01420b6473e86f90e2e1c4c38d853b0b6615642a98557091201bc050852105b205142ab871b0e261c5c37c8ed3093e3b0a290c2d91da63b0c7668e7d173a00f40a1839b10c2218c45f88cf0d2e14842fa8443175502860508c03098e44a45ff8bbf17fa18a62f58b4c81431474573406f891205442da85570aa615642d9853b0e361c4c38b8a5b159218a40378b8b185e0b4c5fc406f8c521c5c38d85b30ab2154c2ab85b502a21224564806f171a0b347618ecd1cfa179c2f480a080df18a424487170e3616cc2ac85530aae16d40a88ac905b23b0c7668e7d0bce2e7c42e8fbd00de27a4754406f91b616447168ec5041601bc76749e9832e379a314c4890e2e1c4c38d85b30ab2154c2ab85b502a2296c56486bb0dba1b5c56f862917460b645ce8c348c531aec38b87130e3614ec2d985590aa6155c2da848902a2296c56486dd0dae2b7c1968c05173627a44f582d91c3e3b0c7698ecd1cfa213c34585e70bb63c3c5cf876910ba18a44524c058b6605445648c018d762d1256fcc05168a300252dcac904a214ec35d8c2f14b62adc36e86d704862b7c5748d87050a13cc53a83410ed617a451088f911d242ea52dc2d314b530be7618ecd1cfa179c2f4803d20f130a668d8f0a968b13cc7d48f78891316c42d98ae30b622d1457e8489160d2d162d885b502a22d1453286dd15a60b4c5604bdf85a629925a2cb450e2e1c4c38d85570b6616c46188b9d9fae3b4a5a2c7130e3615642d885570b6a299457e8489160e1b745ce8b4497ab1fc483f4bcf87ce379a5cecb9d07ce236c73b81971d412d166ef845b1bc9054638b87130b62154c2ab815116892d2e0ca8dd8968b2d2c1148b4515062d140938a2f066a087c2148a9b02ca2bd25a5cb45163105465a585570ab21c6c389871702a20e7422d8dff1d3a0684769415182a216c457e439d873a37b25d7c12714552e761f383db1d82068473f48e391c6374c0ca8de691c7408c6f688e3079e37c25a6cb4d1e052e1e5788a7f010228aa5a4cafd161e124457141518e2e1c6c2ac855316962e1c38b81510b66154c2ab8b488b8713bc2e14b498bd208a45a48a7514fa124453c439d9d06068476141518aae16c42ac85b30a761c6c3898717173a04ac2f485e702a208a45ea415182a211141148bce82a3001476e8ef51756))) (q (q (ReplayFast.packedGroup 6 0x17d432682e7021e349c6bd804d0a7a193c6be858902da3602087c5f50aca0e1c39e84c5064212ec25981390cfe162c0878db50c9e0192087c5f50b16043c6d28d350a7a01340b6c2e504f1043e32786531b1101ae1f78c70805b31cc690802d1a8217d40358d430b0a162c6a48d5102da17d42c58d510b0a352408788b31e36319c657410f8bea16146a482e5021d01ae03581bd1a9101ae6398d21009a0f74035908b021d00ae0158068821f31e46a682e70cda3572016cd21005a350c0de8d490a8231cc1e9857d009a064c0c0806b8c9a0b9c6a686551a8900b639e873b02720e240168d490ab2449a016cd210272005c639804d005a35642bd838903260fa4035858b1aa2043c71f816d8c9a193c1738d4c821f0fa4018804d205d01ae2bd8c730062064c39e873b027214e42af81591a9a05b445a8f4f1ec23512016c38903261cf4262873b064212ec2598739108211e42c7867f07961bdc376853b0b6a0a3c37c817f1a91005e0c98317063a0afc0de801718e634846a48ceb009a15c40358d59036a00b46a0810f0a821cec39c8e3f0b4e193437c82e711ea08746a6410f91720b1c0b3402d98e606f46a481b5009a1cf42628321097612cc09c83870aca19fc6a1908b0bea16246a884bb02720e1c259873d098a0c842b2867f1a8631cc0de8d49036a15c40c9873b0e6e043c6aa802d02a607c41248d4d0df2414a087c53f021e3512016c4bb02720e1c259873d098a0c842b2867f1a863fdc666802d216506d61f483dd1a82350c2c785f480d7005c6398d21009a33ac0de8d49032640f440a8f1b058e22cc03581b507960fa48338d40836b06d46aa8ff7215a3332035c1bd002e3524690819319d640f478d88b30ae231cc0f8806b1a9a0fb4790416d8e761cdc2a083e90b4e06d437c82491aa901ae0de80171a9234840c98ceb207a203c7a78c7303e2353464c806b1a820b9429e8d2119d640f478d88b30d7615c434c85a502da08763278d5080d700ac29e907680af10747df401780d6015c00b8193037a34b47f18815058e06f4696804b809a064c8228ca2802f01ac18e8317057e005c02582e7043a339c69882970c9e2b0210ec04b0e0615b402b8193009a3f8c40a8f1b058e22cc3db82e703264114653404b8e06015c0c9864d044e012c2d583ed07d234a46b0846f1355012e38188b3116e22e478d883d058e3f8c673804b052e0b8c0b382511356349200bc06b00ae0c7418b82bf032608741138017093f34d402cc6671a7d005e02c87030ada01347f188c91e360f2c1f483dd1166168c29d801708df094441c40178e7a1cec09c87131356005c2c58d6c843b0164173846f0a7a0874698446f8e0615b42d188b31e3611bc1f68fe3093e34d2237c46f009a09e2237cce7052e2b0202cc7030ada1934173821d1a62339c69a853d0caa012c24f85a7116622e47de82c700b2059c237449f87d20f74237c16d1a4d0b9e39e873705cd08760268f49102a0b1c000804d1e922054163816707960fb41ee871302da419c6b6416d8b1617d46b04057837a064c6408c6f18d21c0c0b68057076e32242c58c7b043a11ba02bc193207a3c6c45980570e0615c446485a30796150410843b78e7a1cdc326864f190a0b9e0f890ea82db064c2fa8c770d920f8463e406b837a0c7418b82bf03261cec39c816d00d632046378c69192215c428c858f1e3617d437788b318ee1be47d8406b87121cf42628321097612cc09c806b1a5a339c69d804b0b1e19fc2fa85631a4a34e41db816680d70134035858f1b3e33fc28c8815058e059c6b9800105cb0f2c833416787d240fa035c04d07121cf439d8739027217d429c853b0ac60b94035816705ce1bda0b3ccff1b6e1c240b342e78ae2013439d84bb0e72130423f86ef0df2059c2d38cef19f60b9c45a406b85ca35946cd803100d60ede3e482e79e9e025a172c3ef07ce35920b6c1bd063a0c5c15f819302da17d4172852105ce0f741f48d5e85cf087463d42e585ce1cec39c83b705ca32046378c9118ee0a4c37785410df205fa172c3b70d5e0b921dbc73b0e7233d467f8cf119de155c37b86ef08c61be41db904d093d1abe14986af112a14646bb46af8e761ce44098815051a0b1c820806b08c600c437b8d7285cb1cec39c8d2d1a4e34ec69286ef0a8200c437c88c482db06f40c9856902da34b46378ce71a4e0f7417287c71f7a3e4a172c3dd000105b60de819302da16246cf8c9119fe36041ee880d0a3105b62b482e7037a0c7418b82bf03261ce42ca816d052631a467a8cf107ba0b94378908b0db90b9667883dd0a4a15a439d873708c61b641db887111723c7c3578cfa82db15a40de81932186204c40a828d058e21c40b6846305ca35dc6788c7b20820f2c1f48713a0ce357a172c3b7079608741ee90670a4108761e58c8107a208468338c7682db064c2b490c31e3622cc409883d0a4a06f439e87370e721bc437c871305ca07dc108821d0c3205b438d8c81191232143dbc53d0c9e168a0b6c569032605b46409053190905b62928569118e05b417147138ad2064c6bb87131e3e360c3888d7e8e270fbc63d42e58e721bc437c81930ad2430c78d88b3102a0b1c409883d051a14940de86dd05ca193411387130e3632041eb8c7c8e37064c1ee82e30a4209444d54713832616ac64082e300d6) (ReplayFast.packedGroup 6 0x13c6c28541009600ec6c6870702da001c6a281671aea013c6c2803b1b1a1c1c6b0854100961cf439c858b02fe0194326864b0416327c694802d006d01960b38d75009e36140038d4502fe00ec6c687071ac2150402581510b55001e0b38d75009e361401d8d8d0e0e06040ed8d6118b6012c00b873101e634a446d8061051e0acc6c7800711ee362a003c56d0cea15041bf85cb0c9e06e445688b511661d9445e8f4f2156234403285f1026a001c09b86cb081e106c3a0818f073503ce0b38d75009e361401d8d8d0e0e03cc6b0416d9b1605440dc40f3809e36142a0804b01e6054645a8f4f02a103ce0d784888077059c6ba804f1b0a0e246b0873d098a1cec19084bb09661cdc09c8563007619fc29c85690b16362c32780f31b1e34a42a08d45033a05b463e41819ac2059c6ba804f1b0a150402d804b002e1cdc09c8c9f0422362420e80371e9e22d40da8d8d0ac6060401d8ba9170634a42f48c7918f906d634381bd1a8a05fc0da42118e7a1cdc73741bd8e0e358420e81bd1ac21cdc22d8c42837b35842a080371e9e22d40dc8d8b083a36440de87191b1e15b422d85a10bd22f4a0decbd70bd2199c62441b59b1a358439b845b174a2e142f78bb0835f067c63e4181802e2cec6a2817f834e31f20bdc05b00ad059e1d8815b898a437a0acc4190891015e39e87370abe015a0aac4191939054601b8c9e80af07c430f4037806e015a087c56301e709f435b409786f21e8a025c3cb012e1f7c02580f307b20f4c6b040f398fa0f3463b404b8796025c3ef804b18f6357c1f18d74812f0f2c833805b898a12cc213404b8096016a035c017098a12cc07a842a809701ac027804b05ca3592035c04b07960fb48338d6080cb172c32785f280b7012c1e582108097012c1f083e918f9012e027804b1901013e09c8559009d012e1f18d84802f06bc00b404180623d8201dc73d0e760e2484440178376005a016cf430911005e0de804100b6005c0168d2d00ca00ec6cf81931fc62054163804a807712ec01d813909661cf4262832100d635941c3867f1aee0f6c0358d650bea16246cb84bb007604e4259873d098a0c841c3867f1aee064c04b406b80760e3c018810f01e631c43e48f4f02a236542a3806a82a31cf439b81f10c3e3fdc204839719a503ce1c7810f00761cf426284b30e6e03cc6ca81f1084e187a087c3cb10821482079cd9b0a9601ae0188ca3083a3efc43387d118e100ee02681930e761ce4292856302b615940ac8d9b1aca00c40358d770a4215f401d90c3051e1bdc23182ba80d735946cd86f9009a064c39d8739108211e41e586f7051e00ec861851b043201aa01dc80f1e9e00ec035d00119a501960de805b008200b400b81930e7a1cec39c813901e617d46b2837f00ca0e2429c853b0abe158c0aa8d951b3601ac23c86ec80d734b409983170e6e0c741608d9f0af60a547f186ff0cea19cc60f8bc50bbe148a032c1bd008203cc2fa8d2d032635dc290806b0e761ce437686ef08c60a3c03240f380b601040de819300d6163c2c48d771b2e328c2ba8d84812f03cc65b406b808206f4696805b005a064c18b831d0582367c14a8fe3102620f411781930e761cdc39c82e71b2a01ac37f8da11b361e7c170824880d71cdc39c8c1b183e17a45e28da104461e7a032c3b502a1016e02081bd1901013e39e873b0712449a020c02d002e01940208c6f18ee013c0298c62809f013c63d857103261cec39c841711663c6c7a490c319220a3c314404f882e0f4402d908a808301940c981810082013c63683dd0ade01ac04b85aa80d70f74027908a80830604032802d002e064c09c80411a4a01340358fe31e3622cc08783ed1ac1043e2b888c9012f414c32682e71ad101ae6af873b0e7235cc08784790b1e210429d86f707960a3c0bf40418302064c2a083e900823d3c45a85ab091219341738d310caa34a2020c193002e00b40c0817b012e0fa42a0806b058e22e42d384890a3634e40208219199101ae0c9802d030205ec1f4806b02ce34e401d8cc880d700c40c98017005a06040bd809700d6010605380410e7a131419084bb096604e46938d3b071219fc0ac80ca812f0fa42a0856d0b4e22d44598f4f1e363f8c04b8d3882f70fa42a0819302f615b428785a682f7158c1f485410e7a131439d8321097612cc09c81b5071214e433f85690b4e22e4163817a836b0fa42a080311a4e122445c82c700d50606386802c82f734ec0b3c04d02cd043e39e84c5064212ec2598d731abe0e2433f406580ca0ec42cb83f720cd01962fa85690aca0e1c01681930e7a131419084bb062e12cc39c831d027201946378c7b026619fc2c582c1192232243818295076e325408782e7183a274c642853d0b961edc45a90ab0d820f0c60a410f8bea15a40c982270cda26ac64282510f6e147c45b406582f601946bd82e70cda360a032c17b005a043c2b283870e7a131419084bb096604e433f806503e20b9c4d5866d04a21a5c69f88391b7101966988065009a0fbc464417b832600b408781810bea162c25d856502720e1c259873d098a0c8433f853d0ad205ec38185a311720fbc1d6417b8a7a34ec6da804d07de05ec0fd8cbc830314f40c9802d021e17d42b48d2702da36042c48d7d030222cc78d8c67196506061728c7882db1c0c81d8fe2821f)) (q (ReplayFast.packedGroup 6 0x3382398c91f059a24921b7c025002a1edc062829f027604f409f87310faa0c8c48f82cd06de24923eaccc90526330a3e4c13b027a04fc09c82cd04be2494683835106451cc63988907017624d2398c7b7123d0a7e00a802501f61edc06287c9123e009400e80fd0e6203a409d81390faa347c6848ce919960a7c1328d571aa61c446ad47d5827604e43ea825f19c60a4c68247d5998e0a4c66047c992421cc618a80fd02760074012813f0e611ede00a8025027e04e482547ab81f61cdc1a48f368ecb14c409d8537027e0afc16283590dd91d7e42784a11cbd1d763d28f508e83252c48f868f12a11cc615f91690581175e1aa820e897317dc398875d095a12e47a8830b0bad1cc618383131ea212c42eb472388063e1a38dc6e50c9d1c6616691668e2718f43be470d83063dea384c05f11c11c1e27885148e073f1c08984e90c2d1bfe27f83b90d651bee85c81168de31ccc26b8844855f075c15746ef899e1b762f786ae8db711f421b80d10c4638da0c5c18b03311b2e2f887788d931b9436f81448d8321343fb88de8d6f13ec23f84af0a211abe1968dad06d51a6627486978c2a11d233fc6d50d4217ec327416d865605b446f467381622f52327c5010ee90b3e274901b139a17cc16746298f060d0c3ad461f89fa138c3bc85f10eb917ee3228641028900ae1f1802a8beb265c4d68143138514be3ad84ad096a1de479b82b48a5b373c80f403180620f8c026888a8a4314b417682430a5e149429045f3868e45442638f510bfe05122f8c5891ea2173406745ab8dae221a2d3c5cd0b1605122d2c119017f41fc05f84708b2713dc2c945a391ce168685d85978bb230222c9cf0f0eda0c763118f2a861f0c7439b830f000e0a0c35b45858a0a101432084388b071bcc0d186ec80af015c5b8457d80ae2d5a2bac05720dd15be02b8b768adb015c6d4456b80ae2d7a2b4c0571971159602b8d2a84ab015c12a456380ae439a2aec0572291155e02b875e8a97015c874454780ae4202212c0570849150602b882c8a7f015c643438180ae0e0229ec0572105044602b81108807015c20142b580ae0ad229cc0570bf5148602b8c8e8a3f015c36d42bd80ae0af228dc05720c1146602b90688a1f015c82344c580ae40e2260c0571b4d11de02b8476893f015c7f740cf80ae033a0a2c0570a71009e02b8026820b013408281448913140436a877488df00d40ef87d70299116e1768f7a888f111c6ac4261800e09846858d1704c63312130ccdb04c209946664447800e346412f8cde805731947e8802a828b01340a2441b9f8a0d9a20bd15910a1103e69f819719290fe668d810a87eb0f0c02343ef86320c2c14141e5828607921f6ca5914ce0b6c52a43e994be3cd453143e19ca22b421efcaa9090e2aaa1eec2df06d90f561938e1e87a70cac04143d189a2302a1e7c4fd0ee90ba61a682e8879b13bc6fc43b78f0a22321dac7950a390ba6174905087673e640cb81a51d690ec66fa81971d650eb679d88928737442c7b44397872e0e6c77e86ff1d910e6e37d87091da90e5e7698f070e063bea1c7c3431cc5059619a81648713139430c4387859a0c9c85c8ca08643134c19581b2862f134419681b285cf1dfc6b842e589da1452171c38b1acd0b862ae889a858f1e047e642bb86be3f2a159cf1319410a5e07582c4851f1414325843684fb167c32e42798c162dca124c60916e5088e1a3860b0eb108761a387d484330c1c6b3421185b60cb43d5885a837b1e1406441b98692044a0dac4e5216106be3548343050d067612183592181063e346817e83030c9c89a913682ff0cb46e1417b86661eac503416d903a04220b3cedd083a38620adc24305d20d3415f415985ea054c144415591d2281a0a8c359103d043e27180f389fa1e0c28840618a02132202bc06100ae0e241c380f31bd20f546f540f387be0f3c6f7405787ce015a02dc05b20fd025e86c8c5c80d704d409b87ba80d31164424406180c224aa032c3390fe223a47e4847080c30e241c383f480b73cf485d40598d0e02c46a5405787120e1c1f583db1dad013e1f6854100623efc7e8804e80ab1494296861a809f01241f68068809701c402a4041866e17a4268874880773d4480d84e3025900b619c87ab2175005e081812c800f001c03583b2800f005c0ad800700c203ca003c05702b6013c01d8007009600b46b28d2d0062151c209804d1f7e218443388790fa201a40cd8d490e6e1ce422384490a16193404b8da0805b015c01d8007005a34940cf815502b6013c02d804b002e0fe45cb402d800e015c32a803b00b6012c20980411e9e22d463c810f034e34840168d3900ca15ac02c8d34821f012c01d8057000e19540208f4f116a31e4209805b002e2e9c71f856b093d015e003805702f635a420a8ca680af056c02783f902b6013c01d805b0096005c2628b9700ae36540cf8d310b26018447b8246807700ec0b3804f18f500ee0b38c7b00b600ec02b8c8481e723dc86540658b061c1c7a788b51e81016669c845b00b2310201dc03b0712001c02580170e7a1cec09c8c81191231dc2c585390ac632343838c5f0caa14f47058f4f116a16842b88c6f00c223da01dc0070096320463b8c5f1c16218443c865102b100de39185be805b1cec39b810e800f016c00380571b11001e6b081671aea) (q (ReplayFast.packedGroup 6 0x3ba0a6c4190a920534403820891b30cdc835475fa1b61d7c46648d389de44ea468c5630fc9233e28086d50efe0d743bc48cb8c1210a212fc79704bd0c261a3830889731e0425c46b18cbe1ac2389c35d0e250676176819c8b571e242d548c9800e3472463c32f22a9043619a810c82eb04cc0ba41fd90ae07f22a0c7371d150a6e39a829a84a703e4129402181fe00821d4c4ff0a810e9e1d383a8918b16347fe45758a7e15d2122c31b048922fe0f88f00906f0c9c41b48bd864e418a2aec3590ab922e619b8d6e916f0b2c6e848b5868e425229ec3590a7922ce280833d06a60eda365c24b0d090ede3c286cb076d22b627f8db0912b0d4c3c58fca8c3f1e0c30f488d8e6e453a3ebc0350fae3ee2445c3290656257a443c54f006121c626e874e806f14c4295803690b31a1c38c48159e323daa3f9c2cd046e4592184c13d02720c223e4c32b017630a23dbc2cd199d1e7e1958c288ee704fc09c909a8a5b0ee4296476585fa066213fc27f05f11d0617f82fd0686329238ac35505911c0e4f089bb0c5a279a360c1b1053d175e09d813d0bad0c2630a81f480730c1c09e8139007207d214bc993133625f44ae899903222652074c96312e618b44bc40398a6a14c410680e9042a08941b8852b027604e43608359124a0a5c01c85bf0f4a1e7c0cc81291e561d3416582ff06da0c24497884f10a202c478787f1128e1b1c4ad89791ed6258a363c32b09ba042214bc139133626344be89a109ee37e448087c306d63de41b68327133e0b2c4c7874d206500e61b88225042a03a429a8531041a10dc360852b0276007401286c70072170438b83b9052d1b1e1b883070a6a14ac09d8015004a04e40cc82ed053e04b406587028d8314d429583610ee610e41ff86170efe14c429585bf027604e417e8b668323110c19040e98bb2085411285350a6208341b8830706ae0d7c283811f024a10e481487a307fe1d340c88963137603a44df4191827606444c989e1138e279c4ef89db088605c43168eb083231b044b9897912d225c422181908d832504074c32b185202c418482f701d1064631685c70cb213bc465897103222162339c12f0f4516963638f688433086440a833b1349148e349868b0a4512a64838951123e44f449a412f920e12a44a8867312a204bc3608906825f0a7c25487b7067e04bc483895109be245427c8097125e21c438a44a9825e241c2d2895105960cac3f9868709511696165895112962fd449a44a9853e16943ce84df059613e41958015004a12a4063830902da1fcc22f89ef012e26a22d2c2cb09be1f244434219867e2052097c9510432241c0928025003a03ac195812f1296240c49d890b09ea1d943a0836917ea1bec128884f10a2035406b8f130fe216923b2c94b05960b543b289208e83137c195885911e61d043a34859865621623e4c33f0e291c36630888e8d831f243988d4a861304fc09c90a88433254436084fd120e14c400a8025027e04e414f87891de208643868779111a0c24063888b05152236483895104320a7c3db888b867e137c38ac915119a251a386c307053e1edc165832b002a009409f8139018e42d414542198d821e2410c8789053e0054012813f02721edc063828b0e2a27b2376c2eb0e191b064a886c1053e1bb416589070ce704e426f8c0b1ef21a1c42886730511205609f8139050a016602c82828ddb1b0414f8531027600740128537027e1bb437b82ed0f6e0c1c15f812501d51bb6360829f0dda241c195893b12ae0da44278f0f1029221e195813f0272137c3f98cab02d91bb609d82ed11151b064838887129614dc29886ed02761b04165888b8b420b12360c95711161b04502488b92ae14dc29886ed065604ec09f813909be1b043f9816d0d0e1a3c05889c305160c1c0929170910f241c4438a0913b2283c1e9884f1e2632840928988910f0cac09f81391116237c42788511e1e1fc44748887109a281401687f320fe11c479885d90d0e02c44e1828b18120cfc4f980811359222e4a582d513ae272c35e8b44910f280c24c89d490c713f4431487386c63e2a438c79d0951219e268821090c71e34254485d929625042498934902703f4409485b8fde317241ec593109d1e662728798907313bc3b6482d802a0074012802312e2333c4fb481f8e6a071c316829a902b126449048138e720d7c79b47318e6224d20dcc4e903711a6e34d88de8e0f277c4f089830e0e276a407c4f1066e1452406c9a512fe26dc4d889b5134e0cb4383406d866e17a4222806c8fab1f544db89b50bce269a404c76d0ca214323eac7d5141a17ac4fd47d58bde17a44fc47c98f92270434689c48f931a3c34a8a008e63247c05d89068b4304ec00e8025027e03ac86980ee888f26d444989f8861f13ec187436f859a0db2074c0e912410d46428834f91d21682187c79d0a210a7e0948935052a247c4a8913d120d0a563c9826189c6429212fc4e3095218246eb40e98f6e247c12f80e9124a241c198836910a21fc4887893484bf241c0748025002a1edc062813b04be0d3c48d89350176391c0b8822d1221097e01280150f6e031414f852b0a6e3cdc187826081d3009400a87b7018a0a7c00e813906de03a439883511e6e1f5448f825f04c21f2414a84470e2234723eac025002a031448f813b19920a5466f82610e22) (ReplayFast.packedGroup 6 0x3a64d281651375031e00a802505d6031c3b940c58a6a14c40e2864b0046033439b81011e6e0d0c10c85350a6207143258015004614ac09d8025027203141d7873104ee03a47248e3b1c9a053470340e98a6a14c4325813900a603a46df8e551c12395c0158e4281d31c0c0cc80e884ef04e47018e2303be245210cc5350a6207143258023014204ec00a8025043203143988e251cb215dc72542198a6a14c4325813b1c22387438180e91c0a06660fd866c820313ec45d40cd814204f409c834703e9028629a852b027a04fc30b861b0e6e08a401c8215044a22344d4898d1336264c4ae80fd06560a5c4be878306d626844278f0f1ed5015e29a8531086e1acc10684bb0a0a13ec13b8f36806f264c0978296804707140508193006e008c1bc82cb0a6a14c42958101023e04a43d187a50f56086401c820d019a201c2eb861b1f560f841b6884f1e263c3c49d8057130e32844e840579306255a011c1930a6214ac09d8015003a009409c8023033216fc38e8057053e0df408087a3032b032c0dc41018e72232406689a9046503361b880cc806f071405081930a6a14c41be8101046600dc1ad820d06aa065210cc13b02721c7c38e8198832b04b479581950f261f5409789e312ca199c2104195832614c4295813b027216fc3b2403783260714050837d020208cc464803704321f9409287a30f4a1cdc0ca8f3705961d543a98475124a0db442887f1125e241c62e89148433064c298852b027604e40968925025e1cdc3608f370b7e0d0c17f8198820302840e2803906fa086410a81c5014200e41be80370a6a14c427d81011fd2302432581f31fe500de0c9813b02722e3c01b8804843314c4295813d0a6e04fc09680fd111a1e8c39c857d095106560c985310a5604ec09c81990b821c5c29685a08203076c0c985310a5604ec09e813f027204045c78199111a16fc097829f13c608644b24101832614d4295813b027a04fc09c8037100a223430b81f5067e0a7c17f40cd807208ca050c0cd027204ec1d98531038a064c2958c0f07fe17040508195042a08a429a80250a6e1bfc207866f071a176400f8101025a139c7b284c904ba0a3a080c5350a62141c2c3864b1fd103360e285350a56033430b8195042a08a40c981c50a6214ac09d8139020216fc050839d0e4227341b9439d873a3aa44f48e7c86e71b0429a8531002a009409680c70b0e1d0432587310ea20e3a080c13b02720eca066c195129604e409e81f5067e005401280cc814314c40c9852b027204ec1d985bf02020e7405041958326071429a85310a5604ec09c83b30b7e170437c83cb07621cfc41583ab09ca06542348e75033639f405087211d3e3a743ad86750af60dcc43282331d06383c71481f704ba01c48488e8688d306541d88531038a064c295813902760ecc2df853510560eac272838f0e7e1be42e0819703423aa405087211d7e3af433a88651d561bfc12e85f508d23ab20cac3b10a6207140c9852b027204ec1d985bf0a6a20ac1d584e5071e17046ee8dd3032a02847008f650dfe09742fa84691be120ae1d8852b038a064c298813902760ecc2df8015004a406c28e80cd819a1cc43a0c13b0272370472781971c890ec629581c5032604e409d83b30a6a18641d887d50cdf10a423a825d11c10ec609d81391d723a640cb8dfa838b07141d8466b827626c20e2c1c5136e04ec09c866b076611d43328750876307144db82210276005409c866b076619941d884368cdb268c30289bc8ccf26944b2808113b5114e4dd89a513c6276c0e383370bde404c44941c58cce1d443368231045611d40e28797025204bc4d289e312ca025c4ed43eb8a6a14c4295853713be26cc4fa860512e1071633686670ea211d43378139136e04ec0cc81c5046208ac117812d07d619b43c8882a87d72504492891512a21bbc49741c5936e08c4115822f027604e407e850708a6047c09283eb0cce19bc8658fe9116e06640e2834b11c60bda0e2c5350a6214ac29b81c513be20b44d943eb936e19ac28382210276005409c83b30cca10dc7f483b1935a410c1d8813b027238a473a898103f626f21d8c13902760ecc33289ad0cd608ac11083b107d626744c289a287d7065c1f58eb911ea3aaa229c9b70a5604ec00a80250a6e04e408f866b0e820ecc332875108a63d441a180c50d6a1cc4390839d1ca51d0639b8231045e04ec09e81390cde1e443a08198938317bc4dfc4db0d5d20ae41582fe936f08bc48849b19d723acc70981df0832269a4d6c13b02723aec74d81971bf926166dd81df1bf526060028e0f08323a62335c13b027219b433583b387663e6473a819f1d291b161ff8f2b0bae320c4c38981130a1b145e8440f8276103a464c13b027a0d74838440f881e23224d5c739135303ec1a28f36933b04ec09c8f991bba36f433281fb1bf9266619f84a8932b134466b44b5896612d479b498f909e228631188a0931318ec744418f85be063a4c1c499090e27224b4c33f0345257e06890d4929704f409c834503e9251e26886ae926b3b2c3fb83d292571e5419e8556924313943b0491f9b5616443ba491b8f3a13e627c8510920705742b648f7813a01443d447b180a201c43d848f5882642bc3288e8e91c70d5c79b403d8e5200f4397480786923c92104c5550aa6114a009c013001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127624e810f12b21274295879b124e146c4988593109e450c28f452b84c21272290c3850706147c4a484dd10de212442d89168a3f04a4484451b893a138c8528793095203e439a84f70a3623e421184d5126d146e4a6884d1279146683e9064898b0cb41b444b58bce1aba24ec953098a24dc07c84d7096a13dc27a8959127a12744a6850f914e126a262c12b124d130622f886c897b137c26d896a8977179c85d44b58e660e141c18889095512a61dc86da893b1e2436a901f095e429223bc83d1ef111be19688d488d30d6415a420583060bc41aa8205041d106e39a81c70652106a0cdcec91bee066c75a44538d720fb2223d0bf1eed109630587812035108e1c183851089104e32d88c31ed1103e16a82d11541100e55782cd15a90fc6274860903d210aa1f5c32d09a20da4382870b093a2f420eec1dd07f10ea61a9833d09ca0ea21f1c85710fe213c78784ef09a220244a343cf8f120f3a1dbc5e7137d0ec65518a2101762b721d7cf81029d0eae2ad85cf006d005600a892a875300541db438b802a22ca1c4c01511a10e0600a872286eb00542d34373802a17ea1b8c0150d910d8600a85f0861300542f942cf802a0b3a15ec0150cfd0ad600a861e853f00542904297802a15d2147c0150add09de00a856a84ab00542b24247802a150210cc01504a9077e00a8562838b00542ae41c3802a155a0ccc0150a95059e00a8546829b00542124145802a0ea209fc0150a7d04f600a83808277005429e4139802a100a097c0150569044600a8538820b005428f4101802a0af2067c0150a35033600a8518818f005428740c5802a1312050c0150981015e00a84768093005444f4039802a033a01bc0150289009e00a802680630c9c7a2402f8daa32c2015c38b0a2500964e6812c80470b64667401d8102351c62e40158a6a14ac0e28023003a00dc11682250436005401280a10c35009609d8139085200e401589f913b6269c4de832906d6213c412802f1d72009474c402f838e179432881ff005e077c6e980311d0500be7078dbb110e385a015c4290272260433580250832104c70b40259c7237ec7108ee300a600aa00ac52b002a0ebc02b80370436007401181c50a56005409c8409018a00947db847518121d44849862307e200bc6e98dbb1b7a37ec4c280710a921f5a017c139018e08b448380f7027600bc7158e29197e041471a402f827604e402480cd1c26383c7108e1b005e15242b886551f1d033602480710b521f1c3ed8f8b0125031e70c80051c663bcc038846e804b00dc112852b0a6a071430c8423043608b400e8015212603141f88024818b14d4298828f0d65009601285370dfe0e3439b83ff0a56070c0628c0f0992141428380c7060e0d843ad82eb05e21ad2063c7ab0259031629a853101fa12f407d8fe90c96043c09640578a5600541e59093006e089400e8023038a14d42958057085202861c48f6480af14d429581390c3600e402b8ee31c5e3a0c70b854903be106403887d680af04e41f18dd31b76261420a89a6807338640028e331dba3bcc038854f03be059c3eb40378046244200ec37d006e00e427283ff0046071423a80a11326086c06280a10046264c01c803709ca11d47b281c50a6214d4106831504360ffc00e8056814300dc01c84e51eca11d41ff81c50a6a14c400e80a10436031c18a820d00af10e402b8f2b048e141428383f10f4a0d8417881c2818f028410d8039006e139423a83ff038a031639b87531e6e12f407e87ab0a6a14c421c864b0f0604b2050c039006e139423a875306121cdc01181c50a6214ac09d813d0a6e04fc119898b11920ca44d0836b109e0284088912d01fa25f2050c0231192268401b80390612262c194836b109e3c3c29a8531041a0d6c1aa86c51f5626448138996807300dc01181c50142031401c8225019a176408089ab018d04064cf899312ba03a626f86ae819b04f409c8fb7133207d2062c0a1006e008c0e285350a5618647db80c5043623243398992818b02840e28233014200dc2958535038a18642958015181211d421487a709ce424c25485bb05ea070a050c037038a14d4295822906ea0dc430c84b508e900de1be81c5014200dc0638739018a00e44d440c5838a028401b811f018a278c4d2833702521c1a063c1290f4503160508c59038a00dc08f8129101a0dac428885711d221fc48580c5018e27ec50584f111c9031e4ca88cc818b111c50640378142008c0e28139006e0314066812f166e241c3d187a71192204c119834b018e0fac17a8289016230a2062c023044a244201bc0a1004607140628225006d03160508023018a033409783ea819b264c333821b08a5031605081c50a162d4c3d1880d119203144fc89db119a27ea062c4cf018a222c0668443036625fc302895a819b25cc30289b4818b27840748964814302843bf878310b902860e28023014203144038911018e04a43d240c7827604e438f9016818b071401180cd018a031c09283eb020205344f089651376276c0b289a4829b222c1b54101909e3c3c0a6810113f227f41e689bc829b26d44dc83cd1345040642887f1109e3c3c62e897312c625e41e6812512e1031e01180c6818b071401180cd018a031e10d8b2c818b071401180a1019a04b427180c5060e1d841b08793046614ac29b80c70d69) (ReplayFast.packedGroup 6 0xaea10ec77f0575039e1dc8c2b0db611ba02ec21709fe08742638223095e1a8414b813f0db216b41e18595090a017411380e703110fce27f83b90b6e0fcc2a747539e1e1d067828f6888a303fc2284563868e1a9c2b1471189a6417a372d0671b8e07d233ac3271f4910be280842e86c313a41a281670c8a201c31383610ad5011e2808047087a1b7c37284050c4e0a3a201c67508062b0c16d8a9e8ceb100c55a430989d21b6433a83088a370bb428d440f895e3fd2201c40f080509ce18c82728d9f184c3008036834f069c0cd43e58d521f3a1d3c42707ca10aa072c34510220e9a067c0e5019e127c03a45b38b5e16cc01b46758d9e1c442b3c627100d15160e981f4898b113c342419580220652237cb1f09262c0a005c46f0015044683a81110db218e41fa411182220a5c2d8856680173c3c60b8f131e12309c8ad84c50cea15143f3800a8c7b0cb47a2417f8d2a05fa1e0c63d07811a3e347869515fd1cc609c830c8037006c00780ca8e2b061c38a46cd8bfa041233dc16514f505361ff867b029912e631d8d6713da10b425c83070d9a04bc063916c8e4f131c09743f986560fe2391c821064e071c89191588293051c0a4869e8e430d7c28485f0851b0374006c28d00191c7e274871d8efe16fa056c0ad21a1189e30885ff006d178e27780ee8b3316642f1865c8bbb189c2ee86588a5314a4686406f8e5200f4037872e8e2f20f41b5471385961cba385d01111511c1e3c788328d3f19cc34f46c589a214347a58892834f069c87d41ef83d607bc19145238d8a148a382c5b90e4d1c0e39d8f7c86ff0dfc47b46fd86fe1ec2291c37f0a4502fe1bf80be8d930dfc6ea46c586fe1eb20bac37f02e900361bf800c8d830dfc3dc46b986fe1ea2005c37f00151ad61bf88748d3f0dfc43b469786fe42aa33fc37f114919ce1bf87b48ce30dfc3d7466f86fe4072336c73b033119ae19b8cac8ccf0d643c68d66894b23a4399915b094a3f0230fc32d06ca214439988cd0bd2071c4ff84a5894a231a2c1ccd90b05185e19985148bf7134c5ac45a98f0e16a22fac2430fc117ce2ec801c8a6b1a1c29a826a827b141409e45f18efe131c09e45e589ca1a5a09ec7790d9a04f22ebc85107a503be7868df8815702ac02e80ee8b9744fc44d45c986723d122e0c2d506d916fe21683088b5327b431d86cd085a044414b85b10ce1169e028808d0a731fc447485388a93213c47383690e16309a29cc37f0672137c83f810b19360274019900c853b1cd407c8f131e1e0a743f54483893e396a23dc32d09061fdc04143e386fe0cc41b588510fe2137c60586af08e241fc2e580710f5a148a1c6c3e31ef10b8617088e4870b137443891011ce50ba63fe88f9182e43fc35d80d105d10e0e19688c086ff14e42a483830b4e0dfc1c282bb0efe0e347bc85a8871b0e3423d914313c916ee3f7889911ce11c47e4850c8b5311ec49345a7926e0e341bf838505761dfc4a988510b4723a443687f108be41fa2d0c3590dd214f21c1c38312b1151e1ac8f9a86ff0e34081837f025a11ee1c185390a8e15221c2c47b0a710e0e1c283830a720e3482a88f909de24dc23d8491084624a22bdc2bd0f9a0dca25bc6d71de212dc12580f1203218dc31980c71f2200da125c24b214d15de39b90b10a3a0d0c35484af095a180c2fb852f025e0c4434287750c6e031a2bad0dd1bf115c63c0916b1acd15be1ac86e10ef915ae2278cfc85a308dc168869e82bf0d1c3728371018a18440af8cd08acb18cc25c45638c221d822aec6e90e25155e37e87468a9f0ee41ff90588a7b141429e454b9e1e108a15cc77f0571147e1a281128a33140c067811c871b0dfc4a1838d121107a60f48c8288470ee43b6876b0c461aec28c438d871a047c2778735126e24342668491090e03e4494893d084623e41d5cbd10d7614b21c6c9590a3e0e344a941c386921dfc24481c3019a1734167438d815215221b0c76f06c102a628284e90e6e03ec3bf89cd203610b435086a707560af4264838d015206e22a4c937092625322a3c959126e2254243893c8a8317a446c451f8a3e13443998385070603e42788849109e3de4093892688f724f4243893687e711ec1f9839f027d10be374842f1eb914fe31b871a885f10bc242453d8ef21df431d87a68a730dfc4a145379f6e17644a34535816206e2298c6370911148619680828a3f047c48643a98a0a0ea222ac7831eb50dfe09589270a621154498837f181e147c4a4878d0f2e25644a9849d8b26168a1bfc37f0a3d125641e90da86ff040c1bf849d06560dac4278593092a256224ec32b093a0d3c6d744d588da305a24ec93108ab11544a4849d0f1a13f431d85c8893b04944ac8937121a13dc28f832b01ee135439a8455070a0e0c42487ef11ce1b1c22f85210e8e254a22ac1290a6210241bfc45512620dfc4a984f7021e25621bfc37f092b043c4a9437f86fe28444bb87350a690dfe07c849d06fe0e141c184e30a6e259c4b6897b0882135439a884910f6107c2ec85eb12c212541a38fb312e914de29a873512b114d626e832b01f20e141c1884710ae0daa25ec35d0569115625e832d093a0dfc1c1853512ce25ac64d85e70882115229ac6af0bce0cb47bc8c0b10a21fc4084845f13e1127624e8531824a2432295cf3105b6318228dc2431fa5)) (q (ReplayFast.packedGroup 6 0x1e9c41f83611ef22b121b0cf7906da0b5458e4047808e0aec27880c306c21c4457590e1099a19d45524361808e09de2ca8af2848f436c53b423f813a1bf2023c1610a16091c06182bb09e2133c28688a30f86436c023877f04ee08fc2168641059e0c8450b404789e2133c28688a30f86436c44c8f13022e03440238a81228a0db453782cb05aa151c5384047899e13c428688991e26045c06888a30f861404023883f1eba1ba43228641085e11fc207844f0c4e0a3c6128ae51e460db2023c50d11461f0c406804708060db2023c361008d0aee0b08a410186058415d83c51f6a292c526850b0b4228ec16a8bf514850f165268a490763179c4a342bb8186058415d83b10a16091e31d85650f021404327824722e50ec651a8a4921b621543df86590c4609dc61542bb82c208fc61540c381862fdc15d84f10a1a2264789811715960f1411583b0878b13c417c43b197ee0344278850d113623a456b8ad30bce1d0c566868d15aa1b542408b2e8577058451e40c38a02058428580c30c761e042b28d6713da091e38d8307048e04b2061c161018628f456984f1159629cc47285eb113a1efc32c865d0c4639c4564859b15aa09de3bf8488818708fc5a74047837213a402380c301820f142418276847f1dfc2bd4209884a04b20b0c161041208fc15d8a9b0c7a2a7215dc11f0762047c54d819f0cd228645478a89152e179c01682d3044a294a11fc46f047e05841048bb305760cb47a2811f101111be11f81610412047c0cf8b5308de144c46689470bce29da289caf114fe129e3028a2a88df2a0c57a8605145d08fe11f820910b6058415d846f045618f458d446f836e251c2f38af685772c847a2832b023e28ba11fc11f0412216c0b0823f0576288c605879f083f117c57542bb82c208fc104841f05763ed401786230706142c0d08b48883f142c0cf87a7102e188c1c182a7962e124c57e423f86be033c014811f02c208242858a2f15ea0cac11f82bb1f6a00bc58c862306d621543df865b03422b9c2cf82a5844a29a211fc669158a047c517829101a20d7c29e8b1d0d760f4c16a819f109e21544388b19106a1efc03c82a7054a16642ee823f047a05d217ccacb15ae1b14539416182c208245fb8ad915ae13bc63f811f0a1a188c50f889b06721fc44748c8302121d1c1fd8acd08b241520b0c16104123ed40178623023e2b2c56b8a1f15a60ce4460416184122fdc33481610fae2b620b0c669041222ac285819f02c22b2a0cfc5130c76198c3e2416195ae047c50f809714e60d7c06786690f4e1b7c0b0819e8413107c10482f9023e2a744358a1888bb28c457b8ccf1509107e10482f908de047c20f8a31144613bc267850d036e228c51587c300ba436c50b441f823e134c195841f1e8a202220fc32b09a6047c02e8f450656134c57b8811094e1e7c1b588510fe221f4581910f15661174248841f15d217640d0851c88df19a408f82f9041211bc404886b145a285c3f08a1c90d7134c432c32b1e8920264158af688df19a408f820905f211bc5188a2d1446287435f84cf0b8511be11584d30dd611bc56384ef101111be1e9884f1e1e3b2c23743b194da28643028a8e84130be41d8811f1fca08744328c250dc60ee4202852d034216141b8820907ed1b8e53a860515b50ec61af811f1fca0874432879f0162057c1128c250dc60ec2432ca2d0926289217cca8b10ca0be45658ad914e6133c277850d11361fc462e885c90cb0be4432405d8f220172432cacb15b2133c0db822b15a50be617c8a8a82bf0d7c067815d0cd2087411282fd0b0a322c144815f0e9a161a17ccfe515962b4c17c8a7302ca217608f8a1e85f30d7c10e8503052219a465d8ab510ba100c17c822518a2296242ec35f019e19a410e815d033f089452c82fd033d216e08f8b52907b12ec54b48339eda29b2416ca6d18ba2862415ca85102718145184811a0be28c2388c7111445203640485c120be28b2404d05f14391fde1a186ad0eb119662f586588fdb17ac2e347e185aa3b2c3fb888283430ee40d046638772198c1fb47d78b861f5655a86bf15a91f365408ecb14e11ee67aa8a6e8c7b134431e47b5a0ea1aac01b47b184aa06e21bad00706e91ebe267878e8ba70ee47c283b909fe39c42028dcf0ba516062e685810cbe192a03ac075120607d23d6caad14562b041688afc80c31ce403046eb963e2a640db8b1681c32ef453340cf9efe038428c8407019d1b2e2808f5c885f0ee47c2842f0d951b8e1dc84ff07ee3a34836886a886b299452983cd14d5069e22781a6885f13fc2028437086a373c242842f0dd6174a365c4ff086e373c82b8484880b0ee447041a189fe10dc21a907d080a06820d3c6e30d9506862c48fec833f00140cf8de1032e3a920cfc1a11695066e0cd81a71bce067c754459195fa2c64556913d1455029605287fc83131fb46d581890b223eea3d5ca9109222a323d4c4e71f6e371c7b245d38ba6192a3cdc4ef149d1c6626884cf17dd16fe5638b030e3228c22bdcfcb0622122436a84c70af616fa36fc8170b0e1b7c1b9475586721d523c7c443036d1d5605288f8835f1aa43aa81ae8eeb14044194773867e3cb23aad1031f5d1b6e6b583728b2b124c575455d89ca0a3a2a7c68d1815150e277854322890e66280855c852f1e441cc42278f0e) (ReplayFast.packedGroup 6 0x27347408055030a026c7fd81be8a8f0bb47fd45318c9239c2297c5eb1095101631f8e7087570ce426785ba81cf1404383405d98ba0204303402580ba2a3c073802500ba2bdc44a827681cf039c266805d15d5039e012812300ba2904202805d15e20f340db88ff07922004278854680bb0eac221843f004a1014297889500ba10d461d405d880a0eac221805d004a2c6409184ef088610fc2988b6f084623e403280e68a63110c1908065175d14be20283ab08860a9a1d5c025024e00942bb88950ace1014298805d0246133c1d5879b0a190eae44c889b1e1e23a41d5852e8aef00942b381231855159e29884cf09e2143444c8f130a8f045c2a1c0d121e514c601285310a86009402e853104622a6c09384cf09e2143444d88e9107a28622a1c123146d14c601280c3112a08c4267842f036e11ea24bca4b092e28fa289c3390a2514be5948b7f09762df2296c58d1a65144e1998b22897f29fc4498b1886ef0ddc1ce42478d4200da02ec0250462091c02e84cf08f610bc3c787aa88f7142c5a44247848e10161188024854b3c3c78984ff206243fc60b84bf12bd091e02e843481cf049c593405d804a225402e80c3984a0a9202ec025080a0e2a023ca9109262a62018ca2d162e05945404025804a01740188cd515b5009602e80c3004a0ee40188ed1008d0096061802501cd067e194832d17b1030e018805d04ee3ed418483c8804b047c012805d01862bd4123819e857b0b4c1178a5c848f288c57581570456091a0cfc0250062030c02e8af515e20f241c68af7061209da012c025033e017415e847a827f1e4409f405d881201721bacf1d06e912e63bf872684e70cfc13944b78a0a17c2258c79d2179114e1b18452890b1e0425c44838efe15da240c7870a61092e368824a88ff1e0425b447d86aa1bb214fc355053d0b3e3bf852e83fb0ca40fe41578672055a066c0cd059d11ee56d849115d5009602e8031004a011e21a83c8804b067c285877f008e0874012446f892e2b6a1e4cadb088a2bc20cfc27700bb00c4061819f08de01741e4847b1f6a10fc61e84cf147e2b9c57480f909e20c844538f5f22b6102c422845715b90f2602e819f006211bc23d843f0f2204fc7da8a3f15d22b7455183210fe2443c51080cd0c721b641e183c880bb11bc0cf8031018611f402e843f15ce1bbc1158a7480bb10fc02e86e3023e288223ec46f006211ee221843f15c511be0cf82bd061210d673885d30b1214b20cfc031087e067c152cae509262b720cfc0310886067c15382a501cd0d865fa8afc833f00c421f80c306c210d40cf846f09de11f43348ae515ce11ec55b447d877239c433283f688df2c8458f811f0cd228c456380650bad10d61b08031087e030c7f2843515ca2ba408f8669144224d455b443586c2030c21a84ef0cd2101473886230c6a18e4331876d01ca24042018884886b3f9408f8669080a39c440486350c720d1c305828f0ec22acc34385be86c300c422180c30cd22b0421a8b1906c2047c4288065145510d63348ac1162e030c08f8513145617043cf884f01623c3c7658b1b02be1eb21fac7810aca0d0c07280c5095e1d6430180c706e233f2190c8f90ffa0c5e60b8f6921fe1aec31181e981a207a2061cacb0062030c21f8ac8818700c45a783b91da2030a184c6d50a590af61dc8ed0854b18ec738413fa0ea14741c78603018e12c409f8e7a82c30ee427f8f131e1e045c0688e711b9e188c80a848481cb0d0c062875a81872b2c2218ad2808f1a9c15e403182c2118c02380e5018600c438c82a48577179c8ad42a595362a7451b84ef18fe170c18f850d1132226c4518f1311d21f0c08b8051001500c606180e5008e0aec184831709e22a3c54e84cf0a1a31fc2e188991146188c35d8f130f86045c06882a500622a1a152c4e920ea1ecc86d82a514d90c5e18b830901860aec27880e5008e142c5478a99099e150c2868c7f0b862a1c44c88a30c461aec78987c3022e0344190822b10650c863d290db139a406c53686a505490c5e072804715390c260b08f70857703940b08a36854b0fd431341119d6608bc81540e5808e058406182bb1e7e0a9427883170a1a22644518f130f86045c86d80d106122c845418c7f036e188c58c8031064239c45588a2f01ca0442184c2a509e2143445187c321b6142c1848435150a00c43dc812c886b142c1e2c27902590c26278850d11323c4c08b80d111461f0c86d83c5061213c428688991e26045c06881b708fa00c419083c3155a28ac83a86a90acd0c2628688a30f86436c1e2881106121204217cb0309222ba2152c2a5149d0aee79f82ba881f08ac58c42bb808e030c0b082bb081e13c428688991e26045c06888a30f86436c1158a8518fe170c31186bb03d1103e02380c302c20aec278850d11323c3c45187c30dd60f7421a84f10a1a228c3e190db044a0f1653f81b715090aee5208a4f099e0a9627781b70a1a292445187c321b608ac51a40c3808e05845b68acb15b228f427f84cf18fe14343118899013225ba023c0470576030c152831715e90a9602380c30576133c1e284f1099e143444c8f13022e03441528317158a067433a8ab0854b13c4267850d11461f0c18b90db1506187415243c581860aec278850d11461f0c02383c521b608ac7bc8a82878b143445187c30a16))) (q (q (ReplayFast.packedGroup 6 0x1dea237ca7f012e10460948a2a881b049451b43cf8f121b5435b436185aa0d821dcc7891fbd0b5e0348ad115a604a450f85311596136c25d88ef0f7e239c2f38421012e29cc07b873305ae16ac56a83b9081a1044789859d0cae188c3658acf09ea045c2338848877316ac2378ad485af2b2c2f384bb11ce025c53988ed11de1efc10a811510323c4c2108ab519422b3c1e78ad50aae110456483b9044a2b5455a8a8b14b2062417e82d702e2167475181ab18d6195a2abc4bb11de1efc2f3809714e611be4258411844a29621e7cacb0f121b541848fcb0d6e2b241838313159a40941c8c4410dca0e4215dc6d5079d01a603482bb02522c4a15dc069057604a456842bb857601a41db812915dd0aee0348129161d01a60348ad915ee28c458d82bb164101a6034841115ea2b5c5178b1306561814541846f0a930494526446f89ee03bc10a8a9a882310445688acb143e12ec04b88e714e611bc298c125147911be78782151ed62a2a208c3b715de288c26f88cd14ee1044212c1251481104619684f7084908fe51b891903bb43fc11f90c480d301a40ee8af0870b049452441dd963228ac04b8a7f15a6164445381dd162e126c57e41dd867e0cb40ce8dae80d301a40ee812515dd077603481dd024a2c4a0eec1dd00d20e140928a28870b0aec0928ad083bb01a40928b0e80d307740348a49147a284c15d8a4c80d301a45608a1d156a2b1415dc5e709ba1aba034c06916322c8456b8a2f09ee0cac1c280ef01022a6c10a8a8280d3136c0348ad9096a2c6a034c4f700d2179c15d8923143e12ec19c842111ce457c03e8f1321fe431406986fc80d313dc26d873301f22b4c515832d012e0e146bc874714fe1634208822517be237c0b6884f00d22bf215dc4db065a35e415d41dd95e22bd45658af714462ae452084df03ba0ce427b8a77084b03bc10a8a8e832b406c301842509d215941a480fb0e720d641c0846f032914be2d88036861b161c18686f28a4313448ad43818f02159407285250701031e3708139018e1fda1c0c637070100963c3802482bb0bb412180fd02ba25a40e98d870d460712202c4ef0fde1fc43fc8f0f113623cc7b491110a19067617685f482a340640a8852d03390c3640b86331b46161c1af80fd0e7219e43408223064610140ec411384aa044a0cac3810c6e00840638703032a0762012c24306b21b5c176830d004912fe1a186a90a3a0bb412186030bee433c082870489530ca424bc443036511e61a484e90f0218ec2b88f5113da19e4063858f086d11be2b287810e62180c7a8443f88863e920aec0fd12d20bb40ae8d1088470cfc652440580320a42008c011001e1ec20f5c1eb07dd0fae1b98436859f0cfc39c877f0d52147426385ff059d057639c833f194a07440ae81df05210f06121835701fa22340e8833f1b260f02133c327028644241818266876b0ed435490ce879319c43ee43c185da1aa46c39103020a077c82840258e5a0b0c16085b90b5a34ca005c3c1001600941e488cf15e61924738846e879315dc1e0857b004a142c37a43c180162bdc2bb8f2f004a002c2bd8acb09de085453b90db109e3db47878423079107768b0832d1af20a740ee90ba87330cb41f5854910a23c3c474855717a10d7626888cc85f30ca41958b3084fb1e541c74205a21e2baa073c4790e49002e0058025023e039c21f8443042a15dc1028ae30b322c6c73887ef09de2282073c00b004a047c0918577042a039c32490e481cf133c073827d05f21434277881285f3226c45187f10f8616fa13eca1710ca2a12073cad9143e29cc56984ef05c1002e073802510d2039c00584970049039e00580250af608845248443147a293c27784cf0a1a228c3e190db042a28d2005c00b01ce15ec10284f1099e0094286889d11461efc3e1859504fa233c10d82f921b62a041ee8a5085f32b545698a730a5e2962171c5bb142d09f626784f10a1a228c3e1889b11d20be425f90db05762a0a10bca1714e229bc1688a78840b009421f84430a622b8a073c00b004a1dd43c083c10732039c1ae84f1040a085c21f8567080a17bc13e8c7505c6100a13ec0250782039c5a74217899e143417c88a30f86085c3628329163a020c562421795062a042908a70840b085c012409b95023174516400b8af615dc278802500162b6458d88e511461f0c86d82151509002e2bb84a911323c3c7b48623001610fc2218e7115c5002e2bb84a911323c3c60b86bb1ed2188c78990ff01a2228c3e1889d0f7e15ec01285950016026c102827d21b639c4597427d94e629c43f3836c840b08142a385c10bd6436c52c8e7104fa2b222e0ca7314a20f5453745bf98ba16ee86d8a1e8137228c3e18a7f21b62b4a005c5950aee12a444c8f0f182e228c3e1857b004a142c0058f7101361f3486d87d48b3329fc62e8a2a801712a445187c309e2133c17c90db0015165610a80248b1b2c648ad8ad28af7087c01244a989e2133c28688e5087e12a45714405880a29d22bbc2210049002e278802508c6143463f85c3063e226444d88a31e2623a43e190ff00a2085417c800b1505159e2028ae683d33c3c60b86bb1ed2188c78981e921fd125e298849688fb11f488241bf8bd606160f2807f0df9026e7878f1306921cdc07d8763042a43fc7b48c170f4a034431186bb2036) (ReplayFast.packedGroup 6 0x29f40d08185148e04b480d8055019a1734274838f155617ac0548b1504a6436c42788551e263c3c3df81ab21fe305c5708e7108da2c120c2c3290bd624fc3bf8605162a28a408f836b148e213c428885509ee3c4c78788210f7e03bc3b5876d0232045c54a86bb0c4603440d58ae11ce22c1468980d50a8e086c555818514c506860338ad1161e29f457785eb00b22c443028a29023e291c86d884f10aa3c4c78787bf0e962b840d0901b139a156c30d85cd0b9e4194582884d19422c5409d8abe8343019c5878aef15a21e9411f8067161e2bbc53e85eb1622436c42a87bf0e962b8457d848b03422c1211fcb1114fa17ac56890db10aa1efc3a58ae116221924102ce7103bb2c140e1c48b15f506ae54a85eb088219742cf81218436298a033c12b00cd03ce0b28a8480cf016403380f282170b6410d8a6481e703cc5698a7f15e204a425340f3821603cc5398acb151605940948a1e81e7042c0798a77151e06ac0d88aa503ba2bdc2d58ab9059a220c42788511e261fc40908205144504862d58ab90f26048480d8a4100aa070c6508aec83bb071c19480ef0c5a436c27b84f3109e2904576829b0cd22ae20d5c10b01e62a3c53b8af30652436c42781ab021e2bda0d5cf0f038e18b414d884d1ed62ae45768669148103ce08580f314da04a40878a1706560dac4278f0f150a3dac0d54063877a018a079c10b09c604a407983290c0a20ac50c80ef09ee06ae09280a08217138c08587932149042e0858125147a2b2c0948455143e29cc2f58c5d0fea1efc3f78f0f15aa2b6427b876d109a1d2c3118acf1ce22b22085c295025211540858af715e60be41b5884f1e1e21345768f13024a0c5c520410b824a028441581ab109e214442a8f131e1e1fc43df809b109a0774195810a83bb13dc50b8a270bd605843a58a208217137462e86c7021600cc0ee41aba2860b8a050ca130c0a28d2033c059042a08940338ad314ca02840d88aad15fa0b64193836510a21fc4887841081432bc405087831636104454b8b1715a629941ee884f1e1e213442887f11e260b7c4a288710d8e01f403c8385032f43fc8628c17013a023c35f828c81432bc409484e314ca2b4c58b82df14560cac1b288510fe21b1c05880a116360bec27c8b0681432c5c1a384e31ea2028415a82fd062207c414187ac80cf04a4112821500b2019c5658a1f06c209840cb80f709ba14c452c879315aa16745458ad90c5a1cd47b584f71c6e104c47c88fd0f7e195c0d0840b159e119c422406780b2019c3c9826080cf089410a805904c21e0c0338a5d15e62a3c57b82df102a1092033c783032e019c0d5823f024a292a11fc23f12021f0c1b583dd0656285211fc84d0342049452241ab824a293a033c23f00ce205427b80ef065628b416f8a1480cf08fc1e5895514622c7c53583cf083a0f742ce807d00f2213c42888551e261fc440d87bf0d8e068458684f50232045c047837f0f8e019c0d581fb0cae1064799423f953a0edc2068115102a286426e816d11be21c4427807d1e2608fa0cbc2150f2611bc2208225024a171420a8e3107ce37cc3ef83db000a3b9c8158eaf032e294c5198a6b03f6104a237c12508dd10562cf841487cf3b6c1f38df288df2b245108ae9147e2a34195841f89ee03ba20ecad910e228c220ac59b14cd0f4e50f8acd01762a82130c26100b10f3e58f82df14d50ede5458a9905be294a16ec2dd15a90e467618e15082a3b1a1b0c05902520d1c27187831ea207c415a8311116a12f405084fd044a247c38e82fd06c20edc141840305fa0e741c88e2d1d52379c7638a151466243c52a80b70166014c04684410d910ede058839185fa0e7452c8a1514ce295c1e9881d0d8d0d861ce8a5280b30d845778b1300b20e4453e8097024e28a21c8c22900b10d86095805883bb244c0fb812503ba28d2034ca85012e28c2032ca7102e2294202cc06900b22b5c589806515ea0c240948a2f06562bd426e85ab163a0d6427e8b1906d6214442a88530fe21efc3de810b02120e4420c822514d2167416f83610cad0e4657a8129145e13741958b190b562c741b588510fe2042442987bd10aa1efc1ac84fd044a29a42ce82df1e660d86311877d0d761c3c22f8b0080cb152456b8af500ca0c2654182d78c0a06260948a2e80cb045458c8ad7158a2bd40948a2f065608541b5884f1e26328458580650f120f3c1848fcb204a2b9c183831307222c02032caf5025228bc26e8ad706560dac42887f1021202c40328ab1221e2c02032cad7158a2c7416a8b1915362bd41128a6903120bf403281710b3a11047538ae721ea3d64738406595ae2b1458e82d5153629a40c482fd18a1016616b8059161e0edc577405985ae0164032415395e604a451184df0a9e2baa05fc09d017d019619681291446137c4538f5f1ef221443f8841f0211016603482d700ca136c02c83b70dba29fa02cc5ab09b60cb409483b7162e28ac1088aad0486016442888e90a662bf202cc33f065a0da41ee82cb14ca20ec0a9805880cb01a416b83b7070a11bc560806506c22c5a032c1291456136c196806511ce23c44798f130f821f0c650810906d20dbc58380b105962ab415d90750db501960948a2b09b616347af86871ef21e2426d832d109e214478987f100ca32840858b07083a1b5476e87250612)) (q (ReplayFast.packedGroup 6 0x4400680390e661cfc00e803b159629dc5478af7033e071c7bc884f10a21fc4474812915d6288c26b913d01ee11c483f90bb10da1fac03b80b508b2177c344842509ee0a744248843048100ee006801100720494033801d0076136c03f8a73150a28d44538f5f0d0e13ec0948a79142e00f453d891b095e25bc3f7845f0d8d00f653c913d14de1e748138a7105da12c401e8a7480ff0cdc2f781c7138204a402e8a1e807700ec033ca6d012e04a450c403b807629cc54088a7093629e201dc733066e17bc0e389c1124628f456a8ad901f2224c47388ef1e263c3c14e87eb104643fc862884d03ce028c047808d00fe0a3200ec125003a2b2c53b8a4102a616ac55c803b19423ed4576403b8b562ae4789884f057a220a00ec1290f1a00ec2d5801d14da20b451b8a19151217bc3f780811e2617e4650868715260aec7e586d5090218cc1888725098a14ba00ec129019a16ac094801d146a29c40338fb514f5019e1968ca11e26213c1b282d3045e294200ec5ef003a24145098a1d00ce32847da8a2680cf1ccc07c80670bde071c19687fd1e26200441088e90f76213c0fe91072212225c11e8883011e023403f854d0ce60b4c405814e807700ec5368097143100ee01d80cd94e6287c19a81c70bde017201dc4db13822a042a78a78807300440928011001a00e401d8ad715060b5c57a40a1a21e0b6484e4023845e008c529403b89c60c3a01cc011001a193401d8af5159629dc5478af314821e5c19481c701f200e457b873509ee436c4278f131e1e0a743f590ff218a21343b680a3011e188c0fd843701ba04443f48879089500e63cb84e315e62b2c2b2866715720b541b2884f1e263284576863b13da237438d80388077039401d80a106122b5a050c4e30f2e04a405080cd151629b43028a18819b0d0c7a885d9019a29cc50f80db866a071c02e40cd86863d443ad86a50d5a17641178661019a00741958a851502294416f82fb028a036a066ca17146228b450a832905be0bec0a28a2681432a845378605143500ee07280a115ae2a6c4a78a4d163a2c8401d81888143094409480a1021a100c117815f04a2100c0668a7302b2287a066c25108060c9c22e836509ee21443f8809b019a28741518a148143028451e410d8f2e0944117810d08a60b741f6410d821a057e5458a6d199e2862086c10d02b229cc4898a8500762a020acc331038e333c02c814314b1043612882ff01f2287c50b8a31142a106c4418143046a213c73e8431060e1132072c129021e2b5c5418b1d145e333c16a866715890336066825105a2085c6678acc81b72b3c6678a7a819b2ad46678a708023004403ec231001901660408dcb18b90046008822100190046577800d152a00445898ad113820162033c2cd046e105c441401180222b44577800d0f2201f40338abf01ca1e440868b150e6a036c0e38329059a08dc0668883145221447a988310a69043615c848314521edc555406795a208ac23f8b150e6a1e4425f8a7d1556071c03380cd89ba02040868cce80fb0034008879115a22bbc523807d157e0334072ca7d1e2209e41118aab1452216457d40cd81f21e442428b15019a036e5558f550a3a17cc51440cd859a08dc20d407d80222bbc0068ad1078a1e4425f8a7d15560ca40e3822f14c60b640a18ccf110628a44288b7310423d5a008caef001a004402c40798cd22c12008cad1019a0042033c11f14510046523801100b308ac53e403b89ba0b6c0c0914510e205b4427807d00f23c4c787819680232b4400889c1162500465688011162a0b1c6918ccf08f228a2008cb1121b6213c78781e9109a2c12006c067001a2bbc0088a29161e00ec1148a7c80ab122c582403b82ca087c54a4011824e00360338aef161e016402a80110076047c5688a29065613741b588510fe239cc363807d00f203940588ad114520cac3908b1506d621443f8884f106a20947878115127e18b47ea8b050cd22afc57d829b221e02d41818aab0d5205645318f8d02e2080c1508051001a036a01dcad1148e04b438f8b1509d200ec072c215152900ee27b8563102a3dac31680ef059623f471b8301064e20a406881ff155605bc14987b3157e17fc08282c4802301540338aef161e0164008811f15a228a41958b1102be2c54786884d160a08543349125152900460338aef0022016409684e900aa147c4e68347007618440e0818d162a17fc2ec8ad1148e2c440d08aab01ca2bec2458b0507860a9442783dd0309063609d8d2304fe0e42008c06700aa2bbc02c87a50022047c0afcad114520cac588836b10a21fc436380b1031a057c0ee418d94520cac1b588510fe24454555401180aa019c096805909d2147c07d87a5068e1cdc0d585d9100e063400880c104e61ab414086a503ea0fac189849f078e15f20c6c8070d0e0854274851f01622c445688aab064e0b6c1b5885110621fcc1358abf046a0d6457d801b206a0894245818d05fe2c1437482c08357019c3d2805500b204b458881a1155643f4274851f0a0a03ec1a3858503561dc4322828f0c4e07b466c42058b3a1c041758a62835710e421b8407077a09520d0c06700aa2b445878aef064e0dac42a87bf0e962b8410286230cae16740c2c22514c501560338ad115de29f402a80cd823e1814514405580b2019c5878aef15a2) (ReplayFast.packedGroup 6 0x486199873322ad02f68018f6481673de442788511e2604642d38116810f137c46640739556005c5898073044a0774889836c80e704c403982d902422a545878a7d1ef2454c428407380e604c408f8b0f14fa0db442888e9140e1c345aa407382620034039822504360c9c1b58851010e29f40598b0f22a62a52059ca7d0166187c54a40b3864e0dac4288be117e6071c7db85d90949021e193836b10a23adc043910d16662ce46238b5a810f021c1b6885111d2281c5ed870d0c3e2ce2043c36d10a223a48ae407380e6021c0ee821502f604c4627818316e9021e0ee8131161e291c006813100e6021c2738103064e0dac42888e9140e213c78987330812005c07c806b1f6e3d943e58529200605140e0811702322eb45ed8831104217a40ec84a4810f0c9c1b5884f1e1e3c4c42887331d6e01ac0438c5716f62d6c59e90ff182e3da4028857307c5021e0438b690e1a2c92043c32706d621444748a07010e1c345ed4087817a2cca039c1d10262003439c81c5064e0dac42888e9140e1fc4427882503b61ccc2048eb700d6313c5aa90bb10da11c483f85db0bc21a2c01980b304b61fac03980870fa61ae433f81cf02f218ac101808f16e907660e481d883bb0b6453141d984ce0794019837f010502f6193873306d6214407c806b11d2281c4188821109e3c4c2a0870d0ebe17a42508b2b094a099c0f28119039200cc1bf809d0fc602f20e2c0fb1f8e139c0e241d1826200340c58232839b139c02a41c389ce032a098caab15a2005c589822f14c6005c1158bc105b2444c1b340eb83b20d2c19140c984620322053c05f01d5024e0538fd880a7014c1e4809281e31dfc1a3873706be14242c384b903a604c200bc0170bca0032063c781018e0d0c40b80f10c6e0c3202ec1c7065e017402c90c50bda051c047808d0d3d06f66cc842900921de20d0c4ff0e81005e00b9119001906563c08194802f005c587418d89fe070a010c4e50341005e00b8123004105be1ad80fd0a0e1f941ff818d015900e601c8036802f005c53e415b85e6090c0e64017948e008410f816f002e056c010800d157e2c5454a84e5024e28a419a81bd04fa2c420dec62d038e13dc07c8eed1c6e0ab447e82990ba905be010821f02b606f488e8aaa81930df4064415b8042087c010816f037a13dc54a81c70c5a38dc3b680d111fa056c414911a839b0cf411683b4837b005c58a416f8042087c01081bd002e2c5427b834d01f228a454a83350192071c3168e370eda0ab406888fd046a20a40ff816f06f60afa0dec127004101560658cdc802f005c010800d15f61394858838b00aa2c42010c02115a1005e0e681bd002d07360de8021001a139439b8b4301f60d2466e81c58a0a0ffc223842680432c3c0108a7c83870ffc7d584c9089e06620d0c07902fb141c7f483750d65038e33485070fca0ffc21c80e30d66389c8778f6507420e2206fc50707fe068421c40998e6e139407e840104860d0c1ab8f7f0cd2037c46b8f651fb205f4119408585da071203cc3430f661d72010c085001a139439b80990042291c07e835b00f2140c86383ff031b132423986b280f3003403c835b09ca1cdc056c507015901e63348b15160a141c27990db131e3fa2010c099010a00847a68079152a2c5455f881f22c101e67a68b15031a291c2798078813300340c5809900c2003204cc00d09ca070c0428737148e14241af90db10aa1efc04c80ad81fa0ffc7bf84c9015a373a04cc50901fa0d0c272873703461004264834304d213948588b1101321614311876f0c8a059c14782052255070e0108f4d010a28a45558a4703862afc166836510a21fc488a41c3960a3e240e18b10838b1aa4121810508f9070627b8c54835713fc7d581a18d660dd423a41078fe22d0408384a30e45067e27284750f961b320cbc0370132092a0c6ca9501de2c52048c6a50ad5018628084e507fe3fa42c2842b0f960dcc1b8844f012201820c5c50521ed04e61578036810b008443940838fa60212010c4e9001a047c53e8a470652008458a84f721b603bc4278a951f6e1f2c7898f0f0bfa43fc60b8f6901a21aec3118fab01322c1468986bd1d022c440c3824b006d00861a4811f148e29f41948cdd09d208645888021157e020c09c884e8313183c2ae41399e26328458280cb87fe1bfc1d3402194fa436c42a87bf00422c4427485051f6e1f2c09d85d90bfa1d340e281390ade0814749402196222aac1a48a7d21b621444188cdd016213a439b802115f61a44136812080430d642828f651fd2010c01080ca830b071c86d90b72211060e629881517e106063c884be81e31e0429f83f4818f15943c0838101e21b9c0634175865a0b3425282aa82db13741fc40a1865602820b0c5250abe154c0c5410d8efe04320afc1d31d2105661ac914a82a70d647bd90510a5a1df209bc3390e6608dc059868b04c61a4c3dd82a1039a05d209ac7fb194104460e88e5a821b131c1a3842d096e1c74188810d1f3a091c3ac410d895e17fc313875709721a12072c135026e1faa06ec339066e285a066c3330672286a051c623073502061d6884c80ff0b7c1b3407d8c5a0e6a033c343056900f63c38ef0807744f4548400d80fa003201cc35503060bc408291468023145c566400d801a08ac00682210021007627b81608023)))) (q (q (q (ReplayFast.packedGroup 6 0x2b32008c0210022048c05680808023031c277812315aa2b5c84b86230eda23e44748010818f048c56c40ad8a160f841f98b2e8103142c1f08435165d00c62438b028043008454380ad0102008408180810df234bc0188061018d04be3c0812e8207002c2478aa881030084018810300162abc5528aa9099e13b47cb8aad0886417c040412f902e161c2c4835f0aca1e6430481bc820700c40818061043234ba081c0ad018f00840638e3d154e055c7bc40c78dfe2a9c2488aa2806300c4056c0210103047c50d403180420cac0188ab3154a13bc0778605155a00ce1158a6e806300840188aa7090e2aa2018c03109ca44640d540318a060cac0108363022a142c35986ff0cd23fa47d18623006629bc11587a302fa10a411282f714aa09740cd4021804200c403cc00b00e100c6010803100e32a44034c487152500c601086ff0f55008601880710042002c08f8080804301a40108363023e01e2040c48f144d01c604080708133317453d4081820601a4010836300f301e404084e5068614241af873901fa3fa4056816703461f3c04c408180f2018401040798df234bc010806906c6142c37c87a70b0e14241af86b31efe1bfc42040698056008637c802100a7002c697402180a60084034807180163712034c05306860532029c05300d2216c005807115ee2c841d88b1a80d3014c034811f00f228bc5188a2b065a13bc6fc89010f860d9c16f8225142901e602980690656078459085e3163101a6034811f166e07445158a2f071a28c2029c22b00a501c61cc848f1615014e0298069801601a408f8a23145e28c450b8081144d01a65d9810303ca0e640348af680a7047c59b81d106d6213c84b8f0f0c46014a018c07100f2047c063803102f604bc00581c115e62c5c5168205161104be03c85e5006301e4063811f06c6033c097803115e504be03c8363019e34bc0308078819f031c08f834306be1aa410e877f1f121d6440b82690b9a186c7bf80131f5e3a5c11940c78906031a03cc02b06c6142c03c80cf025e1e9c40b8623162e2c745798443070504be005885b023e04bc196815d1446289c1728a2a82bb002c0ae835f044a057c7bc86af0762213c42b8aed15722974412883510fe13b416981710a1a19447bf81ff01a23e520afc00b160e2bc427681e6825f002c57a8a2f1632081458540cf80f20cfc015835f0e720d8c07e850b019e1e9c40b85870b122c74097858306323dfc1e88687044a07bc82e8284825f19a4455822506c60bf45618a6705a64122067c22309a2057406783d10d5e1a1c2ec850906be1ce41ff8f7f022202b40af86b3087210a477b84af0e12389c1cf856d06e604bc34240cf86be13441e886af0d0e176477b80ce844738f41af802fa0ea00bc06783730c260e942144079805601e458e84d1162e233454041e595ea18145414079823e01e451784d1030728ac4668a1680f301e471e816d89a6302c3cf845f14f2233457e4079805e1b5483a86450c820dcc3da807905ea16d4395407986c608ca038c0710a160d8c0b681e500f2047c0c1821680f3139430a8078842f002c57b8b0d14622c6c2678205888613b482f418383ca05b408f8183145a0f940058203813e289a0c1c4ef065603bc58b84ef065603bc1f283c100162b045838183044a29920f2c22b02d9073e19490c882db05b40e781e503fa00861b1850b0041073e0e78a311eaa2c7a0e7c1cf03fb2bdc3028a84839f05e458f416d839e05b40fe811f09de2cd40778b6083fb0d0c35481fb023e07f2100c4430b8d07f62778a23142e28ac22187ec83f705f4490416d839e13bc1b1850b065603bc0108103170e05b457841cf839e07ec08f8a2c83f706040bc8f550016285c50e8a270652060c1178a14839f0d0c0e781e9029b139486680fd0a0e05320f4ca810c0a2bca0e7c7910d520e3c28e8751065613bc311865f0e2643c2038c1cf00e2079608f8a3080e3073c038832b03ca002c57b8b21161a13b428a822b1635079e19584d302da1abc20c8fa483cb073c0388b2103c3134c19f83630a16141c1ff8fe90d66162c11587a302fa037c8038f1d0c96089421484b303a609743cf8c0b194a1dcc058868721260ef40f0807505fa209a0f0cf1d086a3b7c39241cf80e2073c08f8a2f071a08ac51541cf89de01c419580ef039e08ac0058b0703b3121c57e41cf80e2073c277832b01de141c7f4862310721d541158afc839f13bc19580ef081d027e2438a2480e3047c0e78071144628bc4e08a1680e3425c50b862321b6213c7878053907228c2019c4d3038e436c3cf884f10a2209404f87f1201639cc038803300a5073e59b81cf0a0e134c07b81d9001629ec5418a77150a13b439983ab03bb3c3c41c8bd10267188c21c83fb0265076659b81d1839e425c311836b109e3c3c41c8a84839f141c26980f7022a071c30290db0f3e213c42888250fe239cc0198077013e014c31190970872002c57a8aed07f62bdc3998b4509da04ce232884880a707fc100813300a5027e07b809f0fd61cd43998b20838b13441cc41c189a6133c5a8418385a607820bdc35f059d05e63c8813189ca0e3a064cc010e55017627b8735038e0cbc62e87ef1e263c3c3f590ff046a08ec11c80d105861aec3b386310c5e0172016c4df0e66458401691330e9d01ce064807315a1) (ReplayFast.packedGroup 6 0xd6c28190c700ca217c073820f0d661ac412e842881cf0c6418581d70516010c08084288097060c12880250a1601e403782f502e204c4073819d07d20ecc46d804a833b08544e7819d055210a2073c07904a200940b8835b0a06431c07386b2809707dc1d9820b009636ec70781a51c35012e0258df71b7a37c46fa81c11bf9012e0e88eeb1c6a3be477783d9009507460d28e29000a3a1c74d81c187ae012a0cec21506b603f41378275139e058c84386190851060628386b280df0944012821b00dd01961ad806480df047c1288025042a01e40b88251004a060c3f2872f00de004c7d7818080df1bfc037418384a2009403c86ab0d46066484b41819fc20a220b8c251004a43e412880250246142c06d87a282d3004c7d78169051505be538849915090586243848d15b9056e04d8af281c7285452e8c5d14a1038619a84d3021101e60bc807881b71cdc06d4079824609440128221023e01e407180e103062b3c5848b0b07322c32080c5530c31038628587a704a200941ad8503001619a40ea851904360bf435988db018603841df83a103363d8c21440e380f20944012850b0da501e608f8251004a01e40718aed159e289c302821514f5038e39b8251004a036e27280cb81c605ba03cc73704a2009400584e5001619a40b7406583aa1462012c0250462004401780cb004a074403280db00f2049c23181011c7a0cec01882e9033a027a080ca49149a293c5098a430eaa3f5206dc0790452056a03cc487030101962b084631a2a03b43c5835305e60cec093822d04523f9c06d84eb00f2040465080d90ffa3994474817100ca29a40208a6482032b045628a1d038229c203cca33033601e41ce40db8f160d4c114822d024e33dc17981b52162147425685d90202058450a8a5101b629720dec48f1eea2394579418183ca290a064c7390a0a10ea012c0cb037a08f40e881e1004a060412384d1090e123401881e515ba229c17685b71ebe1a1c0644181804a3c440c081fe804b13b424180250f0e091c268832d090e123455d8add194203642db87fd0df623a416590d71ebd091e2318e3c848307a4516423f8a1611e4096423d8102032a111cab5204e2b620e6c34119b906f6065802f002207340de8081044622bc0ec81db090e13b42318e3d144a24cc05942238102076423184871c7a251c1d885d91f6e2baa0dec1cd019600bc008850b025a076434c81bd090e2c0c3d78aea839b032c0e68463040b3944243820196022bf41ae8a78839b073406584ed005e121c5818afd14f215d456641ff890e07920fdcab9204e2bda0f2cabb204e2c0a0f0c0cb002222ba0e8c17901950736008850b025a032c0ded0e102f3118c69740cb819608c40bc41a395da29ec04b8b0a82f3032c114802f019605e40de8b0714f605940d141bd802200bc0658179148a2bb40d181bd14f60cec44882f3160e134c58581c1866a071c07c8733111e239c47788f10fd6208c3e08235117240dc08441bd805622420d1c127144d0646474832082f305e40658231005e049c0d1819109a206f423d842f036e3dac2228add0eaa28820dec6ff001506460058191005606ae58084910dfe2b9a0c8c1910015068e005889503231bfc061417b880a04220bcc0cb005e00440bd8231112a002c0158a4d149e29241e688f911d201040bc417b802230aa0bcc2291469057e0e3870b0081032e0178011019605e40bd8acf02be29142788191144e068c0f38b0a83470d0c3548f110f221d642f98a7a832313c407c84cf1eaa2c2c1968af9181606cc7bc894708ae214420586f082f705e4697415f82f2057c57641798016057e065815f02f62b3c0bc8537065a229c68d8c27144e41fc22f8af882f305e458540a5867202920bdc15f1a5d05b651f84911485053683a87870daa120424486330f6a00dc2d88724819705ec583817b019600bc008814d148a05b45678bb3161612d4576416d89e205b45678a2703222bb20b6c6a921c2201c58685d904022bb20a6c17b019600bc0088a45159e05340d1818309e205b40ed8a27161624e4059418389a217ea0b6ce3d02da060a0d1cfb70bb2251c71e414d87ca06d42788b0d029a03ba0bdc00b02bf00440678f7080fb17a419b807c82bb021c059415780223dc20a9c4e500c206aa065c01101963dc20a8c4ff1f3d032e0658d2e829b0ca453d40cf9a9e1bfc3d440cb8682073400540bf80a202fc084402f805e2a1a038c50100790156273834900a9011e0658fc6805f00bc0238011046228dc038800b151e2a4c2788a9705e6239444c8f1319422a241a682430862033c54e407180562a6c2688a97146e033c54e812714320ce4202907f00e20c8447484c11521033e17983530f1608b452981511fce0ddc0cd80798ab204f2017c0110a1604b403c834109ce015403840218bb23eda008c0210022048c545402b89ca09f2008c123002200845504011802200840918b4f024600ac728835f005e002a015c12300562b4c08f8a1f0a1229cc067816515ae2b2c7f48acd0c4622c42438445159e1bfc564413f8a2a29da081ccd90d9d031e2cc8af0815b0bb436b815280230084008812310b90046010850b0022031c05686a90246040c09f83e0820713bc1a18ad3079a23fc43f81fb11ca2b2a056c123169d004601080110016048c7284081890e)) (q (ReplayFast.packedGroup 6 0x3ba02cc059000a004c04e87af155a02ae19380c1056d0276267801309e200bc54b8327087d014602880658102053a028c7350026001407c800b00ca2a4c554814b12720c9c26781b3045629ec86d81c70156213c7898f0f0fd63c248628bd11ed208ec11c8051013901960098105045601362438a788027004c093804d001629142768a41000a28e450980651492239444d80c78fe2443c52140658462004a026c1230025008e0058b07009a052a009c0230016004a011c11f004500a602c8b0c8047142c0968005004600a40328aa114362a94302821514dd01960328acb029e2b4c50f84ed05c208545394065801608540638065144d031e10a80c701e21e7c05d8aea81e313b407888e50c0a29fa078c89b11461fc43e18c5d04360f5452840c789da0c9c69b8a23087e28aa026c617161500a60118163009a00a45658a7315162b4c0b28a1e805301340058327028600a45498b070cf6052a014c16906be0c9c0a1804d09da123c0f4836b10a2215c3f888e910fe3dfc06388e501a200a47c4877f0b0e1aec41b802a81432a3c54b82e114d90136002804d1596053c5458ad309da1ebc30b8ad915ae03c45c8404d844a34dc0058327028605a40268a6101422be2026c327000a13b40b880f10cea04cc1b5879f10a2215440d817b125a2bc457a8a5d18160134357417b8886079c58c4171800a017c2298f2682d30c9c0a180f71a6e05a439a84ef00b2141c1b581dd109d050e69b800b1446289c51584ed087d04ce5478a970c2e2a6a03ccacb15161ebc569405980162a4c58387af0295012e5118a1914621ebc5154023801608ac117822102c601640118f971fca012c0bd848f03d1008e283802280b32b2c5398a8b143e29640e3814300b1008e1938d37004605c41b580f703fa213c428873509de3c3c3f88bd10eda04cc03c417b9446285c3778a2e82e305c45118a1721b602ac42881430fe208bc07141719a6e002c0b8817b00cb01940a5417b864e3e9a0b8ca171eda28c2011ca8f151628640118a6c82df2a445458a5315360b640bf4169842e2b620b1c025002228e2026c6550bb61ccc07b910d04b609943dd81a9035a072c02681730a45053e0058ace80b30cd402c414b80162bb2003c00703dd05265d9800c804b09440124075863201d2045c4d30b9102262a683ae8007022c0018088827f04fc02040a589e21d540528339099a00e46fc8405218a43fc05a80b90dfa11c209fc0c111cd047623685bc820b436c060884e8203064450340e189a63db2069c237060a328204ec08d0ae618bc0a4407b91323c4c87f889b0fe2134c19a80e1168201ec04e8f1301f21cd40728084819f1fbc060cf131e1e135487f402d865608dc0164053859a014a055c0ab08320612016c2cd005902fe1b790db178501fe194807e8157436c85b81ce8133328478a90da812f239c4788f130f82045c789873301f2046407280be812b3c3c60b873500a203e414e80d30d86072404a87dd105e19c434b84ab0726052c22b8550810b43fc37e90c480a7036437d4005800a094410a8024809f2bd45418c5d145d00ae55c8a1d18ba29c2009ca43090e2912002c00504a208840124005800a00ac027809703b20014015804f0026014c04b84ed1766002c728832d119a04fa029c09709da2ecc58c8a8315ae2bd4194843e809f00ac009804f1ca208040298487160d014e0158013009e39440298201099a23342438a7a80a700ac0278e3c8073134419c817a80570944012800500a6087c015800b0132438401c8085160e2b040828a48810b002c5bc80ab010900e6354880701f60d0c1aa824305da0a14843855f007102ae00581010156239444c88a31e1e1f0c86d816f14f502ae00581fb15d902165208a3d146a293c26784431ed900e614f82ed04861aa41a1803919f100ae02986a90686094401281b50056139400489210bfa02140558d4f039a0304067811d029e05460188b0c829f053c53d902714e1053e08090db109e3c3c7b4862303aa009c098cc930f5104760298251004a41d401b83ff078613fc0cc843c819f00145218487019e2912082d027163504061118ace81cf1bfc51040ab80a600ac0028f708133001428580130259025e0058a4515da2c1c53d880f1615017e276800b0379014e02f805280f3002c5768099144d017e697804f84a200940ea850b000a004c096834119ba054412a401384a2087c01240098a4a149c0c4400584a200941108251004a08541288025000a01e410f811f012e013c08f87e500120d0c12182ed035d00261a1873721de1f94005835b01fa004c00483230ad202ac384805f041e1ecc85183f702c100263f2811f00263ebc354821b040e002465487510abe1eca04bc00b15da2b3c037ca2700cb181453d404f8016121c71e8aeb144a025c53c404b8346289a014ca7715ea223c511400983ae0c2c18c835b0c361ecc25681690239001612880251b66094401281711eb60944012807900960bb428d824302e210241ad811503ee07543f28507212e190c359912f071210cc22d802907420f2c36881050b6614ec0b1819b0012053c02780048013200c40587db1ede00247df8e2e809f38a474a8dd3009e3a0a025c07900de0bcc0b8813104a2009410a81830096019428583e11c7a0814586838d160d019617a819d042a) (ReplayFast.packedGroup 6 0x19402e807709a20844676407780160d1466e803b15aa123c0e18ace80df44f456640458076017403284d1001601140108ad4808b0194268821100ca3e84473848f00ba002c1998733007629cc567818b0076142c022811f1479011607c85a10089017601d805d143e28b44338a2e80bb019489e803b159a14ac57f405380763dc2022ca8b00ba2ad201dc03b0083062c005403b80760ea4005403b8452048c022878b0ac2049c6158041005e286401d8a9a808313ac00284f100ca03340208a1b14de2abc556888f0926025a020c00500ca03340208a17227a29e2020c73309e203e427581c7054e14542f4804102be048447388ef11e21ff43f580e510461f0408c823903c60234047814704ae1ae41388082808b01bc28280450d7635c444a856100ee049c00284eb00a6286c5378ab114722ab4554833909e20104243809680ef2a5c51b8a9b15122a4c53681350081014e0028053149a28d42898a3b1492284c39981c7046e010407b8fc280a703b403b805314f6285c5388ca1229a1ffa029c00501da01dc066873301f2071c029804111ce23c423087c1143a443c55d4053960e014c560407795062c2c56281c7065e0364680805280df1584093800509d601bc50d8a6f15622abc51c8aad111e0cd424984f1012d01be2758d2f00ca0ccc347874711ce3c4c61584f1022e150c0614065963a017e2498b0080bb071c23040598b5e1cb2029c0f901a50146065812c809f2b141c38ab0807b00f40028051007a0044002804f1562004c556800b03160e34559405182462a82027c03d0022036c005403d823e00f40918080807b0134005818b009a0d7c284803d06661cfc399801308c6002c84b8f7f0d6619140689099090e289454880f71ef208044a3879f07a2213c42881110bb202dc12d88350fd610a40e583a1026e077c55d404d823e048c2438acd007a002c24390970c4628944698b02807b00f42318e3d001608640bc403d88c638f400584e50e6e004c06580de8033002c265812f047d004e118800500262a8400c8033801600147db91190bb2251c55840198442055c009c00b1312020401980130032002c29b803c80430084357403d801618345908a4d020a2a0a019c1790026002c285824902590066285812d0027002c6d9811f01fa0014005846300261ce4097835f02f21e1c33e911f0b0e18cc148822b0032093c0754013810208bc115811f005600cc04f8013006100ce275816e80574464005401381ee0c9c32684ed0016102402690db01c2213c4288107091a3c3c0094029953a28644698a9a80471794005401388922f443b6807711021194317882f20a9002e005801309e200ac011814b161600f458380050c2e2aa2011c051007a00140158023002613c40148ab1155a145409380cc805300f4014802b0046004c27880330f16013c30b8d711582328478983ab175d013e2788b1911ca35c444c82b3158900ce00984f1007a008c02781270065013e30b804b891e2c5a019c03d0056017c44d87f1004608a4027402b8046004c278800b007a049c002802b02962c1c5548a2715f2172c472402b8052008c0198005024e00f4009804b00b2014c278810d11ca226444d8f130fe232840154059800a2ab45608a2b0eee2bf2025c03305ce00a2019c00b112209dc01e80230052049c02f889d0f7e226c3f88785045a0a9c221805902b6038c8168f328053008c10f803d002600a40ff8023007a00a40198025002613c41a682ef024e08a402580a100ba2bdc0798b1a80bb014407c87af128a2ab402e8a7e8053002c01440338046004c02c812700650166114802280a72a9455c8a230eee2baa01ec231004500ce055848f163e033c04d402380ca004c27880590066014c01e802280a705240028aa5155a2ac4196843e807b00cc02c8013007a01462438aea807b13c41938149087e0762019c059000a014400580331552052c58589c110ce29ec2d48b088067004c002805109e200cc5528327091e014c5798d63157100ce02c8005007a2ac44e08032807b0164009805109e20c9c247805304561414037803d158a2704538406f95021bbc58e4059800a014400984f100160164554814b064e133c037843f160d01be115847900dd016600280510026016404c8079154a2ab453784cf095101e6278832700a601e455c8a7721b6215c173887f00bd01e6278832700a6123c03c80c10152050a060c60505ce29c204cc059000a0144009811501e203045378099153d0306009811500a203c427883270182014c55c40f18a16065409640c1802613c4193805300b201442478479048211fc538860514390166002805100b20434557848b154d01660288059021a02ae2478af280b30c9c02c801300a213c4247810d00f3133c21f8b1680b3014400981150a160822028c013000a014402c8af715b22acc26783270442125c58d405980a207dc002801309e201e45658923029e2a84267805915a6110c472831f1132226c78982151042086c08b8a7314b203540df4079802600140058079154a02ac57640798026014400284f10016016403c8aa9155a2394060889880f3133c009800b064e01e424b8b0680f3004c0608327002613c4427889906d22394085405984420146028800b02a10146009800509e2014403c8059151e2a94578809d864e))) (q (q (ReplayFast.packedGroup 6 0x87c00584e50e6e000c000850b00a1005624880e6802329e410983d28007000400a80030016139c07d811f0f9629147d5866d0319000e008801d0006005400580050002373400d8fb70bb208845568b0716320c9c0518faa8037002c326838d16162c0437f84910035007600a8127159e002c37f8b2e80070054005811f0006015452240038016005400184cd00aa2be2001c0010016088400a800300aa2c1a001c0f9002200740058001042a000c00a84ef0e6a139c0fb80230652436c7a2884f0f8611147898f0f01ca43fc3b5876d01a215cc31286510ca6009478990c521fe0344204805500a6025455e4025801613bc3b68623055e1dac35d8e81030e1f2c0cb402380aa29ea00ec00b002a049c02a8ace80372b9c1c68ae2802b00f44578011000208540938081090e041453c40118016049c000801915b200c458680111642134400a8a85119a22b458d4015842a0002008c01900622c3402a800a800700640018127000a00445588ab3155e07145504011824e004400a800b0002006c56a8b09163a0e344568b168037049c0088dcd169e0e6402f40158026012c2478ad5071a2c72008c12700322c8458f886715b1000e00580551a5d0006000812300060054000801b0022006400590971516188c014401b800200f400a800b00362a4a00ac0150246000200ac003002a0004008801d0016425c311883911f223a45038acd11a6289200ec003002a13bc00080110032002c00e832701de013484b8623107243c447c890105b60b343f887c321b6008c023910f15fe29e414b8b0080472c1c3348ac0803b004400c8ad7009a2b3c00dd11902a5005600c8003146200040088b030176048c3cf8ad88007047c000c001146e000c0008025147213bc5218015149a22bc5038a4511ce152c0b64015948628e400580151426443c3f78f0f079a44645244015947213bc0058127147a0c9c0778a490026006c5224003800600060008015004600740938a8b071a2a5c0098a93005e0c840aa8a90804700540008a9b0046007650c802f1522121c8878a930f5600743f740239522002c02a8068802b008c000c01500560004012800b0066004c01d8aa715521d540d0403b8026002c39980f9227a2be419084ff0ea644e48ac822b14f100ce0128033155a2a9c48e80a48067134489e8afd00fa0e3453c8229159900060158015004a0004009803b004a286c0938033154100ee199803e80031cfc0008a1b0076049c55040018666000401fc03f144a0404513403f801613440938fb70bb21d2447488a706423942000c00b081200040ec402b802a00940158019156644f4581402b802a134400580191462049c7db8ad90bb21aba00ac03f005600540128013001644640214015804a0054020804396162c04558913f06410106005802502a62c1c57c8aa9079a376c88740158082121c580800b091e006424381e515fe067c17780150f2a01640b0402b8032010c0158b20808700c400580191642054c586403f807e010c0058047a23228ba021c03f013e002c5178153144d006e30488cb069209240dc90cd0036010c81a8f8300ae01241f8403f807e009402780470026002c02e91190c1a13fc541875322c1017688c8b0a808f004c023404f824e0094020804f09e2002c02e80551632027401d405d960e0274554404f824e0104023c00b09ce049c56b8acf1eca0ffc27f8737037211447bb40418102002c0208327065229bc2f28ab0808313c407781d8807f00c40058019164201545864031803200c2016c0471471000e00c8a4e8003134424383330e6a13c407c8df90c5a01f40db88f911f623fc7878e3707361114236846b08ce23a403580d701aa04742f085db0caa211c3a3808d07fa210c34585390fa21f6436088610d6a000c1ca857f03f205cc3dd800104b6096401f4023953a00660058989008200640b18025003200bc011802d007501162738fc701f6017201dc4f1001624745568ab109a223344a380b30bb23edc50d402d804a002c00c8219155e124c5534023803200ec0128aa08033013c022802300760184113911f002600641158acf1616289c55e8a7b01ee00b2030c04100ca01bc89e804f007a01841af80230df21d8c7bf80d115f22a4457e89330cd22aec4a383d1106e22f40bb85e10bb61a2c337406f80ca018402283d10d2a2892032c04f007a002c03080450046019410c87c916010196513821d145d0186022803b143e013c011803d159e08740378ad680a72be48798adc809f01140294047a27a290a022c00b1312011c027873f0016139c02280fb004609442828fb700ba3d942ec8fc720061484030815911e61b543e180be808f013c243873f0016139c02280fb04a2011c100404f809e002c011825100ee019458585010daa0182027c00b008a008c128803d00ee14140548061149a1b5c02740778016139c07d8251008f017428f40458016262401180450daa1404005825100ca011c030c4e701f63edc02e8f6519ba400c1d14047808a002c2738046808b00ec728402380c22bfc030804500ee28b40118a8100762b54192910e80c301e4022800b007a124c0308af880f300ec285812d00ef0114032c00b09ca03ec1a48cdd0016094402ecf6522c60322022c06509a2011402e83450016337403b821100f2070c5844079808a) (ReplayFast.packedGroup 6 0x1aec05382c8801b0cac54287171469001e10f821b04420014001800717d22f2c50b832b0019001e11080030436001c1948b19001b00940398355008e0114004824314ca2c5c58d8a4905be0bec27b869b160e1bec87880d10d76188c38a80910271001e110821f15a500060018017007a0004020823100a2001c002805700020104118802906d621442d1803e800f015c26b80208003001402a800500ba004402b84d7000a003c06e8749000e0144116802f1dc20044311800f000a0374003805709ae1d2447388ef104622e40a08051003a08b400080650e66071c3f58235001a0d4c39c833b003e0c8c01f805b01620fbc1bc8efe801b239c787800d1dc218b4021400d80563dac00d40078022003c00e805709ae005c00288cd09ae017c01b8a17000e0574605800d09ea0054018401180ae135c002806b0022007401b85e90d5e014a008c00500ae135c0138057001e001403580330046223c4738f130bd2016c21080b50172004c027818b010a0042007c64d0002139c00b80051f6e3d943e5804d0c32003c2e88e85007501562f4805c809b19848014015802a0152016c59b005901260b380488097012c00b404980de005a023c067002d01160d88016801f003c0984015807221a403c801500da225400180450259005600a889500a1005602e805900da071c00a80471f6a01042f481750099011e023806d002e2f0402c801500e201ec1b58041002e21444749153009101ee038804100da0164026861f00b901e600e8227008101b67da806d05ea2254434807480db01ec44a806d00f21e1c00b86f480f71b5403d80810c8a19043da872a81031b5403d90750e561aac0a2407b80f241d428086d500f61df418883071cc2051203dc78720ea22541b985b500e901e683a86d509123f2c188830706e63984672406d80da05341dc889505ea01d6002823280db1e24036406189f636c2025c3430f2e39e2012c125003a0094020403b8682044a016c02d159204ac01d402d807600b40878003007601845108b4700950186094803a805b00b4574404b86d621441a78ae6805b000c030804b005a00145b2402d807600b4031c32b0e2d018686d884f009600ec0018593147d00b6016803a80731e2401c402d82522882014c32d066e00ca012cdb3000500760128015003a137c0028027919a017200ec005003a047c50b401d802a233408f801509ae0072012c12300a100660c58002802b005c01e4005800a000a003c62d1ed638dc2bc85a711f1001600384e1025208ac1128215045223ac79585e51ece30243e581ed03e207cc300837506e6097481584fb000a0c5407f8fd90032201400a40198f1204f200ac0150596299c52f8a5917ea29a200ac31b0986378c141862108061a1482b8d5a800b162c00284e105621a0c191820d0a21001e00c8061004a000c11490a100020cfc0c083bb002a0d7c00381ed0205001e11490a1004a000c0c083bd0222000400a835f000e0a4484b811f07fe0cfc112842900ea07d41d0839f012607ac0ef837305161a8c17e4015804a000c0c083bd077608541129097118a1bfc1ff811104524284000833f002e08ac3d1817d200e3c743258475085201d400281d31b2612bc1d0825d084607d408d80270dee02bc0b5827b072e1c940cd8014804b000c000833f045608541148079117e04b428390970d66162c012817d0a8a192a012c0030452000403c812d212e141c359858b0222005c2c2835f0522210484c853d0a3241d43da86cf1ded00660008229022a04b4088833f002e08ac112821500c600940018fb71a9e337427387cb03e2180412a813b026200642c09085076500963d387a30a0a02b200cc029005a009400c801b065a107a031c001045204540968111067e089410a8fad00063edc6a784e71eca371c37f8cdd01da018c12a40799a9e1ea2003c903000d01de26b818e80e728ac094804080df138c314406da0ea0aec36a872d0e5215541b9404b824a00ea024caad009219ac025406b843e0162034c3ff09f623ac1ba84388073303c001403180721a340184001800201ca00bc001002d01960008eb680c30004523405f800226ba02ec00114f901660008a9480af000457d405580022f72029c00116d501460008ad0809f00044ee404d80022aaa025c001180d01260008c0c808f000455f404380022c52020c001161d00fe0008a28807b0004589403b80022b8201cc00117c900de0008b68806700045e4403180022f8a017c00114c500b60008b88805700045b1402980022e52012c0011771008e0008b42803b00045aa401b80022eea00cc001176900560008bb6802700045f64011800230b2006c00117cd002e27187930a21001639d873d006d000e0068001800a000c009800b002200044568aa880070064091801500360064001800b00222ab401e8aa11552022c22286ff1545006e00c800b0022000406d8ab0803300540088aad1472004400184d309de002c00081f70a160854537807b0a1a111455186ff07be2a9a001c0110006286a00ac0191566004600882210001004600a801b227a002c000801916062bf4277801115f21bfc7d58add0c4601b44698a7904262b32008c019002a006c89e8b030006000401e802d007204fc1c680108037006c00581ab1c7900560058003144a0054101401b8002)) (q (ReplayFast.packedGroup 5 0x24002802500061c5c00040098002000c0028011021e0022006c0110013218c0104007800e00745098a39003a001451a90db018e2142003c001000600740098009142628f40068a4d009601147b384fb004e3024359821b000e03d412e88db0eca28ca006c01d001200345248005003a28d45098013010e28f2006c013003a28f4000800309c208bc519800d061e292a006c0771485002600080030b2e000c000800f002600340c9800300ea062c009800d032601d40028015143e009400f80010006138400880091e5602f460440098e6e00240228a2d05be0bec0c68a26802b00340008003000a0054087804b008a004400b8019004a1c5a00cc0130002000c56a859d063a169200ac00d00060004007800500261a740c98003000201d400a87170316004200ac013000a1a74000800315ae137c00a8011063a0e6a00ac0130326006403a400d8006004c0028001002a008c0148017001a296456b8a730436137c545807d00420042006c029000a000c0008021001900a6009822f14b203a453440238006012c000810f0026003452c821b004d00360088003003a00140008495001900560008013000a287c50a8025045e086c00b8a19002a043c20f8010802b285410d8a19045e005c0098a1f000a285c51780150a1e289200aca2d002a008a013c00100360124795402586560ca450b4017804e005c58c802915a6000c02080250055005e0208003005a005c53f402d8082009c0148ad30006049424a8a48805711dc524402780820044014810f004d00a60958040804f2c64569876300462c5c2878afc804b04940204023802200e4000402189c230243e585850c3100760928000802f1854604401180220014542400f89f6003a008c011004228c2008c0111642005c56c8043003a000a010c129008500761a890da8023007454e8043000600440308b1a8023005c56c80030086008414a86ff163e00b43d080108043007454e804300060ffc27d84390c86191c0108017064a2b62010c003008604a45188b0309b20ffc27d801715b20ca40ed84e1221e042455980b1018a0d0c122828b1eca0a1c0dd89ce803b010c001825f0006010c0fb801b80d2302200bc12b008500560e3862d1ed223e4474882101f21cd419b807d024222e445487bb0e8a135c01a86770111004e0958000801f3fa43308c08800f1cfc0008129000e0d0c2348045001e0cac1b588550f7e086c5358b1f0b3a0004008cf2b1812188c895400f8002018c0028001043600941a18469001a01145258a3300fe213c787800100120d0c1218355004a23ac79586230b16082c103864303321da4062824d034e) (q (ReplayFast.packedGroup 1 0x3400380130002000c00e8a3d143e002424e8ad68013004c00e8007147a0004001810f2232004400b84fb0036002c10d8c0914b2176400c4007800e) (ReplayFast.packedGroup 0 0x10252000c00280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30782 : (runProg 6 (evenMask 217) (s30782,get4 s30782 0) p30782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h31 h44 h64 h72 h76 h80 h88 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4662 u106 106),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R (R Z6883 u64 64) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z267,Z3690,Z267,Z267⟩,⟨Z1353,(R (R Z4963 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R Z6008 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7523 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3886,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),(R Z6291 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u44 Z3060 44),Z7846,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z962,Z4206,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5317,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z4911 u12 12) u76 76),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2786,(R (R Z7030 u64 64) u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1381 u31 31),(R (R Z4980 u12 12) u76 76),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2297 45),(R Z6078 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,Z7578,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4074 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1498 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2499 49),Z6408,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3093⟩,⟨⟨Z1003,Z4310,Z1003,Z1003⟩,⟨Z1751,Z5380,Z1751,Z1751⟩,⟨Z2649,(R Z6672 u64 64),Z2649,Z2649⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1278,(R (R Z4928 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2042,(R Z5798 u106 106),Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z7209,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨Z1408,(R (R Z4998 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6170,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3011,Z7688,Z3011,Z3011⟩⟩,⟨⟨Z883,(R (R Z4102 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1532 93),Z5139,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6496,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3176⟩,⟨⟨(R u88 Z1033 88),(R Z4442 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1800,Z5441,Z1800,Z1800⟩,⟨Z2677,(R (R Z6763 u64 64) u68 68),Z2677,Z2677⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R (R Z4946 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2156,(R (R Z5958 u68 68) u71 71),Z2156,Z2156⟩,⟨(R u88 Z2870 88),Z7321,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨(R Z1434 u12 12),(R (R Z5016 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2357 109),(R Z6232 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,Z7761,Z3038,Z3038⟩⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,⟨Z1604,Z5187,Z1604,Z1604⟩,⟨(R u113 Z2556 113),(R Z6540 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3209⟩,⟨⟨(R Z1116 u24 24),Z4538,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨Z2745,(R (R Z6831 u68 68) u104 104),Z2745,Z2745⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1179 88),Z4690,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1924,(R Z5635 u106 106),Z1924,Z1924⟩,⟨Z2774,(R Z6913 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R Z271 u8 8),Z3729,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1357,(R (R Z4967 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u44 Z2244 44),(R Z6016 u68 68),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2952,(R Z7540 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4051 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z6358,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3067⟩,⟨⟨Z983,Z4250,Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5335,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6612 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3296⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4916 u12 12) u76 76),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5724,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2792,(R (R Z7094 u64 64) u71 71),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z4985 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u45 Z2305 45),(R Z6090 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2985,(R Z7587 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4083 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1502 29),Z5072,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z6420 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z1011 u24 24),(R Z4342 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1760 u106 106),Z5388,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2653,Z6682,Z2653,Z2653⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5811,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z7219 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3830,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5002 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3021,(R Z7722 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z901,(R (R Z4107 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1536 93),Z5156,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u29 Z1050 29),(R Z4486 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1815,Z5459,Z1815,Z1815⟩,⟨Z2681,(R (R Z6778 u64 64) u68 68),Z2681,Z2681⟩,Z3352⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3642,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1329,(R (R Z4950 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u44 Z2197 44),(R Z5968 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2877,(R Z7361 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z559 u76 76),Z3874,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1440,(R (R Z5020 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2365 109),Z6250,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3044,(R (R Z7775 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z932,Z4154,Z932,Z932⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5217,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2575,Z6552,Z2575,Z2575⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z1121 u24 24),Z4565,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z5504,Z1834,Z1834⟩,⟨Z2749,(R Z6839 u68 68),Z2749,Z2749⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1228 88),Z4731,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨Z2778,(R Z6966 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R Z321 u8 8),Z3735,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1362,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1362,Z1362⟩,⟨(R u44 Z2253 44),(R Z6024 u68 68),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2962,(R Z7544 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4058 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1489 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6378,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3079⟩,⟨⟨Z988,Z4266,Z988,Z988⟩,⟨Z1723,Z5358,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4920 u12 12) u76 76),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u103 Z2020 103),(R Z5770 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2805,(R (R Z7146 u71 71) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,⟨Z1394,(R (R Z4989 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z6130 u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R Z7608 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4087 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5093,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3105⟩,⟨⟨Z1017,Z4350,Z1017,Z1017⟩,⟨Z1765,(R Z5401 u106 106),Z1765,Z1765⟩,⟨Z2665,Z6690,Z2665,Z2665⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R (R Z4937 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z5844 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z7242,Z2843,Z2843⟩⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨Z1417,(R (R Z5007 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3029,Z7730,Z3029,Z3029⟩⟩,⟨⟨Z908,(R (R Z4114 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1582 93),Z5162,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2548,Z6520,Z2548,Z2548⟩,Z3197⟩,⟨⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z6800 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R (R Z4954 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2229,(R Z5986 u68 68),Z2229,Z2229⟩,⟨(R Z2887 u104 104),(R Z7493 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z563 u76 76),Z3878,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1448,(R (R Z5025 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,(R Z7810 u104 104),Z3048,Z3048⟩⟩,⟨⟨Z941,Z4170,Z941,Z941⟩,⟨(R u88 Z1641 88),Z5279,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2579 49),Z6562,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3246⟩,⟨⟨(R u88 Z1134 88),(R Z4595 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,(R Z5567 u106 106),Z1847,Z1847⟩,⟨Z2756,(R (R Z6855 u64 64) u68 68),Z2756,Z2756⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1232 88),(R (R Z4907 u12 12) u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1940,Z5697,Z1940,Z1940⟩,⟨Z2782,(R (R (R Z7015 u64 64) u70 70) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3758,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1374,(R (R Z4976 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6060 u70 70),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2968,(R Z7560 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4065 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1493 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z6396,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3085⟩,⟨⟨Z993,Z4294,Z993,Z993⟩,⟨Z1735,(R Z5375 u106 106),Z1735,Z1735⟩,⟨Z2639,Z6662,Z2639,Z2639⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1260 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z5777,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z7166 u64 64) u71 71),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z477,Z3799,Z477,Z477⟩,⟨Z1402,(R (R Z4993 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z6150 u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2998 u106 106),(R Z7626 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4097 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),Z5110,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1024,Z4366,Z1024,Z1024⟩,⟨(R u103 Z1796 103),Z5410,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,(R Z6712 u64 64),Z2672,Z2672⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R (R Z4941 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2146,Z5866,Z2146,Z2146⟩,⟨(R (R Z2864 u24 24) u64 64),Z7283,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z531,Z3855,Z531,Z531⟩,⟨Z1424,(R (R Z5011 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u45 Z2336 45),Z6222,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3033,(R Z7740 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z924,(R (R Z4119 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1592 93),Z5181,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3205⟩,⟨⟨Z1091,Z4510,Z1091,Z1091⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨Z2734,(R (R Z6810 u68 68) u104 104),Z2734,Z2734⟩,Z3380⟩⟩,⟨⟨⟨Z256,Z3670,Z256,Z256⟩,⟨Z1346,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1346,Z1346⟩,⟨Z2235,(R Z5994 u68 68),Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z7514 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3882,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1462 u76 76),(R (R (R Z5036 u12 12) u76 76) u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2409 109),Z6282,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,(R Z7839 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z955,Z4186,Z955,Z955⟩,⟨(R u88 Z1650 88),Z5302,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2589 49),Z6582,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3260⟩,⟨⟨Z1160,Z4606,Z1160,Z1160⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5588,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2763,(R Z6876 u68 68),Z2763,Z2763⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4682,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u109 Z1906 109),Z5615,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,(R (R Z6884 u70 70) u71 71),Z2771,Z2771⟩⟩,⟨⟨(R Z268 u8 8),Z3691,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1354,(R (R Z4964 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2240 u108 108),(R Z6010 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7530 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,(R (R Z3899 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),(R Z6292 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3061,(R Z7847 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z967,Z4210,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5318,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1238 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1967,Z5715,Z1967,Z1967⟩,⟨Z2787,(R Z7039 u71 71),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z3764,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1382 u31 31),(R (R Z4981 u12 12) u76 76),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2300 45),(R Z6080 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,Z7579,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4077 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1499 93),Z5060,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3096⟩,⟨⟨Z1004,Z4314,Z1004,Z1004⟩,⟨Z1754,Z5381,Z1754,Z1754⟩,⟨Z2650,Z6674,Z2650,Z2650⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4930 u12 12) u76 76) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R Z5800 u106 106),Z2044,Z2044⟩,⟨(R u103 Z2829 103),Z7211,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z502,Z3826,Z502,Z502⟩,⟨Z1409,(R (R Z4999 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6172,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3012,(R Z7696 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z894,(R (R Z4103 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1533 93),Z5143,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z6500,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z1039 u68 68),Z4446,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u103 Z1808 103),Z5448,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,(R Z6766 u68 68),Z2678,Z2678⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3637,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1323,(R (R Z4947 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2189,(R (R Z5960 u68 68) u71 71),Z2189,Z2189⟩,⟨Z2871,Z7323,Z2871,Z2871⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨(R Z1437 u12 12),(R (R Z5017 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2358 109),Z6238,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R Z7762 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,⟨Z1606,Z5203,Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3211⟩,⟨⟨(R Z1117 u24 24),Z4546,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z5500,Z1831,Z1831⟩,⟨Z2746,(R Z6833 u68 68),Z2746,Z2746⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1181 88),Z4702,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1927,Z5644,Z1927,Z1927⟩,⟨Z2775,(R (R Z6951 u70 70) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z273 u8 8),Z3730,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1358,(R (R Z4968 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u44 Z2245 44),(R Z6018 u68 68),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2953,(R Z7541 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4054 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,(R u44 Z3068 44)⟩,⟨⟨Z984,Z4254,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z4917 u12 12) u76 76),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5735 u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2794,(R (R Z7106 u64 64) u71 71),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z4986 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u45 Z2312 45),(R Z6094 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,(R Z7596 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4084 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1503 29),Z5083,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z1014 u24 24),Z4345,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1761,(R Z5397 u106 106),Z1761,Z1761⟩,⟨Z2654,Z6683,Z2654,Z2654⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5841 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2835,Z7222,Z2835,Z2835⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3832,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5003 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2329,Z6190,Z2329,Z2329⟩,⟨Z3023,Z7725,Z3023,Z3023⟩⟩,⟨⟨Z902,(R (R Z4110 u12 12) u76 76),Z902,Z902⟩,⟨Z1552,(R Z5158 u106 106),Z1552,Z1552⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3183⟩,⟨⟨(R u29 Z1056 29),Z4490,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1818,Z5460,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z6793 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3353⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1330,(R (R Z4951 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u44 Z2198 44),(R Z5974 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u88 Z2879 88),(R (R Z7376 u64 64) u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z560 u76 76),Z3875,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1441,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1441,Z1441⟩,⟨(R Z2381 u106 106),Z6252,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3045,(R Z7786 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5263,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2576 49),Z6554,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u88 Z1122 88),Z4567,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z1836 44),Z5526,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2750,(R (R Z6840 u68 68) u104 104),Z2750,Z2750⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1229 88),(R (R Z4904 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1936,Z5671,Z1936,Z1936⟩,⟨Z2779,(R (R Z6970 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3739,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1368,(R (R Z4973 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u44 Z2254 44),(R (R Z6026 u64 64) u68 68),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2964,(R (R Z7545 u64 64) u104 104),Z2964,Z2964⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4061 u12 12) u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1490 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z6382,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3080⟩,⟨⟨Z989,Z4270,Z989,Z989⟩,⟨Z1732,Z5363,Z1732,Z1732⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1249 88),(R (R Z4921 u12 12) u76 76),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5772 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2815,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z465,Z3793,Z465,Z465⟩,⟨Z1395,(R (R Z4990 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6136 u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2995 u106 106),(R (R Z7611 u64 64) u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4093 u12 12) u76 76) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5097,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1019,Z4352,Z1019,Z1019⟩,⟨(R Z1787 u39 39),Z5403,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,Z6694,Z2668,Z2668⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,(R (R Z4938 u12 12) u76 76),Z1309,Z1309⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2846,(R Z7247 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z524,Z3850,Z524,Z524⟩,⟨Z1418,(R (R Z5008 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 Z2333 45),Z6212,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3030,(R Z7731 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z920,(R (R Z4115 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1583 93),Z5163,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),Z6522,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3199⟩,⟨⟨(R u93 Z1077 93),Z4499,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5474 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3651,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z4955 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2230,(R Z5988 u68 68),Z2230,Z2230⟩,⟨Z2893,Z7495,Z2893,Z2893⟩⟩,⟨⟨Z564,Z3879,Z564,Z564⟩,⟨Z1452,(R (R Z5026 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u45 Z2394 45),Z6270,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,(R (R Z7811 u64 64) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z943,Z4174,Z943,Z943⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5292 u106 106),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3247⟩,⟨⟨(R u88 Z1136 88),Z4598,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5577,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2757,(R (R Z6857 u68 68) u104 104),Z2757,Z2757⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z4908 u12 12) u76 76),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1941,Z5702,Z1941,Z1941⟩,⟨Z2783,(R (R Z7026 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1375,(R (R Z4977 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6062 u70 70),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2969,(R Z7563 u64 64),Z2969,Z2969⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4066 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1494 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),(R Z6398 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3087⟩,⟨⟨Z997,Z4298,Z997,Z997⟩,⟨Z1736,Z5376,Z1736,Z1736⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1261 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z5785,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7202,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z478,Z3800,Z478,Z478⟩,⟨Z1404,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z6158 u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,(R Z7629 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4098 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5132,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 Z1026 88),Z4378,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u103 Z1797 103),Z5411,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2674,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2674,Z2674⟩,Z3329⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1317,(R (R Z4942 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u44 Z2150 44),(R Z5922 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7285,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z3856,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1426,(R (R Z5012 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2337 45),Z6224,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R Z7742 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,⟨(R u93 Z1593 93),Z5183,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),(R Z6530 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3206⟩,⟨⟨Z1095,Z4518,Z1095,Z1095⟩,⟨(R u44 Z1827 44),(R Z5489 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2736,(R Z6812 u68 68),Z2736,Z2736⟩,Z3382⟩⟩,⟨⟨⟨Z264,Z3671,Z264,Z264⟩,⟨Z1347,(R (R Z4960 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2236 u108 108),(R Z5996 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),Z7516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3883,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u76 76),(R (R (R Z5037 u12 12) u76 76) u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6284,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3054,(R Z7841 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z957,Z4187,Z957,Z957⟩,⟨(R u80 Z1651 80),Z5303,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3261⟩,⟨⟨Z1167,Z4614,Z1167,Z1167⟩,⟨Z1871,Z5598,Z1871,Z1871⟩,⟨Z2764,(R (R Z6877 u64 64) u68 68),Z2764,Z2764⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1175 88),Z4686,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5616,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R (R Z6896 u70 70) u71 71),Z2772,Z2772⟩⟩,⟨⟨(R Z269 u8 8),Z3694,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1355,(R (R Z4965 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2241,(R Z6012 u68 68),Z2241,Z2241⟩,⟨Z2942,(R Z7531 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z688,(R (R Z4049 u12 12) u76 76),Z688,Z688⟩,⟨(R (R u29 Z1483 29) u31 31),(R (R Z5042 u12 12) u76 76),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u44 Z3062 44),(R Z7848 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z979,Z4230,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5320 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6608 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R Z1971 u104 104),Z5716,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2789,(R Z7048 u71 71),Z2789,Z2789⟩⟩,⟨⟨Z429,Z3765,Z429,Z429⟩,⟨(R Z1383 u31 31),(R (R Z4982 u12 12) u76 76),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2301 45),(R Z6082 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2979,(R Z7580 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1500,Z5068,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3099 u108 108)⟩,⟨⟨Z1005,Z4326,Z1005,Z1005⟩,⟨Z1757,(R Z5383 u106 106),Z1757,Z1757⟩,⟨Z2651,Z6676,Z2651,Z2651⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u103 Z2830 103),(R Z7214 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z506 u76 76),Z3827,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5000 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,(R Z7704 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z897,(R (R Z4105 u12 12) u76 76),Z897,Z897⟩,⟨(R u93 Z1534 93),Z5148,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),(R Z6504 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1042,Z4458,Z1042,Z1042⟩,⟨(R u103 Z1809 103),Z5451,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2679,(R Z6768 u68 68),Z2679,Z2679⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3639,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1327,(R (R Z4948 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u44 Z2192 44),(R Z5962 u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u88 Z2873 88),(R Z7331 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨(R Z1438 u12 12),(R (R Z5018 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2363 109),Z6242,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,(R Z7767 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z930,Z4146,Z930,Z930⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5212,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2558 113),Z6548,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3228⟩,⟨⟨(R Z1118 u24 24),Z4547,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1832 44),Z5501,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2747,(R Z6836 u68 68),Z2747,Z2747⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1183 88),Z4714,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1928,Z5645,Z1928,Z1928⟩,⟨Z2776,(R Z6954 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z314,Z3732,Z314,Z314⟩,⟨Z1359,(R (R Z4969 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u44 Z2247 44),(R Z6020 u68 68),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2958,(R Z7542 u104 104),Z2958,Z2958⟩⟩,⟨⟨Z696,(R (R Z4055 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1487 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6370 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u44 Z3072 44)⟩,⟨⟨Z985,Z4258,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6620 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4918 u12 12) u76 76),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5746,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2796,(R (R Z7127 u64 64) u71 71),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z4987 u12 12) u76 76),Z1392,Z1392⟩,⟨(R u109 Z2313 109),(R Z6102 u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R Z7604 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4085 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5091,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z1015 u24 24),Z4346,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1762 u106 106),(R Z5398 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,Z6684,Z2659,Z2659⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R Z5842 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z7223,Z2840,Z2840⟩⟩,⟨⟨(R Z510 u106 106),Z3843,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3026,(R Z7726 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z906,(R (R Z4111 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1580 93),Z5159,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3195⟩,⟨⟨(R u29 Z1057 29),Z4491,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,Z5462,Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z6795 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3645,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1333,(R (R Z4952 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u44 Z2199 44),(R Z5978 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u88 Z2881 88),Z7390,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z561 u76 76),Z3876,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1443,(R (R Z5023 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u45 Z2383 45),Z6254,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,Z7789,Z3046,Z3046⟩⟩,⟨⟨Z934,(R Z4163 u106 106),Z934,Z934⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5267,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2577 49),Z6556,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u88 Z1125 88),Z4568,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨Z2753,(R (R Z6847 u64 64) u68 68),Z2753,Z2753⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z4905 u12 12) u76 76),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2780,(R (R Z6991 u64 64) u70 70),Z2780,Z2780⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3741,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1369,(R (R Z4974 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u44 Z2256 44),(R (R Z6028 u64 64) u68 68),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2965,(R Z7556 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z724,(R (R Z4062 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),Z6386,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3082⟩,⟨⟨Z991,Z4278,Z991,Z991⟩,⟨Z1733,Z5368,Z1733,Z1733⟩,⟨Z2626,Z6656,Z2626,Z2626⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R Z4922 u12 12) u76 76),Z1254,Z1254⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R Z5773 u106 106),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7162 u64 64) u71 71),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z466,Z3794,Z466,Z466⟩,⟨Z1396,(R (R Z4991 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z6146 u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2996 u106 106),(R Z7622 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5099,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u88 Z1020 88),Z4354,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1788 u39 39),Z5408,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2669,Z6696,Z2669,Z2669⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1310,(R (R Z4939 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u44 Z2138 44),Z5856,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2852,Z7253,Z2852,Z2852⟩⟩,⟨⟨Z525,Z3852,Z525,Z525⟩,⟨Z1420,(R (R Z5009 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u45 Z2334 45),Z6214,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,(R Z7732 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z922,(R (R Z4117 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1590 93),(R Z5173 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6524,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3200⟩,⟨⟨(R u93 Z1082 93),Z4502,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1823 44),Z5476,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2720 113),(R Z6807 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3663,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1344,(R (R Z4956 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2232,(R Z5990 u68 68),Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R Z7500 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1454,(R (R Z5027 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3050,(R (R Z7816 u64 64) u104 104),Z3050,Z3050⟩⟩,⟨⟨Z953,Z4179,Z953,Z953⟩,⟨(R u88 Z1647 88),(R Z5293 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2587 49),(R Z6572 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3258⟩,⟨⟨(R Z1146 u70 70),Z4602,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5578,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2759,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2759,Z2759⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1234 88),(R (R Z4909 u12 12) u76 76),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨Z2784,(R Z7027 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z4978 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6064 u70 70),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2970,(R Z7565 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4069 u12 12) u76 76),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1495 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z6400 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3089⟩,⟨⟨Z998,Z4302,Z998,Z998⟩,⟨Z1737,Z5378,Z1737,Z1737⟩,⟨Z2646,Z6666,Z2646,Z2646⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1266 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5788,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2822,Z7204,Z2822,Z2822⟩⟩,⟨⟨(R Z481 u12 12),Z3811,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1406,(R (R Z4996 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R Z6164 u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3005,(R Z7631 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4099 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),Z5133,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),(R Z6446 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u88 Z1028 88),Z4386,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1798 103),Z5426,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2675,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2675,Z2675⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1318,(R (R Z4943 u12 12) u76 76),Z1318,Z1318⟩,⟨(R u44 Z2151 44),(R (R Z5954 u68 68) u70 70),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7309,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z3857,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1428,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1428,Z1428⟩,⟨(R u45 Z2338 45),Z6226,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3035,(R (R Z7747 u64 64) u104 104),Z3035,Z3035⟩⟩,⟨⟨Z926,Z4126,Z926,Z926⟩,⟨(R u93 Z1594 93),Z5184,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R Z6532 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3207⟩,⟨⟨Z1105,Z4533,Z1105,Z1105⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2737,(R (R Z6817 u64 64) u68 68),Z2737,Z2737⟩,Z3384⟩⟩,⟨⟨⟨Z265,Z3672,Z265,Z265⟩,⟨Z1348,(R (R Z4961 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2237 u108 108),(R (R Z6000 u68 68) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7521 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3884,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u76 76),(R (R (R Z5038 u12 12) u76 76) u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2411 109),Z6286,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u44 Z3055 44),(R Z7842 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z959,Z4190,Z959,Z959⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5309,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2591 49),Z6588,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3263⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z4618,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R Z1894 u39 39),Z5608,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2768,(R (R Z6880 u64 64) u68 68),Z2768,Z2768⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1178 88),Z4689,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5633 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R Z6904 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R Z270 u8 8),Z3726,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1356,(R (R Z4966 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u44 Z2243 44),(R Z6014 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2946,(R Z7538 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4050 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u44 Z3066 44),(R Z7852 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z980,Z4234,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6610 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1240 88),(R (R Z4915 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5723,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2791,(R (R Z7087 u71 71) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1385 u31 31),(R (R (R Z4984 u12 12) u76 76) u106 106),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2303 45),(R Z6084 u70 70),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,Z7582,Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4079 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1501 29),Z5069,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3100⟩,⟨⟨Z1009,Z4334,Z1009,Z1009⟩,⟨(R Z1759 u106 106),Z5386,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2652,Z6681,Z2652,Z2652⟩,Z3316⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5807,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2832 103),Z7216,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3829,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R (R Z5001 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3020,(R (R Z7711 u64 64) u104 104),Z3020,Z3020⟩⟩,⟨⟨Z900,(R (R Z4106 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1535 93),Z5155,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),Z5454,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2680,(R Z6770 u68 68),Z2680,Z2680⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3641,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1328,(R (R Z4949 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u44 Z2193 44),(R Z5966 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u88 Z2875 88),(R Z7352 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨(R Z1439 u12 12),(R (R Z5019 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2364 109),Z6244,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3043,(R Z7770 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5216,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2574,Z6550,Z2574,Z2574⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1119 u24 24),Z4550,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1833 44),Z5502,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2748,(R (R Z6838 u64 64) u68 68),Z2748,Z2748⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1200 u71 71),Z4726,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1930,Z5657,Z1930,Z1930⟩,⟨Z2777,(R (R Z6958 u64 64) u70 70),Z2777,Z2777⟩⟩,⟨⟨Z317,Z3733,Z317,Z317⟩,⟨Z1360,(R (R Z4970 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u44 Z2248 44),(R Z6022 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2959,(R Z7543 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4057 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1488 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),(R Z6372 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3074 u64 64)⟩,⟨⟨Z986,Z4262,Z986,Z986⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R Z6624 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z4919 u12 12) u76 76),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u103 Z2015 103),Z5760,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2802,(R (R Z7136 u64 64) u71 71),Z2802,Z2802⟩⟩,⟨⟨Z455,Z3783,Z455,Z455⟩,⟨Z1393,(R (R Z4988 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u109 Z2314 109),(R Z6128 u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2993 u106 106),(R Z7606 u104 104),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z830,(R (R Z4086 u12 12) u76 76),Z830,Z830⟩,⟨(R u29 Z1505 29),Z5092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u88 Z1016 88),Z4349,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1763 u106 106),(R Z5399 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z6686 u64 64),Z2662,Z2662⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R (R Z4936 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R Z5843 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z7226 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3847,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1415,(R (R Z5006 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3028,(R Z7729 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z907,(R (R Z4113 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1581 93),Z5160,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6518,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3196⟩,⟨⟨Z1065,Z4492,Z1065,Z1065⟩,⟨(R u44 Z1820 44),Z5464,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2713 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3647,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1335,(R (R Z4953 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2209,(R Z5980 u68 68),Z2209,Z2209⟩,⟨(R u88 Z2884 88),Z7490,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z562 u76 76),Z3877,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1446,(R (R Z5024 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2385 45),Z6256,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R (R Z7807 u64 64) u104 104),Z3047,Z3047⟩⟩,⟨⟨Z936,Z4165,Z936,Z936⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5273,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2578 49),Z6558,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3242⟩,⟨⟨(R u88 Z1132 88),(R Z4594 u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1838 44),Z5557,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2754,(R (R Z6848 u68 68) u104 104),Z2754,Z2754⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1231 88),(R (R Z4906 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1939,Z5695,Z1939,Z1939⟩,⟨Z2781,(R (R Z7000 u64 64) u70 70),Z2781,Z2781⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3756,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1370,(R (R Z4975 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u44 Z2259 44),(R Z6034 u70 70),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2967,Z7559,Z2967,Z2967⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4063 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u93 Z1492 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z6392,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3083⟩,⟨⟨Z992,Z4290,Z992,Z992⟩,⟨Z1734,Z5373,Z1734,Z1734⟩,⟨Z2628,Z6660,Z2628,Z2628⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z5776,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2818,(R Z7165 u71 71),Z2818,Z2818⟩⟩,⟨⟨Z476,Z3797,Z476,Z476⟩,⟨Z1401,(R (R Z4992 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z6148 u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2997 u106 106),Z7625,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5100,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u88 Z1022 88),Z4362,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1789,Z5409,Z1789,Z1789⟩,⟨Z2671,Z6704,Z2671,Z2671⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R (R Z4940 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u44 Z2139 44),Z5865,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7268 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z530,Z3854,Z530,Z530⟩,⟨Z1422,(R (R Z5010 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3032,(R Z7733 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z923,(R (R Z4118 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1591 93),(R Z5176 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3201⟩,⟨⟨(R u93 Z1083 93),Z4506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5478,Z1824,Z1824⟩,⟨Z2731,(R Z6809 u68 68),Z2731,Z2731⟩,Z3375⟩⟩,⟨⟨⟨Z255,Z3665,Z255,Z255⟩,⟨Z1345,(R (R Z4957 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2233,(R Z5992 u68 68),Z2233,Z2233⟩,⟨(R u49 Z2902 49),Z7512,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3881,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1460 u76 76),(R (R Z5028 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2398 45),Z6274,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,Z7835,Z3051,Z3051⟩⟩,⟨⟨Z954,Z4183,Z954,Z954⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5301,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3259⟩,⟨⟨Z1148,Z4604,Z1148,Z1148⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5579,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2762,(R (R Z6873 u64 64) u68 68),Z2762,Z2762⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z4910 u12 12) u76 76),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1945,Z5705,Z1945,Z1945⟩,⟨Z2785,(R Z7029 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,(R (R Z4979 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6072 u70 70) u104 104),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2972,(R Z7566 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),Z6406,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3091⟩,⟨⟨Z999,Z4306,Z999,Z999⟩,⟨Z1750,Z5379,Z1750,Z1750⟩,⟨Z2647,Z6668,Z2647,Z2647⟩,Z3312⟩⟩,⟨⟨⟨Z61,Z3586,Z61,Z61⟩,⟨(R u29 Z1267 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,(R Z5796 u106 106),Z2041,Z2041⟩,⟨(R u103 Z2823 103),(R Z7207 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z483 u12 12),Z3813,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,(R (R Z4997 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R (R Z6167 u64 64) u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3006,(R Z7632 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4101 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3158⟩,⟨⟨Z1030,Z4402,Z1030,Z1030⟩,⟨Z1799,Z5433,Z1799,Z1799⟩,⟨Z2676,(R Z6760 u68 68),Z2676,Z2676⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R (R (R Z4945 u12 12) u76 76) u106 106),Z1321,Z1321⟩,⟨(R u44 Z2152 44),(R (R Z5956 u68 68) u70 70),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2867,(R Z7312 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z550,Z3860,Z550,Z550⟩,⟨Z1431,(R (R Z5015 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u45 Z2339 45),Z6228,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3037,Z7760,Z3037,Z3037⟩⟩,⟨⟨Z927,Z4130,Z927,Z927⟩,⟨(R u93 Z1595 93),Z5185,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3208⟩,⟨⟨Z1114,Z4534,Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5498,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2743,(R Z6829 u68 68),Z2743,Z2743⟩,Z3385⟩⟩,⟨⟨⟨Z266,Z3677,Z266,Z266⟩,⟨Z1349,(R (R Z4962 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R Z6006 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),Z7522,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3885,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u76 76),(R (R (R Z5039 u12 12) u76 76) u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6288,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3056,Z7844,Z3056,Z3056⟩⟩,⟨⟨Z960,Z4194,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2600,Z6592,Z2600,Z2600⟩,Z3291⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z4649 u106 106),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5610 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,(R (R Z6882 u64 64) u68 68),Z2769,Z2769⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30782 ok30782)
