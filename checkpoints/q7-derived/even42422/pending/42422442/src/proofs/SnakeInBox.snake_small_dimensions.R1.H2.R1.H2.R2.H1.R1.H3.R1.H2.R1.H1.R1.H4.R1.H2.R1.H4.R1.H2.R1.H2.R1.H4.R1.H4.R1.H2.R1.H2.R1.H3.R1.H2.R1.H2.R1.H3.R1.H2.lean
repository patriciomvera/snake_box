import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s18797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080987067549089838) (lf 57349) (lf 57349)) (node (lf 29140480991253) (lf 9529917454) (lf 29140480991253) (lf 29140480991253)) (lf 7047258181) (lf 3244301)) (node (node (lf 112709673787531) (lf 131956429455472) (lf 112709673787531) (lf 112709673787531)) (node (lf 9224227824150015983770) (lf 17181769832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 9150666052579047833768) (lf 3318163)) (node (node (lf 1843359) (lf 91269867438118) (lf 1843359) (lf 1843359)) (lf 12027664485213765386246) (lf 1085498367919587536) (lf 123158389948460)) (node (node (lf 127554691580068) (lf 140754334679156) (lf 127554691580068) (lf 127554691580068)) (lf 8929188018558074372242) (lf 17249018103) (lf 9372062961325334003728))) (node (node (node (lf 1597587) (lf 1144026467752984630) (lf 1597587) (lf 1597587)) (node (lf 31339772698647) (lf 17180327958) (lf 31339772698647) (lf 31339772698647)) (lf 15369543845) (lf 3178789)) (node (node (lf 96217938911371) (lf 91269867290632) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592303) (lf 140753863868472) (lf 4362592303) (lf 4362592303)) (lf 139104396091621) (lf 3178869)) (node (node (lf 55528894341157) (lf 16845946950) (lf 55528894341157) (lf 55528894341157)) (lf 57729796874309) (lf 139104664576181) (lf 138550546030644)) (node (node (lf 33538124849165) (lf 458760) (lf 33538124849165) (lf 33538124849165)) (lf 1761481) (lf 1139548161054703804) (lf 9371720700947792756776))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161190) (lf 17181212708) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16577847527) (lf 3408175)) (node (node (lf 1225023080250834952) (lf 10403020812) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819226783) (lf 1153049061244076102) (lf 12819226783) (lf 12819226783)) (lf 140203907735787) (lf 774708755769425936)) (node (node (lf 30239724216359) (lf 138001997414456) (lf 30239724216359) (lf 30239724216359)) (lf 13758980235) (lf 69827109511255) (lf 963880284506996808)) (node (node (lf 1062952877763625100) (lf 1062957271447273480) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2056395) (lf 141304358969585) (lf 1080987067146436648))) (node (node (node (lf 79791760605864921497911300) (lf 16107798640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1414164371881738282) (lf 15570108472) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 136905372803303) (lf 3473729)) (node (node (lf 10256777044239291965458) (lf 2056214) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1630403) (lf 62129856913489) (lf 774711505823563816)) (node (node (lf 1384489) (lf 1130517868967493702) (lf 1384489) (lf 1384489)) (lf 1513271052884049936) (lf 9150697582724241866934) (lf 136354475212835)) (node (node (lf 8781505959233624260750) (lf 639588116658765836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990885) (lf 3187075) (lf 1080987067414872108)))) (node (node (node (node (lf 1106053) (lf 1008906384169156660) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 17181032462) (lf 64324987297813) (lf 64324987297813)) (lf 7852564549) (lf 3490065)) (node (node (lf 112711552868493) (lf 1117015867252473942) (lf 112711552868493) (lf 112711552868493)) (node (lf 532541) (lf 17181818990) (lf 532541) (lf 532541)) (lf 16040943787) (lf 3309923)) (node (node (lf 123158188507280) (lf 1130517866820010022) (lf 123158188507280) (lf 123158188507280)) (lf 1035945575462789314) (lf 16577896691) (lf 819750800632234030)) (node (node (lf 1400875) (lf 9529573384) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 16712114409) (lf 1008905283181117470))) (node (node (node (lf 1409359877) (lf 8855401025763917086774) (lf 1409359877) (lf 1409359877)) (node (lf 65424633258007) (lf 140751447654422) (lf 65424633258007) (lf 65424633258007)) (lf 7047274567) (lf 3326245)) (node (node (lf 783705509597364358) (lf 10402332680) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4228309023) (lf 8707755023276515573828) (lf 4228309023) (lf 4228309023)) (lf 132507057627309) (lf 3449251)) (node (node (lf 95119098552453) (lf 16846225512) (lf 95119098552453) (lf 95119098552453)) (lf 114912455614661) (lf 136905641074869) (lf 12215148598)) (node (node (lf 11068532857727317475340) (lf 15570108424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 2040021) (lf 210015244632126) (lf 1008905283852206120))) (node (node (node (lf 4764803079) (lf 1080987068757049408) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558569) (lf 8707755005684329529380) (lf 35737953558569) (lf 35737953558569)) (lf 16577781927) (lf 3391797)) (node (node (lf 14026940557) (lf 10403037198) (lf 14026940557) (lf 14026940557)) (node (lf 1441187619047702584) (lf 1153049061915164752) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140203907735727) (lf 116559172468752)) (node (node (lf 100617059377319) (lf 138005084799032) (lf 100617059377319) (lf 100617059377319)) (lf 130306155323589) (lf 113038991888536552793096246) (lf 15034056899)) (node (node (lf 61026049777679) (lf 1044943972181000200) (lf 61026049777679) (lf 61026049777679)) (lf 17114587351) (lf 141304224751857) (lf 1008901985585709100))) (node (node (node (lf 1006739467) (lf 136354475901048) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 16509747256) (lf 1548443) (lf 1548443)) (lf 128108608430249) (lf 3195205)) (node (node (lf 1269907) (lf 138004547862550) (lf 1269907) (lf 1269907)) (lf 1459205866317692932) (lf 132507192107241) (lf 11275624488)) (node (node (lf 31338833174537) (lf 140750777180230) (lf 31338833174537) (lf 31338833174537)) (lf 132505178579145) (lf 66528440393833) (lf 139653010448510)) (node (node (lf 3691405331) (lf 9395699724) (lf 3691405331) (lf 3691405331)) (lf 1990887) (lf 3293443) (lf 1008905284254859310)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 458772) (lf 134702322573477) (lf 134702322573477)) (lf 16443580645) (lf 3375389)) (node (node (lf 918828891648401546) (lf 1117024664016584816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953559221) (lf 1062957271447273528) (lf 12953559221) (lf 12953559221)) (lf 1639371844329750572) (lf 3309929)) (node (node (lf 417827) (lf 1130534359494672422) (lf 417827) (lf 417827)) (lf 1035945575395639430) (lf 16577880243) (lf 1116988376039227438)) (node (node (lf 11611234443) (lf 107756703105032) (lf 11611234443) (lf 11611234443)) (lf 14967038151) (lf 2089211) (lf 15033679902))) (node (node (node (lf 4630618117) (lf 138553498976310) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 107763145932836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449927719) (lf 3309863)) (node (node (lf 1187857) (lf 138002668584968) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 1153035866970128452) (lf 8523341855) (lf 8523341855)) (lf 139104127393965) (lf 3416479)) (node (node (lf 99517413499013) (lf 16846274670) (lf 99517413499013) (lf 99517413499013)) (lf 128107132035271) (lf 9298276040563618513108) (lf 1144014371850010678)) (node (node (lf 103915460010125) (lf 107756703383560) (lf 103915460010125) (lf 103915460010125)) (lf 1117015867253227720) (lf 9445881521099734106302) (lf 1008911880922071080))) (node (node (node (lf 4764917767) (lf 13691846728) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023605) (lf 134151559610406) (lf 66524816023605) (lf 66524816023605)) (lf 66528037642281) (lf 3359035)) (node (node (lf 14161436819) (lf 16844783636) (lf 14161436819) (lf 14161436819)) (node (lf 175926223028280) (lf 1153056760107286632) (lf 175926223028280) (lf 175926223028280)) (lf 9372026984762366017710) (lf 774708756708950046)) (node (node (lf 127005875314855) (lf 936856485035114564) (lf 127005875314855) (lf 127005875314855)) (lf 1062963875027697860) (lf 140204444672183) (lf 1835171)) (node (node (lf 11142328850567594819598) (lf 1107999865461932040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 17248821457) (lf 141304224555201) (lf 1008911881190506540))) (node (node (node (lf 7453250302387237781643) (lf 1835220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564827) (lf 127556503011396) (lf 1564827) (lf 1564827)) (lf 128108474212521) (lf 3162439)) (node (node (lf 1288063580368977934) (lf 747687708499165220) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 125907840344261) (lf 132507192074449) (lf 810742501865848876)) (node (node (lf 57728185999397) (lf 140754334384208) (lf 57728185999397) (lf 57728185999397)) (lf 1080987069898653896) (lf 13872496543863466164280) (lf 9150404794865009737744)) (node (node (lf 16308936883) (lf 129751768203276) (lf 16308936883) (lf 16308936883)) (lf 1925315) (lf 3514795) (lf 9371765740242601426990)))) (node (node (node (node (lf 1597575) (lf 1144037462735044660) (lf 1597575) (lf 1597575)) (node (lf 134152566751396) (lf 891803990382395414) (lf 134152566751396) (lf 134152566751396)) (lf 15906676933) (lf 3408159)) (node (node (lf 25840603766799) (lf 139654889996414) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 1044949469739221048) (lf 16980091061) (lf 16980091061)) (lf 132507057873069) (lf 3211631)) (node (node (lf 1466531) (lf 2056248) (lf 1466531) (lf 1466531)) (lf 40136939708425) (lf 66528306044981) (lf 864790095440904244)) (node (node (lf 8633859947400709554314) (lf 11006148616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430150857) (lf 1153060609606975724) (lf 1117015863494377502))) (node (node (node (lf 11074117765) (lf 1144052856032051254) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220161190) (lf 129753378816036) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040927463) (lf 3391789)) (node (node (lf 44531361882121) (lf 138005084798984) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114341567) (lf 8560226107782356140102) (lf 17114341567) (lf 17114341567)) (lf 9298226494919463764140) (lf 3441023)) (node (node (lf 8412490009117514285188) (lf 16846340214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638012101) (lf 9298262528114529304756) (lf 1116998271643877440)) (node (node (lf 846771849111306380) (lf 135247849521160) (lf 846771849111306380) (lf 846771849111306380)) (lf 1826971) (lf 141304359002361) (lf 123158993895464))) (node (node (node (lf 13356032135) (lf 1080987069293920328) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 1153035864956862502) (lf 516157) (lf 516157)) (lf 108807456308923179341512744) (lf 3350935)) (node (node (lf 1243022085866012676) (lf 138005084798996) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 140750441922748) (lf 1144045712696983726) (lf 10940039198)) (node (node (lf 8486322024707362447522) (lf 1130537660042870852) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1062963875027648652) (lf 140204310192311) (lf 16644333688)) (node (node (lf 1071961176664260774) (lf 1099008059235991560) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 876645) (lf 9482770506746634698944) (lf 123158993928236))) (node (node (node (lf 3020038157) (lf 16644833400) (lf 3020038157) (lf 3020038157)) (node (lf 2056371) (lf 135253218738246) (lf 2056371) (lf 2056371)) (lf 9150666052579048063176) (lf 3293511)) (node (node (lf 14966579343) (lf 137999715598372) (lf 14966579343) (lf 14966579343)) (lf 8412634141899923931268) (lf 141303419347153) (lf 112163273670700)) (node (node (lf 10920940896786378440740) (lf 140754334613612) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 14430150867) (lf 141303956300021) (lf 117657408552976)) (node (node (lf 8929043885775664726162) (lf 936825693676175372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8929278100447367282850) (lf 3227913) (lf 123158993944622))))) (node (node (node (node (node (lf 90119) (lf 1117015864568119342) (lf 90119) (lf 90119)) (node (lf 31339638464533) (lf 114358739402766) (lf 31339638464533) (lf 31339638464533)) (lf 7047258149) (lf 3375377)) (node (node (lf 112711552835723) (lf 136354475966584) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548349) (lf 135255768875116) (lf 1548349) (lf 1548349)) (lf 9150666052578913616040) (lf 3514795)) (node (node (lf 1581201) (lf 137999849816102) (lf 1581201) (lf 1581201)) (lf 12027736542807803314182) (lf 1153054011731837136) (lf 138550009159724)) (node (node (lf 127554691580068) (lf 140754334695542) (lf 127554691580068) (lf 127554691580068)) (lf 14295916741) (lf 16712130793) (lf 1008898686111252510))) (node (node (node (lf 7158066364012550996100) (lf 15033876534) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424767508519) (lf 936856480001851414) (lf 65424767508519) (lf 65424767508519)) (lf 1892455) (lf 3195173)) (node (node (lf 96217938911367) (lf 137999849668616) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362592287) (lf 140753998102584) (lf 4362592287) (lf 4362592287)) (lf 132507057823917) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 13959913552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120437257) (lf 139104933028069) (lf 1144013272338382900)) (node (node (lf 59926403915789) (lf 13153894408) (lf 59926403915789) (lf 59926403915789)) (lf 2040023) (lf 2089087) (lf 7379481348182792060968))) (node (node (node (lf 1006706695) (lf 123159530963008) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558581) (lf 1107975676205924388) (lf 35737953558581) (lf 35737953558581)) (lf 16040911047) (lf 3457327)) (node (node (lf 9731956877) (lf 16845471756) (lf 9731956877) (lf 9731956877)) (node (lf 17114325167) (lf 9003074066341757288518) (lf 17114325167) (lf 17114325167)) (lf 132507192090799) (lf 810737552788455440)) (node (node (lf 88858040197222780681601030) (lf 127553751547960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1053954476615417994) (lf 69827109511223) (lf 1144024269602144328)) (node (node (lf 1433647) (lf 1107993268392067080) (lf 1433647) (lf 1433647)) (lf 1663131) (lf 141304358969537) (lf 1117015864165466152))) (node (node (node (lf 9740205152082650513412) (lf 15034122444) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564861) (lf 15838576696) (lf 1564861) (lf 1564861)) (lf 132506789404873) (lf 3522881)) (node (node (lf 10256777044238822162438) (lf 16844783638) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1663171) (lf 62129722695761) (lf 810740302842593320)) (node (node (lf 31338833174565) (lf 1130531063107223622) (lf 31338833174565) (lf 31338833174565)) (lf 184725470322704) (lf 9372063017957162926262) (lf 136354475827320)) (node (node (lf 1466419) (lf 9395404812) (lf 1466419) (lf 1466419)) (lf 1876163) (lf 3195139) (lf 1117015864433901612)))) (node (node (node (node (lf 1138821) (lf 1008911881727377460) (lf 1138821) (lf 1138821)) (node (lf 93089501971846011145191444) (lf 936826793187803150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7852564517) (lf 3178773)) (node (node (lf 112711552835717) (lf 1144037465016746070) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 17181884534) (lf 4094074925) (lf 4094074925)) (lf 9224444023324234301610) (lf 3178857)) (node (node (lf 303139) (lf 1044926383417786406) (lf 303139) (lf 303139)) (lf 963880284776317062) (lf 16443662547) (lf 11678277678)) (node (node (lf 3154485291) (lf 78069083783176) (lf 3154485291) (lf 3154485291)) (lf 65426780905495) (lf 17249018089) (lf 1008906382692761630))) (node (node (node (lf 2483101701) (lf 9371909859828724056118) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 140753058463766) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 3162407)) (node (node (lf 783713206245908618) (lf 16844783624) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8523341879) (lf 1153030369411907652) (lf 8523341879) (lf 8523341879)) (lf 139104127590605) (lf 3539321)) (node (node (lf 125905692598437) (lf 15838961772) (lf 125905692598437) (lf 125905692598437)) (lf 13490512069) (lf 139104664461525) (lf 963877534855512118)) (node (node (lf 11068532865973856059404) (lf 15972810760) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1843401) (lf 1720444884563640382) (lf 7379517376979811090472))) (node (node (node (lf 1543626759) (lf 1117015865776078912) (lf 1543626759) (lf 1543626759)) (node (lf 66524816023607) (lf 11140530214) (lf 66524816023607) (lf 66524816023607)) (lf 15503777959) (lf 3359031)) (node (node (lf 114358941237388) (lf 16845488142) (lf 114358941237388) (lf 114358941237388)) (node (lf 1441187619047702584) (lf 1153055658985029712) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140203773485231) (lf 1116982327450206224)) (node (node (lf 96218610196615) (lf 138005219033144) (lf 96218610196615) (lf 96218610196615)) (lf 114912724033677) (lf 140204444672243) (lf 1736867)) (node (node (lf 11142112669538808283150) (lf 1107994367903711240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 14967038111) (lf 141304224751809) (lf 918833291573231660))) (node (node (node (lf 9597722763) (lf 16913268940) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 2097208) (lf 2056381) (lf 2056381)) (lf 132506789388489) (lf 3227973)) (node (node (lf 1269899) (lf 138004682096662) (lf 1269899) (lf 1269899)) (lf 11953940559313576148996) (lf 141303419363565) (lf 13087604776)) (node (node (lf 57728185999399) (lf 140754334302278) (lf 57728185999399) (lf 57728185999399)) (lf 114912724066449) (lf 66528440393785) (lf 139653010710654)) (node (node (lf 7717969971) (lf 107761535320076) (lf 7717969971) (lf 7717969971)) (lf 1892547) (lf 3350935) (lf 7896026214343152943150)))) (node (node (node (node (lf 1138823) (lf 1080987067951743028) (lf 1138823) (lf 1138823)) (node (lf 103366241173668) (lf 140751447654420) (lf 103366241173668) (lf 103366241173668)) (lf 15638241477) (lf 3391773)) (node (node (lf 918828891447050372) (lf 1144046261780856944) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559213) (lf 140750642249784) (lf 12953559213) (lf 12953559213)) (lf 1639371844329701420) (lf 3178861)) (node (node (lf 1351843) (lf 1130538757541249062) (lf 1351843) (lf 1351843)) (lf 1646665) (lf 16309182643) (lf 138550143377454)) (node (node (lf 15772000427) (lf 108856348950536) (lf 15772000427) (lf 15772000427)) (lf 16577716439) (lf 2056435) (lf 123159530684446))) (node (node (node (lf 2483200005) (lf 1144037462869262390) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418983) (lf 108862657576996) (lf 135801968418983) (lf 135801968418983)) (lf 7986798663) (lf 3326247)) (node (node (lf 9346855575561) (lf 127553751547912) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953575607) (lf 9076843027138708570180) (lf 12953575607) (lf 12953575607)) (lf 9298240007368016167116) (lf 3359103)) (node (node (lf 125906229502117) (lf 16375832692) (lf 125906229502117) (lf 125906229502117)) (lf 15638012103) (lf 9298276040563618513076) (lf 1144021519950659638)) (node (node (lf 130304812884133) (lf 114354578456584) (lf 130304812884133) (lf 130304812884133)) (lf 1827027) (lf 9445881521099733975230) (lf 1008916278968647720))) (node (node (node (lf 4765048839) (lf 14228717640) (lf 4765048839) (lf 4765048839)) (node (lf 66524279119913) (lf 17181229094) (lf 66524279119913) (lf 66524279119913)) (lf 62129453998121) (lf 3391803)) (node (node (lf 115460667555987) (lf 107762541953044) (lf 115460667555987) (lf 115460667555987)) (node (lf 175926223011896) (lf 1153056760912593012) (lf 175926223011896) (lf 175926223011896)) (lf 1080995317913796782) (lf 783715955963707422)) (node (node (lf 100617059360903) (lf 1130517868833275972) (lf 100617059360903) (lf 100617059360903)) (lf 936861435992506508) (lf 136905775440055) (lf 1835075)) (node (node (lf 96218744414351) (lf 140751447654408) (lf 96218744414351) (lf 96218744414351)) (lf 1843409) (lf 141303956250817) (lf 918844286689673260))) (node (node (node (lf 1155085) (lf 16644735096) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 114362497499206) (lf 2056383) (lf 2056383)) (lf 136905372803241) (lf 3211591)) (node (node (lf 157234323775510) (lf 1130494776941264932) (lf 157234323775510) (lf 157234323775510)) (lf 117111747289221) (lf 141303419363537) (lf 819749701120606252)) (node (node (lf 57727112224777) (lf 1130538761970434152) (lf 57727112224777) (lf 57727112224777)) (lf 1008921229187940496) (lf 1693419988264583224) (lf 9371765723749927010320)) (node (node (lf 12282388627) (lf 130851279847436) (lf 12282388627) (lf 12282388627)) (lf 1925283) (lf 3547567) (lf 1008911881324724270)))) (node (node (node (node (lf 1204363) (lf 1008911881861595190) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 458774) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15906676901) (lf 3440927)) (node (node (lf 25840603750411) (lf 9372063014101892137072) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091053) (lf 1107999865461932088) (lf 16980091053) (lf 16980091053)) (lf 139104127639757) (lf 3285391)) (node (node (lf 1351717) (lf 13154607172) (lf 1351717) (lf 1351717)) (lf 57729796874311) (lf 13724918087124272316468) (lf 12080930868)) (node (node (lf 1417261) (lf 1062939679260966920) (lf 1417261) (lf 1417261)) (lf 16711868629) (lf 9445872513900345131196) (lf 138553498779678))) (node (node (node (lf 13221601413) (lf 1008916280579260480) (lf 13221601413) (lf 13221601413)) (node (lf 135252682399922) (lf 130852890460196) (lf 135252682399922) (lf 135252682399922)) (lf 16577798375) (lf 3457325)) (node (node (lf 1224988445433233416) (lf 138005219033096) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12819292335) (lf 9076734941847163109446) (lf 12819292335) (lf 12819292335)) (lf 1957999) (lf 3506559)) (node (node (lf 8412526037914533249156) (lf 2097307) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15638077641) (lf 9298276040562678857908) (lf 138551351337024)) (node (node (lf 1062952877763674276) (lf 891820483057057800) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728715) (lf 141304359002353) (lf 15033761832))) (node (node (node (lf 40134926016521) (lf 1117015866312949832) (lf 40134926016521) (lf 40134926016521)) (node (lf 499755) (lf 13153894456) (lf 499755) (lf 499755)) (lf 108807751456828358694338600) (lf 3375425)) (node (node (lf 47830836371475) (lf 17181925396) (lf 47830836371475) (lf 47830836371475)) (lf 565315) (lf 1974385) (lf 123156242350110)) (node (node (lf 8486285992611741450374) (lf 1130538759554515012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 9372063017957968363734) (lf 2064547)) (node (node (lf 1071952929991475342) (lf 140753863868424) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 106994141370981130044981282) (lf 9482770504547611443392) (lf 15033794604))) (node (node (node (lf 3020005381) (lf 2064608) (lf 3020005381) (lf 3020005381)) (node (lf 1400987) (lf 17181491270) (lf 1400987) (lf 1400987)) (lf 9150666052579048063144) (lf 3178833)) (node (node (lf 999903581552459918) (lf 1130537657895387172) (lf 999903581552459918) (lf 999903581552459918)) (lf 8412670170696942895236) (lf 141303419314385) (lf 11544059948)) (node (node (lf 128104447402149) (lf 1130537662861443182) (lf 128104447402149) (lf 128104447402149)) (lf 16309199059) (lf 136905775554793) (lf 15033565200)) (node (node (lf 1482805) (lf 140746884055052) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3260681) (lf 15033810990))))) (node (node (node (node (node (lf 155655) (lf 138553498910766) (lf 155655) (lf 155655)) (node (lf 64325255864357) (lf 127552879132686) (lf 64325255864357) (lf 64325255864357)) (lf 7315693637) (lf 3408145)) (node (node (lf 95117487743109) (lf 16913268948) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575925) (lf 17181802604) (lf 4362575925) (lf 4362575925)) (lf 7449976939) (lf 3162467)) (node (node (lf 1843345) (lf 1130511269750145062) (lf 1843345) (lf 1843345)) (lf 98531217821732469624815622) (lf 1990771) (lf 1144008874291871788)) (node (node (lf 15570641062) (lf 9395339272) (lf 15570641062) (lf 15570641062)) (lf 16443416773) (lf 141303956283625) (lf 1008900885134540830))) (node (node (node (lf 1089541) (lf 123159530881078) (lf 1089541) (lf 1089541)) (node (lf 65424767508503) (lf 1044942872669356054) (lf 65424767508503) (lf 65424767508503)) (lf 7449944167) (lf 3227941)) (node (node (lf 6420178585566483398790) (lf 1269768) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523358271) (lf 7674737355146901635140) (lf 8523358271) (lf 8523358271)) (lf 139104396091597) (lf 3342711)) (node (node (lf 88255274414891845003001860) (lf 16846028880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 57729259970569) (lf 139104933028053) (lf 864791194952532022)) (node (node (lf 11068316684945203691532) (lf 13288128520) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1843413) (lf 1720444884563640382) (lf 1008901985317273640))) (node (node (node (lf 1543577607) (lf 138552693751872) (lf 1543577607) (lf 1543577607)) (node (lf 31339772813353) (lf 140748494667812) (lf 31339772813353) (lf 31339772813353)) (lf 16040911015) (lf 3506479)) (node (node (lf 114908697059469) (lf 85221546852364) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325151) (lf 1153056757825585222) (lf 17114325151) (lf 17114325151)) (lf 140203907735783) (lf 819744752043212816)) (node (node (lf 88859811084653856798556166) (lf 138004279394360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912724082885) (lf 66528440148023) (lf 1671331)) (node (node (lf 25841409253391) (lf 140750642249736) (lf 25841409253391) (lf 25841409253391)) (lf 1126021966727823514) (lf 141304358904033) (lf 138553498861608))) (node (node (node (lf 9740205152083120300038) (lf 123159665279062) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1548467) (lf 15972810808) (lf 1548467) (lf 1548467)) (lf 132506789404841) (lf 3547567)) (node (node (lf 10256777044239291965446) (lf 138001863180310) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1728707) (lf 1657386792662138960) (lf 900812295390167080)) (node (node (lf 22542605918217) (lf 1130537660177088582) (lf 22542605918217) (lf 22542605918217)) (lf 1513271052884049936) (lf 9372058511608756486326) (lf 16913268899)) (node (node (lf 3691421747) (lf 90169349013516) (lf 3691421747) (lf 3691421747)) (lf 1876131) (lf 3219847) (lf 138553498894380)))) (node (node (node (node (lf 1204357) (lf 123158993993780) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337380) (lf 1153035863346249742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6778560549) (lf 3162391)) (node (node (lf 774698310208405636) (lf 9150666042126304673878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499765) (lf 936856480001851448) (lf 499765) (lf 499765)) (lf 1941613) (lf 3211625)) (node (node (lf 319523) (lf 1130531060959739942) (lf 319523) (lf 319523)) (lf 1035937878814244998) (lf 16443662515) (lf 116559910821934)) (node (node (lf 3020251147) (lf 3758260232) (lf 3020251147) (lf 3020251147)) (lf 14430134471) (lf 1153058410315284712) (lf 1008911880250982430))) (node (node (node (lf 4630585349) (lf 1080987068085960758) (lf 4630585349) (lf 4630585349)) (node (lf 93694038668630720082395158) (lf 91270471270436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7986864231) (lf 3211559)) (node (node (lf 783713206245908614) (lf 138001863180296) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4228243487) (lf 8560226106682844512324) (lf 4228243487) (lf 4228243487)) (lf 139104127590573) (lf 3187075)) (node (node (lf 99517145063557) (lf 16846258284) (lf 99517145063557) (lf 99517145063557)) (lf 128106595147973) (lf 139104664461493) (lf 1116999922186387510)) (node (node (lf 11068532865973856010252) (lf 16375513096) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 2040033) (lf 141304358953199) (lf 1008906383363850280))) (node (node (node (lf 4764852231) (lf 138553499058240) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136297) (lf 114360350015526) (lf 66524279136297) (lf 66524279136297)) (lf 1908841) (lf 3424567)) (node (node (lf 1204243) (lf 137999715434516) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702584) (lf 1153056758496673872) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 140203773452463) (lf 138549405024272)) (node (node (lf 127005338443943) (lf 17181925432) (lf 127005338443943) (lf 127005338443943)) (lf 130306155323533) (lf 136905775538359) (lf 1736771)) (node (node (lf 11142328842320922066958) (lf 140750776483848) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 17114587295) (lf 141304224686305) (lf 1008905284120641580))) (node (node (node (lf 11476770955) (lf 139653010784382) (lf 11476770955) (lf 11476770955)) (node (lf 1564851) (lf 108864805060676) (lf 1564851) (lf 1564851)) (lf 132506789388457) (lf 3293509)) (node (node (lf 156134677839884) (lf 138005219033110) (lf 156134677839884) (lf 156134677839884)) (lf 1459221259480481796) (lf 132507192107217) (lf 138549740724264)) (node (node (lf 57727112241161) (lf 1130537660848177232) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353741) (lf 66528440295481) (lf 138555109433464)) (node (node (lf 12282405043) (lf 114358605185036) (lf 12282405043) (lf 12282405043)) (lf 1892515) (lf 3449251) (lf 1008906383766503470)))) (node (node (node (node (lf 1204359) (lf 1117015864970772532) (lf 1204359) (lf 1204359)) (node (lf 1098981675319574692) (lf 11006148630) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15638241445) (lf 3473693)) (node (node (lf 918828891648401540) (lf 138555109933176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980123837) (lf 1062958370958917688) (lf 16980123837) (lf 16980123837)) (lf 139104396091627) (lf 3195245)) (node (node (lf 1368227) (lf 140754334040102) (lf 1368227) (lf 1368227)) (lf 44535120453701) (lf 9224480056519836713138) (lf 1144009973803499566)) (node (node (lf 11745452171) (lf 114354578178056) (lf 11745452171) (lf 11745452171)) (lf 16577650887) (lf 2056427) (lf 1008923974879068190))) (node (node (node (lf 4630683653) (lf 9150666024534118629430) (lf 4630683653) (lf 4630683653)) (node (lf 135802505322663) (lf 114360215797796) (lf 135802505322663) (lf 135802505322663)) (lf 7986798631) (lf 3457321)) (node (node (lf 44531361898509) (lf 138004279394312) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953575599) (lf 1153049061109858372) (lf 12953575599) (lf 12953575599)) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 16846323828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14027399365) (lf 9298276040563618382004) (lf 12886237248)) (node (node (lf 130303739076749) (lf 127550328602632) (lf 130303739076749) (lf 130303739076749)) (lf 1827019) (lf 9445881521099197104318) (lf 8855337967672552390696))) (node (node (node (lf 11208351879) (lf 15034024008) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023593) (lf 1107976775717552166) (lf 66524816023593) (lf 66524816023593)) (lf 66527500509225) (lf 3473723)) (node (node (lf 3556941843) (lf 138001863180308) (lf 3556941843) (lf 3556941843)) (lf 17248559295) (lf 1144046262788374702) (lf 810737553727979550)) (node (node (lf 127005875364007) (lf 1130531062973005892) (lf 127005875364007) (lf 127005875364007)) (lf 1062963875027697804) (lf 140204310421687) (lf 1835203)) (node (node (lf 131403384938639) (lf 1108013059601661960) (lf 131403384938639) (lf 131403384938639)) (lf 2105569) (lf 9482770506747171700960) (lf 1008916279237083180))) (node (node (node (lf 1140957195) (lf 15034138710) (lf 1140957195) (lf 1140957195)) (node (lf 1466539) (lf 127556637229126) (lf 1466539) (lf 1466539)) (lf 132506789159081) (lf 3227975)) (node (node (lf 157234323775502) (lf 11007123492) (lf 157234323775502) (lf 157234323775502)) (lf 8412670172896167502018) (lf 141303419347177) (lf 864785697394393132)) (node (node (lf 57728185999369) (lf 140754334580840) (lf 57728185999369) (lf 57728185999369)) (lf 1080987069898653840) (lf 1693419988264484920) (lf 954868683783012368)) (node (node (lf 16308953267) (lf 134149814779916) (lf 16308953267) (lf 16308953267)) (lf 1990851) (lf 3178761) (lf 1008916279371300910)))) (node (node (node (node (lf 1335435) (lf 1008916279908171830) (lf 1335435) (lf 1335435)) (node (lf 134153036538020) (lf 13288128534) (lf 134153036538020) (lf 134153036538020)) (lf 16443547845) (lf 3473695)) (node (node (lf 25840603750407) (lf 16844488712) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564735) (lf 140751447654456) (lf 1564735) (lf 1564735)) (lf 139104127639725) (lf 3457393)) (node (node (lf 29140078370853) (lf 16845930564) (lf 29140078370853) (lf 29140078370853)) (lf 44535120453641) (lf 139104933028083) (lf 123157382332451)) (node (node (lf 24741897609229) (lf 11140382728) (lf 24741897609229) (lf 24741897609229)) (lf 1761493) (lf 1153060609606975676) (lf 1144037461258649630))) (node (node (node (lf 13221798021) (lf 123158994092096) (lf 13221798021) (lf 13221798021)) (node (lf 135252212596902) (lf 134151425392676) (lf 135252212596902) (lf 135252212596902)) (lf 15638257863) (lf 3506477)) (node (node (lf 1225023080250851340) (lf 17181925384) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292319) (lf 1153035867104346182) (lf 12819292319) (lf 12819292319)) (lf 69826572574767) (lf 3539327)) (node (node (lf 8412526040113556504708) (lf 2097403) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1044949476249747652) (lf 2023543) (lf 112163609403464)) (node (node (lf 1062944631225090188) (lf 936856480001851400) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056403) (lf 141304359002337) (lf 123159530766376))) (node (node (node (lf 9740061023700435124228) (lf 1144037464077221960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 516139) (lf 13288128568) (lf 516139) (lf 516139)) (lf 108807751488355205487591464) (lf 3408193)) (node (node (lf 47832447049751) (lf 137999849668630) (lf 47832447049751) (lf 47832447049751)) (lf 581699) (lf 62129856946281) (lf 123158389833758)) (node (node (lf 8486322021408760414342) (lf 140750642962500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62127843385361) (lf 9372063017957968363702) (lf 17046986878)) (node (node (lf 1071961176664260750) (lf 140753998102536) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892581) (lf 9482761497348356702400) (lf 123159530799148))) (node (node (node (lf 9887652990688889487364) (lf 17047486590) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2056363) (lf 17181573200) (lf 2056363) (lf 2056363)) (lf 8855486620552901755048) (lf 3211601)) (node (node (lf 1302673) (lf 11141341222) (lf 1302673) (lf 1302673)) (lf 8412670172895966150788) (lf 9445818464107210014928) (lf 116559776604204)) (node (node (lf 11342758052) (lf 1130538762373087342) (lf 11342758052) (lf 11342758052)) (lf 14295916691) (lf 16712130805) (lf 16912613392)) (node (node (lf 31339638579237) (lf 1153035863212032012) (lf 31339638579237) (lf 31339638579237)) (lf 7315726437) (lf 3293449) (lf 123159530815534))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144037462332391470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864341) (lf 130851414065166) (lf 64325255864341) (lf 64325255864341)) (lf 7315693605) (lf 3457297)) (node (node (lf 112709673787525) (lf 139653010849918) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362575917) (lf 135255903092846) (lf 4362575917) (lf 4362575917)) (lf 16040960235) (lf 3195235)) (node (node (lf 1843393) (lf 1130512369261789222) (lf 1843393) (lf 1843393)) (lf 12027736550504384708614) (lf 7986913395) (lf 810743601377476654)) (node (node (lf 15570641060) (lf 76969572139016) (lf 15570641060) (lf 15570641060)) (lf 134154714497220) (lf 17249018101) (lf 1008901984646184990))) (node (node (node (lf 872488965) (lf 1008923976489680950) (lf 872488965) (lf 872488965)) (node (lf 30239992635415) (lf 1044949469739221014) (lf 30239992635415) (lf 30239992635415)) (lf 7986815079) (lf 3309861)) (node (node (lf 711647915559436422) (lf 2056200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228309039) (lf 8560181070686570725444) (lf 4228309039) (lf 4228309039)) (lf 139104396091565) (lf 3424633)) (node (node (lf 99517413531813) (lf 15570526312) (lf 99517413531813) (lf 99517413531813)) (lf 57729796874249) (lf 139104933028021) (lf 900827140072210486)) (node (node (lf 11068532865973856059428) (lf 13959299080) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1745097) (lf 210015244697662) (lf 954862088323760168))) (node (node (node (lf 2617319431) (lf 1008923977160769600) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136309) (lf 8707745998485074772004) (lf 66524279136309) (lf 66524279136309)) (lf 16577781959) (lf 3375413)) (node (node (lf 14026940559) (lf 747682759824424974) (lf 14026940559) (lf 14026940559)) (node (lf 1581121) (lf 9076843033735778336848) (lf 1581121) (lf 1581121)) (lf 132507192058031) (lf 864780748316999696)) (node (node (lf 88859811120682653817520134) (lf 138004682096696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912724082829) (lf 69826975031351) (lf 1671363)) (node (node (lf 61026049810471) (lf 936857579513495560) (lf 61026049810471) (lf 61026049810471)) (lf 17114603743) (lf 141304358904001) (lf 1144037461929738280))) (node (node (node (lf 9740205152083120300036) (lf 1144031966787518550) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1548459) (lf 16375513144) (lf 1548459) (lf 1548459)) (lf 136904835915945) (lf 3178821)) (node (node (lf 1302683) (lf 138004279394326) (lf 1302683) (lf 1302683)) (lf 1613893) (lf 1657386792527921232) (lf 112161461657640)) (node (node (lf 57727112241189) (lf 1130538759688732742) (lf 57727112241189) (lf 57727112241189)) (lf 1513271052884049936) (lf 2039929) (lf 16913268931)) (node (node (lf 3557187603) (lf 91268860657676) (lf 3557187603) (lf 3557187603)) (lf 1925351) (lf 3260675) (lf 1144037462198173740)))) (node (node (node (node (lf 1335429) (lf 15033860148) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593222676) (lf 11006148628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15906709733) (lf 3277079)) (node (node (lf 918813498284261508) (lf 9372026971011221946454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499757) (lf 1044942872669356088) (lf 499757) (lf 499757)) (lf 13429734148749317144620) (lf 3228009)) (node (node (lf 352291) (lf 1130533259983028262) (lf 352291) (lf 352291)) (lf 8486466154191170060422) (lf 16577880275) (lf 123158389964846)) (node (node (lf 11745468587) (lf 91262015422472) (lf 11745468587) (lf 11745468587)) (lf 16577650899) (lf 2072827) (lf 123158993813534))) (node (node (node (lf 2483134469) (lf 1117015865104990262) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855654) (lf 11006312484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449927751) (lf 3260711)) (node (node (lf 783713206178758790) (lf 138001997414408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523341871) (lf 9076734940747651481668) (lf 8523341871) (lf 8523341871)) (lf 130307497500845) (lf 3219847)) (node (node (lf 125906229469349) (lf 15973179502) (lf 125906229469349) (lf 125906229469349)) (lf 14027399367) (lf 139104664330421) (lf 138550680248374)) (node (node (lf 95119232770189) (lf 2097160) (lf 95119232770189) (lf 95119232770189)) (lf 2040009) (lf 9445881521099734106334) (lf 1135007172930224168))) (node (node (node (lf 2617434119) (lf 1144037463540351040) (lf 2617434119) (lf 2617434119)) (node (lf 35737953542185) (lf 127554489745446) (lf 35737953542185) (lf 35737953542185)) (lf 66528037642313) (lf 3178809)) (node (node (lf 1543675923) (lf 1269780) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028284) (lf 1153055660595642472) (lf 175926223028284) (lf 175926223028284)) (lf 1144046262788374758) (lf 756694358199435294)) (node (node (lf 100616656707719) (lf 1130512371275055172) (lf 100616656707719) (lf 100616656707719)) (lf 130305886822541) (lf 140204444672231) (lf 1835043)) (node (node (lf 11142328850567594852366) (lf 1044949469739221000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1843423) (lf 141304224686273) (lf 1008906383632285740))) (node (node (node (lf 11476787339) (lf 14363033686) (lf 11476787339) (lf 11476787339)) (node (lf 1564843) (lf 114362363281476) (lf 1564843) (lf 1564843)) (lf 136904835899561) (lf 3342661)) (node (node (lf 1302559) (lf 17181925398) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 141303419363561) (lf 1144006675268616232)) (node (node (lf 31338833158153) (lf 140751448268880) (lf 31338833158153) (lf 31338833158153)) (lf 132505178579089) (lf 66528306077753) (lf 6715425569931664982032)) (node (node (lf 12148170899) (lf 127552744914956) (lf 12148170899) (lf 12148170899)) (lf 1990891) (lf 3482023) (lf 9150404811357684154414)))) (node (node (node (node (lf 1335431) (lf 138553498959924) (lf 1335431) (lf 1335431)) (node (lf 134153036538034) (lf 11140382742) (lf 134153036538034) (lf 134153036538034)) (lf 16443613413) (lf 3359007)) (node (node (lf 1171471) (lf 1144050659827368056) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1107994367903711288) (lf 12685058221) (lf 12685058221)) (lf 132507057873101) (lf 3244397)) (node (node (lf 1400995) (lf 1269816) (lf 1400995) (lf 1400995)) (lf 57729259987013) (lf 2007157) (lf 819754099167117364)) (node (node (lf 15772016811) (lf 127550328324104) (lf 15772016811) (lf 15772016811)) (lf 1108007568553951430) (lf 141304224719085) (lf 1080987066475347998))) (node (node (node (lf 4630814725) (lf 9372026953419035902006) (lf 4630814725) (lf 4630814725)) (node (lf 104465887019174) (lf 127554355527716) (lf 104465887019174) (lf 104465887019174)) (lf 6912794663) (lf 3375405)) (node (node (lf 44531361898505) (lf 138004682096648) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 9003074065242245660740) (lf 12953575583) (lf 12953575583)) (lf 8855504637150434525356) (lf 3408255)) (node (node (lf 8412526040113757855906) (lf 16510050422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 128107132035269) (lf 9150688575524852891828) (lf 123158390112320)) (node (node (lf 130304812884109) (lf 129749620293640) (lf 130304812884109) (lf 130304812884109)) (lf 2056415) (lf 9408965512754617893054) (lf 9371846801737359360040))) (node (node (node (lf 13355835527) (lf 123159531028552) (lf 13355835527) (lf 13355835527)) (node (lf 11511308765289750364200) (lf 140748628885542) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 108807751488355205487820840) (lf 3522875)) (node (node (lf 3556941829) (lf 138004279394324) (lf 3556941829) (lf 3556941829)) (lf 17248559293) (lf 1144046262788341934) (lf 819744752982736926)) (node (node (lf 6715398561535624495238) (lf 1130533261996294212) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1062962225558880396) (lf 140204310323383) (lf 16107462768)) (node (node (lf 855780147877691534) (lf 140753058463752) (lf 855780147877691534) (lf 855780147877691534)) (lf 843877) (lf 9482770506747171569856) (lf 116561924161580))) (node (node (node (lf 3020005387) (lf 16107962480) (lf 3020005387) (lf 3020005387)) (node (lf 1466523) (lf 134153707094086) (lf 1466523) (lf 1466523)) (lf 136904835670185) (lf 3260743)) (node (node (lf 1288063580368977934) (lf 16845668388) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 7822338331541218279556) (lf 132507057856721) (lf 112161730093100)) (node (node (lf 10920724715757726105608) (lf 1130537662727225452) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1080987069898621072) (lf 1693419988130267192) (lf 918844284810625040)) (node (node (lf 16308920467) (lf 17181016076) (lf 16308920467) (lf 16308920467)) (lf 1990819) (lf 3211529) (lf 13691633710)))) (node (node (node (node (lf 1597579) (lf 123158994010166) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 13959299094) (lf 1499191) (lf 1499191)) (lf 16443547813) (lf 3490079)) (node (node (lf 96216999387271) (lf 16844505096) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362592311) (lf 140753058463800) (lf 4362592311) (lf 4362592311)) (lf 130307900154029) (lf 3482023)) (node (node (lf 29140078338053) (lf 13288824902) (lf 29140078338053) (lf 29140078338053)) (lf 57729259986953) (lf 139104664576213) (lf 1116991674574110772)) (node (node (lf 59926403964965) (lf 891803990382395400) (lf 59926403964965) (lf 59926403964965)) (lf 1843415) (lf 1153060609606910140) (lf 1008900885805629480))) (node (node (node (lf 107763146522757) (lf 15033958464) (lf 107763146522757) (lf 107763146522757)) (node (lf 135252682399910) (lf 135250937036836) (lf 135252682399910) (lf 135252682399910)) (lf 15638257831) (lf 3359023)) (node (node (lf 1225023080250851336) (lf 738675560435449868) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 17114325175) (lf 9076843028238220197958) (lf 17114325175) (lf 17114325175)) (lf 13503584176538450182190) (lf 756694357259911184)) (node (node (lf 1368103) (lf 138001863180344) (lf 1368103) (lf 1368103)) (lf 15772262603) (lf 66528440377431) (lf 13423370312)) (node (node (lf 1062952877763674252) (lf 1044942872669356040) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1728667) (lf 141304359002305) (lf 1008923975550156840))) (node (node (node (lf 9740205138888510980100) (lf 1835212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 417835) (lf 13959299128) (lf 417835) (lf 417835)) (lf 108807751488355205353373736) (lf 3440961)) (node (node (lf 10256777031044682629126) (lf 1269782) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1614019) (lf 62129856946257) (lf 1144003926154002462)) (node (node (lf 8486322024707295297670) (lf 140754334285892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 184725470322760) (lf 9372063017957968232630) (lf 131956429316208)) (node (node (lf 1071961176664227982) (lf 78074720927756) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925349) (lf 3162371) (lf 1008923975818592300))) (node (node (node (lf 95117487743115) (lf 139654620758136) (lf 95117487743115) (lf 95117487743115)) (node (lf 2056347) (lf 130857453863016) (lf 2056347) (lf 2056347)) (lf 9150634525732254580904) (lf 3244369)) (node (node (lf 1581215) (lf 16845684774) (lf 1581215) (lf 1581215)) (lf 1630279) (lf 1153054011731837160) (lf 123156846370860)) (node (node (lf 127554691580068) (lf 1130538762775740532) (lf 127554691580068) (lf 127554691580068)) (lf 16309182611) (lf 141303956300009) (lf 138552693358608)) (node (node (lf 31339638579221) (lf 90169483231246) (lf 31339638579221) (lf 31339638579221)) (lf 7852597349) (lf 3326217) (lf 1008923975952810030))))))
set_option maxRecDepth 524288 in
private def p18797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1e16e83068cb315e45bc45ff8cb217fa2f4c6810bd1195634086788c6b1a7c31a46078d3e181a2f3c6b10bcd192e35a864a8ca71a8c33f45df8d5a177a1edc68907b5098632a82608bcf194c13040078bce001a2efc5df000d17a62f48006809b01345c2421d85c208725acc11316b12d462c98b508247101c0914b3181ce2cc2019c17100652c9e16f8b26964b10fc5924b1980aa2c62069c0e901a514562c985148333045c0cc45af8b2216ba2d9c5910b6516d62c885b482b704540ad4159822a05621a1c2e3068504f6089813c8277044c09d4137822604da09cc1130271055e08a815685ef0b7c17b42fd85be0bf2245c595091516762c7859c8b37163c2cd45998b1e1662187c2e1061d07e608c81f887030b941c04135822604d207dc0e701f516862c785a085f30b7c17c42f585be0bd204ac59101292c0616f8b0096830d2c17c41c184ea09bc11c4147885604345a08146837b06f413381c0972f110c50e4b95890e12ca5c3c419170d2b8615d8ae0971b11045c6425782d6095a5c9c16b0ada01945a0cb4108b52d862238b60972300b40314b8f821a051a5c6c5ad0ab52df6059806096f3105c5be46af8052018a175c2db08020baa34dc0570621152624385ad099d10d60b48047086a15ac2a446958d5e1a52328c049019e18be115838b0c5e2de2307c6b50ca209822fdc60f0d3617ea5c1c43d17052be6284855a8d4b103c24384e9096d18ce08a8af88a93019428385490d4a18ca5c5c29303710bee16f82fa8c1b1ab43064b8785be00ec5c34065821a01922f1c6af0bc601d40034b8987d60fb40114b7585ba08ac5b58b7916ea19e2196c2e1081e00ec1968b87869e0be25c1c41317052c6e170843b06662c6a5c2c42f06052dfe267854b8a960fe211ac233046a0a025a5c4e916fd1a9632c86a48d0f1abc34383da82bb04540ae4067887a0cb4209847e80cb10d45a5400180ca00040334b83865a11e25c0c2db05d52dfe24384d296fb14242cb853096f7065c1404b79821a10dc0a34b6585ba043421b8147060a087c1c4856084af08842b7820704ae2d925bbc009003210741c282fa96eb1a0431842eb805a0baa5b9c3fd08b52dc622d8303166e1a2a5b7c55d09960fe2582c05916092db6284841d07f1135e16f84d68cef08ac5b240df85ba0c1406f830d0ced2dae219838b06092da634885fd80c608fe34085fc847b08f4136823e8067042c0194b678a6207c429a4b65821a10ac027814686130b84184462f81c618bc186c69b0c1d087602b830c84330874132821896c71a0c0794af980b22be25b0c39506112d7e19b841308f12d762a88b2093e7044c01c81348a7727bc4f684e113e514d629d83e10a6918ee34f863a96b710a422d4b59884204f25abc06b01191af615d82368d530fdc011456386fe0f12091c10b005e068c091455f8abe0fa42b14665856a2bfa32bc6bd04c2199432b464d8d5219325aac06b011d2d4e075808e96a30dec28a4b4f80d6029a5a6c1170322008a59fc049167d2d2e11181469693005c1fc430385ba0c0a5a3c115088a0fe25a2c4d50be92d0e03086238c461abc2fb4b4189aa1a2a59fc2dd06060184338c6710d5a17d259ec18f03ad23664a4820311b1143e1fc85930a1e0f1259dc43908f51a9e15082ca8bdb17b43534b3985b60baa59bc6ad0ce12cd61e183528c9f042c091450b8b26142a315c2db08020c84175450b8a160f12019c203080600cc092425784ae18ac356864e966714bc2ce4b31879603ea04ac3cd058a16d2048c09100160252597c52b0a3e0fe2596c58f0a4a16822cfc58f0b3a167c284841707f12cae2fb85e5800e17942f14b298b22152c2d983b30a292c9e20982f4964b10540bd847c9647100c0914b21857e16c258ec44316392c7e2cb8356963b0cbc50e4b1b872a0c3a58cc06f03a6029258bc1f505012c560f682388b6f16442db4b13858e0422588c2df022600f40114b01884200f417c4a878d5e188a314c43d143917ae2f5862880e303ac0384a1f884a109c5434a178172011450b8a1e86170b841854a17808a011c0248041142e01140248b00943b0b841864a17943a0b8450b4b0f88862c3622581d8961702c40844b0585c22c12584caf111912c1e094802282bf16440af8445089216da50bca1d142e2c16225830c960704540af4b01865e287257fc18f03b90c4617083108f0b03fc3c24afd85260b62300c6a30c011a5e351869695f7163c2cf46698d5e19a257cc44b02b918e6358863895ef12ac1fc466d8cda1a043134af585262b9a2d8c5910b612bce33486af0d192bc607380eb014d2bbe0c781d895db10ec23c4483831e12bc09581ba890312041ee848287df0fa41f784ce87bf0f741ef84ce8d3b11042ae45ef8bde1a72575c24104ea0782574c11702320a02573c18f037d1a162c7829b09621682309c29f0d09182635886128be317c43044ae58cba1926358864895c70b8c17283c495c307b456fc18f052e0a0256ec5ad14d11a160f2823089af107417d44d58d5a18aa056c4d507ce135a055c0ab002602b2331c6bd059617ce2f986628bc3178434283da8c871a7c321463f8d6a18fa56dc0f515b3196c30bc6b50c2d2b5e07a86838d76187e341861e8d671ad435942d3859e0b4635986b50cb50966169825905a12b56245827b0789) (ReplayFast.packedGroup 6 0x247c21b831d167d0b9e2c5859c82df011c5918b1b11be0e2449b80cf189e08ac2fd80e28247233c452843f087a10ec47e8505123d042e23e805f89ea24ea001c3e300be246c01e88f5114a000c03ec16f122d000e134827b037e0f8c49588c100be246c01e88f50346229401281230c4a189c300823f0216249c173892301720c9c03e800300c10b9e49388f50246189c11f88a5066a0cc4203891f063e0b9a203c21d0c510cc649388f502462a1c346862109aa068c20388a5077209c42118331063e247c58e844b088e24bc47e8181126e16dc26e8047171e1e842a18456866323d417388a4821700f447a892b1182048c313823f119e2294012800f002213c4198810b123e10fc21d88fd0a0b24dc32888de89e30ce4460892b11ea068c467826904f606fc1e1827706aa2c9c1c28933043608243e5410b882623d449581230c4e08fc310840702160cc448f850509e22d7c356c58b1275141616e892b07860ee41df86ad125e0fe4242842f0a090cc6198862991be23240598c4e85cf2fcc091405f918224ac1f1840505ce2294012805f06260c9418c8629124d017e59c866f0bfe01e402f85e1808a237a173c3c305ce0d5c134827b037e22942f087d30fae0c9418c839d124e2c8c48f46298c52247a627c04500b93126208858908f12f5e5eb86268bc30e9c3eb45058a0a1782588c0b1014d1be61ca823a8def02bc46443e384d209ec0df83c301d203ac49588c107c623d40d186f706ae0b7c37d80228def23d40d186f687c72304495826904f606fc1e180e901d6044c58883e300460d5c48d816105c21014018891f0df201e46268b390cde22942ff8c48989b0c6445243e381d203ac1f14b4581d6039c0578af1038602c45a243e38272044c1f1802298970a8c16646f781d203ac37b86f90045312602480608cf30a6433c4c4782920612116c29f045a0b34622c64d0cbd310e0ca81dc98830b7c1718350987f128424a83f89573148429683f8955b0fa41ee853684b712941ab41ad82921af40c2827509de07620d4c1ad04b606a24e7caad139e0c6455c41df883e04f20edc1df04de076a61ec149047930ee0e081d898730b2c16885a6986f11240ac4c35852a2bea07bc2b10a8e03da619c05502ad299e15885a88caf298c2cb8a66841f0a2c08e8253041d16ae2a181e50cae169a07bc0dd0b561a0c07b46458c8a073a618c41b026d191630f8644985f097c1064c2d831606aa615c473030d30a62f483da984f15542ab8c25894612641fc4085854a169a03fc08500fd308e0c782c303b908d60c4823498432d0411e4c1f897a16a203fc07f004530760f68216983711445304c1988320bea60bc14f046d305609f822e8c37193430d4c13888a05625fec5430b4e2ff42b84c1183e6303e1be80d28d57059452745f38be61aaa606c5410b4d302e0dc841b027530262cb81ba980f05041174c05849a2982601c4a715f530062548089037d2b5e1588ad70b4d2ffe2238308911b150c2a3888c97fb17b435c4bfb8a8e169a5fcc5430b4d2fde21f81589433107c09b499f8292075a4c9c415026d263e50c899300a601444c749939432267c027899294330114023804914312ade2088413156d188e5e2862300012fd621b8144960701545814baf880600ac2fb85f5150e135433f8125175e0a2c0c58bf097e7189c11f8bdf97be018a5f8c42b008e2ebc5c781e5054e179c5f7c641039d2fb602b8b9697d713c423e4be987420c425a0c05516812f360588bcc97cf00e409c439188420e425f2c00902752f8e28681f897c300ec17b42fd884200f417e4b7d804e010c5be4bdf942e00021c8c03d05f50e361c8838d07891a8e19486a297bb2eac2fa4bdb88260cdc3514bd9804e0172351c03b0d4517e632985f8881708142054bd7847e01725eac40d16710cc621e8330979310c401380b31791102e205812497a710bc01380b9167d2f4619f848a979f07b411d4bcd87a60dda5e5c431008e02dc5e4c1c9168b01845a2814486630cc410e4bc78896056a338c3030ce2017a5e2c035040604925e1c04f04422e3a5e0c41f02752efe0f682bb04752ef61ee8a1c97770a5c5734bb981120d625dbc41502712ed60ae815b02762b8409c4bb3884204ea5d8c42102712ebe215816d02892eb62548500960707542228b02968307545a04af395e62e725d5cb3706052ea628e83f896eb0acc16c436180620d8233ec63b04c10d861b0867d0cf619a459b8b74974f138451d4ba583da084a5d1c1f516a12dc6214840116e12e8621c840f09d211ea5c6c40f08f5037e06780de8af7104421d857b08f515e6284857917192e7e1ff856f08b52e76018862a9737099411b4b99887615ec57c466b84ea08da22fc6530cd5117622f83d708b92e4e1e680fa970b0d040384aeb85762baa5bcc5e90c612dd659c83d706052dbe2c4838695e72bcc5b6c40108b12dae1ea8a4096cb11bc2c185890a2a0fe25a0c44502b52cce225830e964710f41874ad580a62d9235ac44116dd037e02880de8d6310ac5c9462f80a618ba0afc11502bd1ab62ca8ad48d470b7c5a04435844610d234fc2df16d91a260298b748d030b745b5467f82162c8a33cc58f16650496085812485d30b6c17442ed85b60bb2309c2430c25050e0868142860b0b741824145821a0512180c2dd0601)) (q (ReplayFast.packedGroup 6 0x126601d891b066210a459c8bab0ccd11fe1a6834f12a1100e012840288fb247c08a805508fa2cfa062c0c515e111f607480eb004a00b401182df1235100e016802b123623d41a781b501250be603085f5166e237c340893680030be448f80030082178c02f8927063e10a40008027167d0006214831f17ba000446242f985f2000c02c847d04e2015c13d81d70012017c49583bf08fe100c47e447f865200ba201c92f0806000c02085e3028a18c411f80610863249c192891a828b10c40a281c98392232223ec2710006015c13d805903ae010402f892b05f20efc13b892f123623f4464892711820c945e44277865209da1dfc487088613b426942f984e2000c02b827b00b2075c00b805f125623f446489271182237c491842b004e0c9c5e58b7d125e17dc2fa823f090e110c33484d50d222e7433b891b126e1a7c49983ff08b2136c26885ad127509de1a48b0080bf24ac02f807d914a0be4493405f82c2103c03e81130fae000c00c805f087609dc24384e916fe2e8213bc92f02c201f43eb88a5000609dc02c891f00be0efc21d840f0626160c23f43bf885e058403e87d7114a230401380030082178c338405f914a13d402f427791fa05a448b405f80fa05843eb800300122edc207801904ee017c23d42778226103c13b83bf0b1214541fc8499075e11f23ebc0390fad01f6452807d11e91fde3fb88b3114205ac45447f78fee250c0b689008fef05d40b4890a8faf106c0da81388fa70d345a947cb81d203ac1f883f300451e8622084d2824b1074092477784f609a4075808f012200e40dd474586320c0a39ec0b1167d1bde07480eb022a016401146e7881a00dc5a1864e800305d400042fd874e0bf2371c3ab073e0c2222fc45f16711aa6223830e8c530ff40b68458815f0154057462580b22f1a310c0e702110f8e2078017003209dc1df843907c5031e06380aa88fb103c23e45e3800623042f188c9016622922f1c04100ae0154452891f11fa237c21b810d05ba009c4678917019e05a45e185e30c5918062dc859c85cf0b9c23c4125866a04922fdc40f04d211f424083e70b12162c2ce84b2880f10bc59f42e784d20b9a201c02b004e22fa0cec439099d05be13d827101d6039c0578b0d043901762fb805c824b0e1417a410b890e2d1a019c91b124600be20c816e8007042c493800305f22292001c10b124e00bc198819d004a2304001827b04d200cc18988a5064a0c9c18f891b1246247c01e8349037223d417a83850c020494313823f080e0f9c25c84b709f21672019c10b124e00bc01288c1114a2f7c019891686631004201891b007a23d2019c5f7150e19a401280331236086e2008b38806700f447a8033119d067601780030832106c01f402f81d603a410d802305c2247c017810b124e000c0ce891b062e22940248401118200c459c866f0bfe0be407580e716fa018458888c885f305d448b421b800600bc0ce891b0216249c460827b04d2044c0dc821b064a229210dc927022623d408a88fd02ce060437286e100f21afc1b586e6834303a407583f50d51067620c833502df0d2417c402f8216249c460800304f603a413480eb124605bc0118113022a0f941f981b911ea23f401784030856059c198821b0bf61164346868b0d222a1c26a823f0c9e04940d0819d0c02306419588a5123e2f4c5be8bf08c030e144678209126517ee19388a48437000c085892701d603a40b7802307ca0fcc134827b022606e408a88fd085623d40b383311246048c13b84db096a24ec2cb89330bf60c4c18d844f05f6247c18788cf04360e6c104871e8bf7248c49384e1022623d408a88fd02ce230401788a5030202e402386bf00c2032c04b8bae8663248c46083c312360d4c1908af309b612da0b7c9230216249c1e182df05c2246c1a98321067a1cf2085c3c301d203ac085816f00460b7c198835312760f543a4433181d603a4085816f0046048c00184f705c2247c16f891b07e2103c13d826904e209dc19d85051892162c2c1859d126e245c25a81b9164a313447e823904461c9a0b7c10b0246000c207827b04d2044c1f981b902de13dc19d8505096a0b9e62482e682df09a413d81130372042c001840f11820f0c491816f06a61d120b7c11311ea00bc08a88fd04d209dc19c88cf05f60e14499821b04121bc403c816f0dc6058c48b416f822a23f40b083311149048e07480eb1711042e452816f02c2048c48d88c1000609ec13885fb12462cd405c832302160ccc48f804906c210e421f8601125e23f40ec88c903921fda1b0c40f06c2136c356847a82172294091891b000605bc2fd89230646230405c8b3502c2103c3bb80cb0216180613d827101d6039c21c843f03b202ba2fdc161081e13dc19d847d09eb245c21f816911f905be091891b118209ec138816f087210fc21e892f11fa076448f88a500a603ac073831917921bda278c31306660cec48f8bd3124505be091891b004a000c460816f09e20c4c199833b123e248c4528049017201842fb866905d105be467812312360094001840f118224bc27a88a50d5a141449180b906462f4c48f833308fe05bc0bd88fc8a0b103c27b833b08f113d601f81238006103c01e88f5114a01f419c812300be1ab423c44f1801e00442078277077e0f8e274848708f22d9423e433182de) (ReplayFast.packedGroup 6 0x1d541fc40f18396089c0784199850206641e246238aae188a352c1d90d4a07720ccc33f0682066234fc2a10d3d1a9602a815c8d470e74423469f853e1fb2340c1f1050119fe04c80f48c9f193c3fd4671812a0422327c0990f2118a603781988c4f0f3416285b68c4b13341fc46238aaa0fe22fec19317a117ee2658bd08bd706d410945e181ba03ca2d9c1ed0699153e26384fe8a97046c0d445498a9a154c1fc41cf839e18fc32d4515852e04cc282c18f0375131e26184c707f113d61558bfc818b161c062442b885618a2278c31716e113b61578c1e89a701243a244998052313a23fc2ab17f511f60298bf48863103c55b441785c22d82206c0510d01048e20d8122881300f45d8440380b22cca1f1c03d16b10f5e16184cd029a2bba1dfcc2f03490ee615885a686c30a642978216869b052435e433787760e1a198c28705910cb630b86b301e608942d342f9829a131c57742e78576267a138c3cd058a16ca0e4c2bd046d06d613a8265024e06ea0d0c4a9037d05be2588afa828f153c2a54145858a2e4a091c039036a04f2063c417021503162cb809387a2175202fc221028d0136292859c80870d24259400180022292020c4a9011d00ce02a80a4805f00645a440278296075a000c92b0002103c013892f087201342748479090e0ee413884cf0b06162c2d940279256009c026802f12460104021891f0066012402f80eb085e2f4c59f8303118202c43398b87011a19a448d81b517aa23d2013c02708062302026c02f124624ac0208043123e00cc000805f0672246c016804d08760314091404d8126000419c891b005a24ac0208043123e00cc02f827b04e2039c063804d028a232402a88fd086e05bc0ec873d015505be00b80191256103c02f8269090e13a42a483f90b3e142425a8933033606d420488f5167219b43274145805a00bc491892b0082010c48f80330092017c05b8061167e17dc1eb86691671013600080c70b06024c19c891b005a00bc49580410086247c019804900be09ec074827101d606843e5814500c217d426a8b3715aa23f408a802302de2324026892f0dd60c0427484d30712267c2b0416f8082017c021892b123e00cc017814502de24bc217847c82df03ac07381d5018602920a2c4f51245031e0008339123600b4017892312560104021891f0066017c49b8433018a13b459f40c5926e031405b88c900aa23f434488de818b012417c409380020ce448d802d005e248c49580410086247c0198049081e017c1e1827b04d2000c2f188c106a6006400b806109e217dc2fa892f0cd2135424384390d4a2ce41fc8361037210240bd8933122e23f42848065126d00be000833b12560004020802f123600b427b8043123e00cc024805f04f609c40738093069a000c2f180610bee17d43348b3707c62f5449788f5009a2c9446481d9018d024e495800109ee0f4c1b8402f866e00ba019c31306320c740194043818a0c4c021805705c2010437b88fd008e000402f892b07c624bc0a28631047e024c2f18bd91181024e18982e10dee03ac196891b0646248c27b834d0bf6024c0da817c818b010c02b88c904e20b8402086f704f6075c47e8047000210f402f892b02de23045e480c482df010c13882e100821bdc13d805703ae23f40238001087a24ac02f840300c617d426a8145018b2d2c497404385c2010437b88fd008e000421e805f125603a4075800300461f2c201832d0226246c47a804300c617dc3348bd48087103c1898323124613dc1a682e709650106000892b0012000c01d891b00820c64191891f124610f435685048083002400188cf007223d401d891b004a017c48b85e1008217f43134041881a2f12000c92b000201041898b87086101064938001125603ac24c804300820094016802b005211fc4698093018a06d451a40418002126402180411256246c49180c588321a8a020c0430002017c49580eb018a00240208923069a1f4c04980b1033606d419840c5818a010c24c816f00be24ac13d827111fa248c023842b077e2d140eb416f818a010c24c82e10002017c13d827103b223f4491892f008e145401c8181065e05bc0e487a28a2b24ac1a6805f01d203ac3e98023012602c4089819b06631b9c47a40c58932000402c8043018a2c7449140c580b20b8437b803904f609c406281dd030e1892062c0c51245010e0008043001200ec27a803900be23d448d8331119e188c48b44f581ce02c405b8b4f119113b605880b71611010e28a849905c2000402f892b0dee17ac276804309ea19fc03044f581d203ac02080470046044c4784043800214542f584ed09320b8437b805f0236060434f8061008619c2276c92b01d602c404684ed0cda13d2338c67100c11a7e495867f8bee19a427a467181d203ac02080470046231c06186be8bd7126417086f70a2a000402f80eb01262d4c0cd80b10bd619fc313823f00c2011c02180c3118d17ae49580eb012606d447a45158002100c49544998002017c49580eb123e012424c840300c217dc3348a8709da13d4049803b06622ce448d44f5869a0d3c491862b123513b602f892b033606d433f88f4880703ac2014499809224ac07580b109320094016808f069e246a24cc0b100be24ac0758499011e1f4c046834f1246066c0da891b0c5623d433785eb0cfd))) (q (q (ReplayFast.packedGroup 6 0xda402d80790fa907ae14c84a50b4214bc55b85c9054a22a40f5865b0cba18e414487bb104a152c0a0812d1496150c61b8a68803f21ec00f85270d0a217a1ecc299183906d625e8c1314c900be44185a70a86209200fc87b0b1e007c49b887b0532007c0f68213024e085c29685210b1e02c401740df89260f64248401f81be063c43d8299003e049c10c81bb0b2e12c45868a6a803f037c43d806d0b4602c445487a10c42063c14c858f094e14540dd8bbb022604c408482c115be07c410886850dd6023c00f84c681bf21ec14c806d0b46037c0938213036a176c14c8127042605bc40f81e30b4906d625381b48b4b169412588688b4b1fe412c865b054a0a2432586b310d2183c2a181c7838e169206fc87b00da037c40f86850a5e209206fc8a904b2196c3598617054a233c33f80de919f0a945fc880281bf22a412c865b0c961acc14c82a5119e037c109821903c614bc60388df8a86220a06fc11b1152096432d86b308fe198431a82a5119e05040bc817700b628445258633182630dc52e8a1f01be286a467cbf90f851e862ed8a6a892f125c5e8407580f2196c32e860f0c72078c03a473d824e06f2036c06d10f61e8433882990a4e1cf460e88328e7b149c33887e7038a1974143873c838b01e414c863903891e86036887b0ce21e82463c299042d23162a8823a8f43149c342886c8ce316e4314c527053216722fdc12f04310b6e25481bc83d70b3c0f582870fc507ae12c82cf04960a1c3e741e9831206920e9c0ab140103c604c8a0880df0264078406d919e01b40f6806f10f60d8444381ed053202c408482bb01ce072414081d3028901be03681ed0c52233c0f48361110e02c403781ed0532042415f80e7012a09c414084890f4101be05885db02120afc0f682990162039c0e48281028a01bc46341e980da07b446780b11132201415f82890542188457882cf052e196c14086170c7e062456a418395c6167a036c8c5119e18a4036899f14d60096462802480eb237c0d2402584b2197432d85dd0532176c16180b10c420a241138109004a01d41b08281104a062414f81450c1e074c3384075879a2b8c14c82c315d209d40f8891b00ea126c57b407584ea0a642d085fb0422060a012c3cd15c60964144865b05320b0c5748af306c20a0410b8213104a06240cb85170a5a102409c829f1572195c52d80250072183c21184cd05b610144f489a1022207a40f58a6500ea285c2428c2895e70a64161827503e2246c35284cb07f22ae425585a092370b0c26681d90892189a113c6390532218c11387d883070a641618ae9079a2b8c55c84cd029a189c21d8182914318e414c87e11102089e03c82268f9305bc42f415f893a12b41fc406d8c52267c467806d15e619e453588250496220a036c5dd0d3e0a24167865d0c72152c450869f05120b3c33085ef0cb61774036812d04961f22096c7e3031604b4441406d8bba176c0588109079a0b14599815f00da1f263e7818b025a20922a5c2990f9201e43fe82278a5e07162d08219091a152a036c29900d904b658d860e80db05f45258917016204b411389e9011a2d5c0368a010502071448d422794962cd44d080b909ca12ec50d822711652cd62268184966720043f0818b0c1e2c6c44048a18d3e0a24167865b0bba0a642ed80b1115204245888a4b1646228403c89e9166614bc10c87d70b412cce3fe814110492c8e3d2879f0316183c3de8b1b83c60d82588c2c5079a057a4cfc629133e0a5c579867902de218a586c8690496207a579c83112562252543c5970431267e2ee885f0d0a14bc43846719496089c50d4629919e02c44cf81ed15e618a449b86711132225c3f38299156e01e4048834d0f8e09544f448cf8b22163c44c462995e6267c0f688cf150e163c14c8361110e02c408482bf01ce02541408145098218a2543c8cf133e07b41448af0919f2bcc4cf81ed01620a5c467858f094e166c54385210a5a00ba467c297133e07b405888cf11312bce4cf81ed15e621ea584c149039124de058893695e70d842dd888695e3226440287e50542062c167865b0c2e18fc56ac8d30f3607240a2813f012e072a017c10901ce072415e8281047611240c9802f02b519c60588670956f129457d499f956e267c41888330b7619e44124ab7912e22542dd867911052a7629785a0933f092c4cf8a6a950f049c14b84a70bd5267e43e85bb10f5254625d853d0c4d250e0d2811b043124ee2648094926f188457049338b2a064c14040f18c2e18fc078860e925f0e74445492b849629aa491c64303a122964528800923f03741648ad901e5246e0f1860e838f097c0e3822e921703a40f78ade8f97028c3e549018262086247eca591452088454e48f1940230cc52548df8236084a469c099055a03d2467c109057e164407381c9050205140c888c780aa02a2462c8790496208a460c097028922a646088a90f85230612a8249105d22fe1b48bac9167299452581c70c1d1bae28a86ea9153092c3d64671899219c2452c0990f2d22863e487d30f9d057e0af80550289211e0c482808fa705041248a4a8f97028401147458d4a09d413382168e7b0a7c16747018dfe1c041fc46f786ae0cd41aa46eb831e0a5c57781dd177606ec08a806b00aa1ddc0938131176a2b7c1f581ef00451b9e09981ba8d5b) (ReplayFast.packedGroup 6 0x7c136828f00f2062c3b4821703c6168424681ab0c761884150826084db096c3af401f803e096e03782990d061fec13685bf04b60a3c03c818b0ed2085c0f181ed0d56183a12dc26d04b61fec00c87e100de16fc3f386450f09190e35983b884b701bc14c85cf0cf2190a037c25b00dd1dae15282ce838f0a9c359864b038e183a037c06f109918860f181ed0c1e0a9c40d406f900a0a4434180ff0f360ab4310828f0316085c3b581ed00de20c23b5c0790ed30a3c31b894284db0a44341826c803f007c3f9475f8032007c3e846838a2a03fc34146ab854e0abc419468390f618843fd86830f2216fc0c5829101321a3c31b828f00f206ac34bc48d15f51a3e156861701e91a0e3fd852f05221a0c3c988810c8a221a341c5cf0c872adc431462180321f6a30ecb2b00c517ae09f817c8b6f0ab4157879c894713142d844978982125a249c0b913150fc603c89de87d710e42db43c3851200be166865b0d6600bc443421195de05ce21c817e80fb01f451b86ab135101f603e816d02e628b20c1c6970d1d04ce13a82110375049e2c78271012a0f3422081828033145443d8127003104c626e8a60824f0a5c09882d9024e2a1c09382970bd504c609383c281d726bc5298165148101f64cc8167133900ce1f583f1099d00663dd887b0066063c14b82b505b2173c2e5858f003207b45708001091a06ec08981330946124c0a980eb0ec61d7c2288926803321ec019818f052e0ad416c813101fe16fc2e785cb0b1e02c403e861d03e21884321844502ba004c00c8a0302162eec0dd808f04221a12321ca050cca025c34188790c861b9e56b86a58a86208a341c823049a21e2098c297026230244804621831e10fc31086a48c3b063c577861d0c4228140e288970c87306c4494621852e2cec5d086e68c3b18740e28799049a1e2a30ec897049a20ca03ec18f052e0a04000848d037604cc251849300f9128e5778b3b0fed00ce07f887b006616fc14b82b905b1124e21f87a082b710fc23d403390f60a5c01986db0dba1e1c3ce8783149e1e5c25e815b0f1607b415982d90b961e6422884911402248c10b415b8f061e1c10f814102b6292c12687990a4e1a143c7415b82b2304c21f89ab14ca05d453f40338926188401987a50f8e19143e040338926188443d8297114a172c16a868303da00cc40387690ed6225c449809908a21244500815b1246015410a84a3119d00ce0f6887b0b1e0a5c05882b1092204fc52d80990cfe00cc30e82810c862c644234a5b822a07b438788011006114450089230d0a1fe2491c52d052e2ae423d8927126522960b782d90566207a310c87b052e173c33c82d905662092249c87b043e124c310854b8b9e129c61a4493843e124c09f8159186610fc4914493843e21ec5278a5b15aa124c126854314d22b5c452845114c210ec2a5855c95ab201c3ea889689270aa444888030282124a52dc87b052e149c2e5826d85b209b410b4a4f852e173c6014a1f8976299a50bc54315450f0e14b83c2941320bc2a08826940b1e5c3c5879908a230124e3c317138d280e0048013052e04cc0dd81b9095e023a0e2c2b10389010602081b89403112411d4989949e05d44ce48cb9312277c05c8a02908f232c42381ca8f4311ec14b87a0919f26244678a00933f229c48c81751251248e3278922926f26244c280b5134d248e4c488f1119f05d450248c988ca0fe2450c91911fe05a445345b7887616da416c22b143520762a18ad68fab05041268a4a8f4304cc20882148dd725344ba817511791a0e34187ec87030e041e246bd856211fc06e8b628d0720b43c588330c8b0ab411346218f4a1f043d687830f8e0a9c11345a5855e30322a5c3e108f501c603883b501f5145612d883e894704cc23d4493813219fc25e89230c3903ae0588ae1121603ac00085e3004612340458776806703ac01988c8892307b411b41c5831e075c57780970976071407a43c384da084a1c9c1bb0502164c612438f8b260fe212dc2c7003d089e25e867f038b1a0c533419992660fe42a48151047104e62a88270825b20b440e844f105d01d6251851480db15642db4025897a191200fc01f10f601b4152802505120662012c01f051201b4152887b025a0b3c09c82990b1e168c058802503da0aec10b85270a4214b42ed8afb0c42126c140818900ea1c040aa86bc804b007c144806d054a21ec167865d004a149c0e287da804b01b400f8289025a21ec15282cf0cb61acc09c858f004a19e401741eb80f21f6a09cc289054a0b3c32e88a1054a0b3c32e86390cb61acc276854a825b007c036887b025a04e414482a503330b3c113865c82730a2414c82a5156e12942d085c90a5e0b3c32d86b3005e07b4152834d053207b41678213057612942d0852d0b1e04e4204803904b60f0c140818900ea1f6a096c01f051221ec03682a5059e1974113801f051201b415282cf10f60a6455b84a50b421724297852103d604b40f6865d0c72196c30b82990b1e168c2a5867f0f26072415e81510476156c1c7839301ce0662096c299094a16842978517156e172414482a5059e197c2f6865d0c72196c412854b025a092c2a1857283d7007c144887b00da07ac0f682a5059e196c32e8639053212942d0852d156e1724591854b042604b409c840904aa00e41ac89a113d2)) (q (ReplayFast.packedGroup 6 0xbb21dcc5530559077e155824703ca0ee456b85ab0d72025c0c4864d182a075a0d5c48d035506760ce87ba8357145c2d0419d816221ec01281ab033a024407f80790b9600644f481df101a21a4123881e83bf27a42df81df0f12187c40c41df8292279c10f81c313c6035c103820313ea27942cb83e313e227ac2028985008e050c316866905d9067600c880f01fe01e42e58019016206740ef882306f3091c43c41df81fe02c415a801900f2067414785cb0b7e208c43c87f70c6e191c438887d13d2172c2df8543055616ac53483bf0abe165c1bc419d8b7e173c0a4861113d2278c10182070c7627944fa8341067e077c00480a7030a06740ed463b8406081c4f289f507c62c7a308c1490d5a0b9c2f8c5f116ad06ae012887b052a262a012c7db035602c401281088a4712ac291859880db0afc03642ad95f6167424d84ab17510096058887b052a00942e78ab701221a0c0d580b10c9e02ac4ef402580f20a3c43d829503560064308878910261fa404c818b004a20642df868f0d2e18dc6164025855a0092308c6110ff50efe14a85a10a2e0efc0cf86568c2b10f41fc46118356184415687908c23193c0c581cb0c3203d43c841ab83561f6a0e8c51703a117c601c817c835706ac3fd452584ca08ea0d5c0190356203a0ffc5250b3106ae0d580ff10f607fc2dd8095097620fc15088c10316072c5f741ff81fe1e140ff818b0bd7072c32e850a83ff03fc41f41ab8a6619f407f887b03561fcc2f58079016207fa2f5c2510486200c3f6847d8b7204e20e5c07908f906ae0c58079051e19f407f80b103960a843d8884903fe051404b81ab01da210c10181a50c7a17c405e835d074e20ea0d5c18b00f20a3c30886150c7e181c31d80bd034a06ac26f811b0bd607320ffc9e9028a2d5c03581fd801202a20e5c18b00f20a3c05881cb03fa01e414781ff01d9072e0c5828f13d211f4320865d059e1ec40a2809716ae072c01c85ea8cfb03fc00c867d1016204c40c87e9051e13b615082cf0cb61acc276467d81fe1fec03c828b03161e1423e86b70cba0b3c42484ed109d07fe10181ff0cfa06923c2c2a10ebf0abc42746bb8a122ab42ae46ab8d561fb4155880688fb0a3c30486390bce03b4100c2010349014e0298b7908f9187e15d81490ebe187c35d83b914ce14f425d8c3a8ebf24dc04b87458d5a0b9a380c0b116251b9e1238a6a8d5b09d41a6464384a2090c417462983e61f2a312c1f306990df6150833086f70df41bd81f883fb184430a860f0c76097c0fe81a48c3707cc1404603831e2b9c0dd85fb8072105409d45e18116020c608802284bb09740d245b393ee27cc52041d1823608320e6c1d104ba073229dc2a90bc108c61d48870807b00f45d940dd81ba08c430d80f28a730b24572820c8a670064407452d882214ca290c5211012093c40d4521848a09244054515875214e227ac1bf037600e45e044b7803a003c04743758b7624ea1b0c32d141220ca196c2b1112e151444542b18a86151c44442618c86196a114c9f9136602cc50541a7850e069a0f5c1d7090e04be0a684ce825b132c31240198032145200fc1d703ba00cc5a34019803e0ad443d8299003216fc16c4019803e04b42d9887d003e21ec14c812d056a249c07f82d90b9607ac2cb85fb0b1e12340008ae90032126c097827503e21ab40a681d908720612097c87b06c221c200cc019096e21ec14c848d000202c400c8091003e04bc13a8683090e07740ec8375012e08640bd82290a761e5a114c6e710f104be3d08215025e12da0f5c87b032b1e4c438412d825a065400f82b510f60a640f682170b2e0b620d4c2b101e5065600c801f10f60a6415a812d032a07b40d485a10a4214b424885e302aa1e8403c87008353006443d8299025a06540f683610c52249c2d0852d13d21d144c2419583da0982096c87d135618a400c892701fe007c15a887b032a165c0f5801910f602c400f8785091a27d44f48603051e13d4255832d074e0864240811b13de06a4096856f0c6e08a43cc432d865a1d164a187bc89eb006400f8219083612dc1f384870e8906563148019124e21ec14c85a10a2e06543af89ed00f21f843e784f50f3d27b603c8602832b21ec14c801901fe007c15a89ed032a27a24f6c87b0532168429687930032249c07f801f056a1ef40ca8985128705a40ba89e702b627ba0cac0b1032a00241308275169e1da23c9c29915390cb619689430182025c1ad86208c071f3c3cf824d0fc513d622884f4865b180c3c9882505620cb24d5c87b0532007c4c5c2b505b1250e05d86030c2e1e4c49bc2b101e918a643d85cb0c51249e00f82b510f60a642e782d8866f0cdc1ab492390ee0d7442a4901853e0b22467c4bb012e076a465c5d914d5229633185a89127045c08a81d8908f07740ec8055169d1fde43e882304521e423d0c59516f508a63598a1f0552185c35980f50452025c307818903b91e163c2819484530aac1dc822901e51a062c986808f0b00e410c47698ed207720cacb57011a004c0ca8c430ed3075c222815c8ebf01e43f1468380f21f62310c937119602cc05b89ec86f30de41c38399170d142e14382ce857b072c09f823684db085c12d850b0a61098612d8be70425096e109841f042d01be15e8c16804b0264012867e803f01bc14c868304b6) (q (ReplayFast.packedGroup 6 0xa04574802715ce06e4253849d0252053c0688aff025e075a068c01901ce0b040c7858f0502008424e84b115d202843e5834301a20cb20a7c2c1031e052417381f315de00cc3e5402781ce0b042c78ae9031e0a0400c80b103ee00840a785c9004d053e00c82c1031e02c40fb822715fe075c0a6814f093a133a0a7c18f0582039c2c78281029e161c2d04227816207dc07382c1031e163c1408019044e2bbc1f781f9001a2d540b786850b0a0612113c0a10032039c160818f0b1e0a040108ae9016205341dc85050962127425683f90686144c19641f781ce0b042c78ae9031e0a040a482e703e62bbc0ce8b550f9605bc2e480328243009400280e50582039c0c7876702422b9c0dc8113025207dc17c8473184a164c0a882810f9614442868aff09d616320fbc025000a063c57382c103ee07ae0f58afe83ef0094002818f03722b9c00c885f031e039c160811302521f2c0a885d9025606b424f8aef03ee0fe2090c025000a039409087670162089c1168537822612dc2548504845b063c09082c101ce0064013853715fe075c275814b0a0a04ac09484c702a2008c041822c8a6f0b04073818f016202840518c2b025604a41dc80230a2b2bbc0a884c68773028c05082c101ce063c0958129011e008c0a881ac804f11cc16082f901ce063c0588026844f001416080e70bb20d3c3b38226869f24f4574422790be176400282c1004a063c00c8483044e2bfc0eb83ef02160534282817b03bf03ec1e5856503bd089e0028025031e022c24182c101ce1f2c0a881ad044d0cb607c83c4844f0014160802515de028c2ec801903ee17641d180b1062215940ef847706ee248c4e98a1314b22b3455e8651145107de233844103bf14542c641cb8582039c3d08281099e24542208443130625ac31788ee835b063c0a681d507f2127c5e841518b2607dc14041218582063c0a48aef0eaa054457381b9090e044c095812082a3063c17380a301420b040a48aef01ce02c40ce8b5509060d3c01983ef033205420cec12902f906661f683f3099d054601181f3033100861fa802103f1053e0b785050b3604a45f1801b011d009e0138c2502460e4c288850d0b19009e23980270582039c0c7850509fe04ac09484c7011e164c00d828117c614442c640278582039c0c7848309522b9c2a7808b0106164c14081f70f96009c01141218a9230f2072c005004a03fc0908293056a0064072887b101e0a340a7878f10d202ec40f414f851a12c434285050a2e046c0a78823017621e20a7c28d0f161e6415581e5048e150c10686470d66169a072c1210032187c3c782931316187c15a814915de1e6c2e786dd0db6120c258868507de14dc1ce80e482430ad414981cb10f503be30f8790803f14345f1801f001a2d52002c00510f9039615980e4800b00143fd40e581ca038611e823b029e09d407040e59732156c0a8818481c317840df400590f6001401280190b6e039433f86170cb603bc070828d0cfe185c32d81de81df152c2db822710ed039600280b10212009443d854b000a1e5c25e80b10c9e02ac0568a0681c3202c06fc289059d001607f8025003208c400286ab10f60a6c06f88331032213c090828903ca0b2432e886d09621a1428b8203023606ec0c485e681bf006441f880f0d561fec14282cf0cb60a1443c8251104607940d64005846203fc00c80050fd2201c40187f305120674152865b0d6630343ff839d0ff9001611880ff065a175c2ed8785107e21f40128019101e129c26d8285059e196c359821f01de066c43c82510b4a298c50d80df0d261834072800501c10cb601282dd90f60a6c3e4428f84a22252116c3a910c5080e0f282430a71060e0c1848e82ff044c08a817e83bf1dac41f41cb8b960b620e3c1f3047506b62a181c6804b00943ed419d854a094416640bd894a166205dc54303bd00963dd819d01620094084404f8486092c40a4025835a013c012887b00320ee40e583750b72203c321807904060a3c12c865d0c1203b406a80d710460a7c0f285eb021e06340a28097017a02ec49183130ea6187402380450459014e16e805283970ee40d6828f004a00641df82cf0cb61acc11881cb1012206440a85430109072e14783bf059e197432d864b0d660b040e5818904be165c321832c87870944417432d877e0f0c19685528b2f04fc0ec84bb0b5221f2196c22f073a0cb22a9c3bf106620bc606839d104d0efe14f82a5106509762d68c3c835b06740588109009e009412e82bb03590976012887b07720efc23e855284070a3c30286070c1218e433080ed059e0964101825c8aa701e400c880f10f2094412c86610c0e21c40a28097017a0e9c49143bf851e21f415282cf0cb61acc042853d18790ee60ce883e809f1eec0ce8b0b009e01e40ce823107720efc2a982710a7a00642cb892b1029165e14f80b103ca090c19889e90cb6192c117813f0be205122a9c019101220bc1288a6a877f0064405881b0dce212a1dcc19d10f221f441f828f0ed6196c35986a50109013e027885e869f11cc0c2414384a221e2090c84f04a2225a027c19d01620424012819d029201e443d80190eaa203c02781c9187a046413283b910f2047e128883e809f203c0a481c3043e27ec52b81c9144209940278afb0286048c1a7862d148a2a4c3348121023e) (ReplayFast.packedGroup 6 0xa02037c7bb01f202c40848019101e03e4094802501520a6c141826304ca001400c80e10b8201bc588804f024e1a7c402883102620794166865b0a7a0392037c06f039208ec08a8767184e21ac091812b037a178444240e181f204a401280a9053600142ee812f162204e4070814d026220c20a6c29b0b02177209cc29b109904be1318265118904a601280a90536006440b8025000a03e4054883f053604bc09c815081a704ac0c340a981f202c4054810881a311b446440a9824e001401280190152203c3fc886b05120a8406985b9059e196c431886904a20344588881f03ca0534072cadd11650346128828905420b3c3a4865f0bda196c31f812901a1034e072886a815314cc00281270512009400c80a916221a7c0b980d3100905ce0b9812701521a7c0028b110512009400c819d01a70f34073859115c61a1428b82c515d206141f5817d0236080c4128b2f067e034c499419d85121a7c1678b1101c2196c41881e5116616b40984173804a05bc09380a9025f29ac070c243106102a607380050b220b145748127004a05cc054870f025e03843fe412f900a02a60738591058a2ba41e6828905420b3c32d863f015212c4342847d0b76145c57180e101a2220444185ad02460944208812e81530a2415082cf0cb618fc16280e70b22051406880970aa216b4054828f116608d43074173824e0014012813902de05461478a6a829f106c2594131949620b4534412f8cae04c453240e18d0a12c40b7852b02460382094c2c50b22039c574812f025216820a6c54502970e74432412f893a12b431141298a2e04a2068c145012e0342072c2c50b22039c57480e515f502a612f81e30579006e00d8015015104a629e8572824f03e441f41238b5a17f431140d18c4e034411e40fb81f60a02090c4830359009e12e802681f700840c7891b012a09c4265851107f207e4241812b0036003404781b881f3001415c802510f616fc57e40e5893a049a069c37b0789034609f84bb0399001643e80050f75033614d84b109ea1a12038c4a709ea166a002c0e5000a2c2a027c0711016013c404407180e2013c1e140719096091c40d403383ca0832013c14905762bba00fc2a5114900160028025031e009c00f829b04ca0b040728019019a044c0d9812b025201c42eb80d10eaa00cc173812110610346577817b09fd01c6012801f019a06c40948113000a063c13282c101a2075c0a5875500e203ec01183b301a503460138473030a0014012801f04ca0a6c01380cd022604a423981b1025606cc05881d50a021d9c3e580d3181e0ebc1dd837305f60d5a066c005004a009c00f829b01ca03442eb80cd037a061c27b89af13ee02e453e40cd8032099414d834d0bae0b0417c826b036e20c4066812101f205f2019c033098d04862eb82c11662157c1588aa3009e213207cc11501ce02c40ea818701f2140c23a846d06e606b404583470ac61f2a068cc2b004d00ce3e5837f01a5009e00280e5004a007c132829b004e0d344118019006503361fa87370ec615740278a168067232c1bc880e804f001401280e5003e0a6c13282c1031e009c095834d019a2bfc0eb814d02f60fbc01940cd800a0094072801f05360994013834d1062033441185d90162061423b8377124623f2066c1b3053600640ea817b0bb2232c4078a8515022a2412184dd1091009e01280e5003e0a6c2ec80268067176400c81de804f02c40c3847706ee248c53e401f800a0b0407380e5004a063c013801f15ce06e4089812b025200cc17c84a70bae04843b38c25025e054428887cb029d028e1588a0880670094002801f15ce00cc258885e80670094002818f003e2b9c16081eb004a001407280270bb6063c00f81b90252044c019876702560b0407387cb02a2028c57786b501a1028e0958113035a217a00fc0050582039c012818f003202c4051858f05022ba400f84a70a0a2bec0958129019a00840918aff098e14342d04123825204ac16080e7031e072a066c4a70582063c0a482e703e62bbc5aa87cb09e6310200fc005004a063c051802701ca00642ed816f15f612742568123019a039c160858f050202c400f859c819b0b040a48aef02e6133a051c027000a0b040728025031e02c42eb80a305f214dc0908767033a2bfc0eb84c303ee04ac5a380cd025d07de16081210ece0be4073818f0a0a0e4c61280cd9062144459880cc833b02c429b87670582039c0c7819d025604a40e5c3b90a2a1f2a0cec0b10a6e04843b3818f05820be407385050726309425485130a222d54418819d030e11d458280f9072e0332090c18f05820be41738755024204ac0948629025d048616082f901ce063c282839303ea3092051c0e5004e00141608025031e028c28281eb0a0a1d9c07382c10bae0d3c0c7885f0906022c24f87cb02a206b410883f88147009400280e5004e175c07382c1069e028c3b3812b02422bfc1f786b5029f03ec1e580cd104504be16080e70f420e3c1404121804a04a400280e5004e02c42eb80e705820d3c0518767031e0ee43e58aef02a21a74068c00505820094577812b01ca175c4118185087211e41d080cd85622a2a051c2c102922bbc1ef80330252022c5ca850480670b040a48aef0066063c17380a30142053c01180cd0395009e00282c101ce00940c781210b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x16458e404385c20bfc0328595078209fc1db8113123a1024210803d066e0e440cd822d004a07ec21184430306010c4be838512f6141c28d86a109aa19dc4754043866e108c210827708ae088c26d804284ef0194204819b0d1a1a2c34a84d504ee121426e848e84ef24941db82e1022616541e0827f0842009413b8a830cee23a20c1c37b1222121426e818304450ee61eb82ff062616441fe83b912a603161878957018a257a1dcc391070a0ee21ebc393064a229a1c9c397072622d21cbc113082a0e5a1c9c31307032514032827304f2239c0bd890d046e08840b4858f00ca1eba0bdc6330df2100a032c06502f60c4c58283f482f70e4c49083d7114e01940bd81610226112c116841b083e24a42028380886b01141b94381923224d4470856f008a0e0422e4405925a16542c884db09ba133c49843d7923a0e4c032811307ad0fd61c9892087d700b431543d788420f5a1f4c41b12590f5e490822d8b2a164c170822c879b133c27988bc8727229c032817b125201940b085950b2610a418f83cd05be108419b8b47089224641eb8b9f07d215b41c9897e87d32dcc22e84db07d2010e2ca858f125a010c49243e989c224c21ebc065079a0cdc224831f0d162cdc49c840d11c10f3648e804902c20dcc2fb866907750f2e2c985910892156a1e1c447072a156a1ddc401064a2e021dcc3fd07fe25dc4b6827712c90ece2ca827d04e616442218bed03ae13621cbc5950b260b8430a43938842164c2c783850a62161c4c1438f8b1e16442b3809287031a4411f837286ff08d41c8437b921224144838277121d011e02386b086e70c945c8405f808e0b842ca85930b22044c19b83f907f6107c1bd837f06e623b44bf856f00bd0dfe2c9859106fd0dee2c9859106f60dfe1b9897286f7164c2c8832512b60dce1ca856485db0c7c192894e84470ff426e845680cb09e4139823702c20edc1de818506e6088c211846708ca10e421e839700ca0dfc4c14065931e09cc13c82371232248413e827303b2164403288dd122208941c5837b105612f4414406580ca18c432a82ed11c10dee3f787eb0a821fc21bcc96b0457257c18c88bc8447044c13c8273046e061420a83730b2a164c1db83bd066e0fe41708397045616242c5847706f20e3c1c0896b04460c64472893f12b20e2c21a42239156227c111838b0e5508ae0c283b7077a0b841cb827904e608dc1bd8379071e08ac1c0c8bb12ce0c644ad422b8b220e04111822b11c50e3e4518907063224121bdc2e104f209cc11b8161062611d41bd837f122a0edc1de82e1072e16444c1822307031ccc39585410e590dfe2c7859107aa17521bdc90311c62504344894a86f30edc1de82e1072e09e413982370b221c9c3a087430a8e252c489822111d90dce2c985910876160c2ae4367929a15b44c1434f888624c21a3c58112e90d0e22084d8866f16542c9811305be10841fc432d92c6255418c88b4861f10041ff8958860f101422f836685db01441c5830685bb00b40ba842916d22db201bc037081619b417642cf852a166a126c451049a15da0ffc4a503fd0af625285bb0b310ac614a85cf156d01362e5804c855f0b0c2d842ab887a0c22153c2a5187107fe2e481fe851f0a14128816e84f7126c5e84227895614ac2d0415d844e0c9418f8a6c826f05640ab83dd17c904d609a813700120f740ae40c589f20312134c27b0002123413481be85070aac2d5426d84c608ea12ec9a702ca29320fec41303f908d61c28216845b112c1fc422794e20c6453a42119352268c18b89a48397072c1c3420d87ba0c3a0fbc11303ed080e253879283fb00ec17d41f7822e06ea0f9c04909e107c6246800083df10745b341eb88260bea0f1cad90a1504ce14b813283bf09b40f7827903e20e020e6c2891895070608981c083972c0410c4087810e008a0e4c3e507e612e20e0c11502f906de20c82f483670a8c56d41b1884a11620d6c1ad1312292a0d6c1ad135205ac4d041ad82da05a4530419d87d20f742984173854e301a0b7c2a50cc630320afc2a505461e720a8c9f306b105360f280208273054c11e413182920704173412f8a421eb43d482430f6104ae5e0813b0836166a07cca4b01f228ba005c00b03f904a60058009014d04861278253109503e60b289a081cb279c4c2816d13dd037615480dc81c314a410b400585ba001205dc28d01750286157867e800b0064002880e80df286461889f307c60cda002c06f003200143ed811d00f216ca026c295009901be0b08004804f0a1414387cc804b111c287402183160a2c2f3400d853605ba002c7bb01f202c408480e500de009400280f902520b0c00c8027009e20fc144800d06ea132440b88310c4e2bbc29e813f0245003600c80b1004e16440c782c301ce008409480e10bba0a6c140800d0256217a006c0e7031e1644161829b05020f5c3138c2315de1444050812103f20034047815f15cd04ae14d86850906143409641298b72049e1d488848247079414f8901188a08ba072c0f90162039408440fb95b22402072c025000a01bc2c882c301ce038404a84cb04e203ec58480e504ca1d9c0b7874881f702c400c8025000a01bc2c882c301ce038407d829b10f503ee07382c3031e164407d40e58292188c095817c81c32ba414d876480431d9c01080a98536) (ReplayFast.packedGroup 6 0x65c13d410b831e2bfc0eb8ae7021606e2104c44115f6121c104403d807a0ab2096c03d025908fe01e87ca846b00f43114147807a051a063c03d018d08b601e84c6845700f461f4223807a2ae203fc03d00fd086e01e8b4c842f00f45a34211807a2cba104c03d0b3d05c601e83f8804700f4011416b8baa00120b3c16b02ce23e20b5c01102e205ac479416782e2059c48140d1807a070406841f38b0a14b2043c011010e23e447d82071199021e46c820504122342035c03d037e06ec0358b06810300f40408086821700f420d810a83bf20f4436880d10ca0a3c434403d807a1d520ecc25504b106c600685870d0900f61d5803d0e7d06862e48ab68337176c0064183878e16ba01ac289006905ee2e5800c82db0ad4577415d8d662fe2023c31b008d053e12e8a34822304744f2410f8186000a086c10d021e2b442b58a9e821f15a42b78aa2821b2a84569856d159d03ee008827d04d606ea06fc2a301bd0386121828501f614ea06ec31f1379031614d8c028127129c28240658be615da031c5db0009017e0f282470a8a037202cc2b5167900f602c82e105c60b9401e83d5079e0c544b4896b0789016616f83d5079e257c4ae8ae280a30c944e34047864e26ea021c10f0222179a01ec3d307aa0f3c4b7897115c500d615282cc806305741084025804a1f0c448845310b5009601287c1089e1eca012c45108aa2162008c031075e0044018802500ca00f41e0827f04d60edc2c7803505de077a01ac01105fa00c6135801107220e14032810d0079009600883a1073a0e42008c047002201642258be91609004648e8011004a010c4538047072e24a427183eb0cd21a3401a4025923a011c1cb8929114e00b4023801106b6068402184010c5619bc33485ff0d1a017c0188051004a136c0d8403180be00c4453405f808e0e5c4538113125224b40b6841b045a23fa012c2e10b2a164c089841b069e0fe2008c011004a017c45a8397115d017e01289250022017c4b180110469017e0128925072e0cbc1c0402580c624940128011115e16542c888b708860f32012c025008f0044490402580c6249401283fd065e060c197844d008601941398279128e05d4023817b046e23ac48887ab044a017a023c44b088e2444023897c80c7249401283fd089a010c26e8425123a229c4cf84590d2208fc21a88e0806b10ac47f4025802224841cb892905c216542c985910226009422183f9099e106c2798978804b044c012803507d208b201ac09311fd0096012891c806310d447440258062100417080430b2a0f0413f83b7022624c449684250836116c5b6802509b6066a018c04300ca1a34334892d0fae230c018821a802300d42ca85910022018c21c84cf09de24f2049c16d114d0046008893080a316542c7814e802300440d0805100c700440d082ff00860cf44284051882a16542c78051096624b426f886080a3105402185950b26044c428874708c60fe201ac9250023004401a804300a2024c45e894d08522e7c3458b3700c5024e02880e10dd5018e115895e80a300d400881d901c2010c1e880630ace16044ad805103e622ea031c3ff0b1e16442ea84db133e10a422c868b166e247411588a680a3252c0ba88ba802307640708973068e0764070897312aa164c2c8801107ba156c1c488e7116a0144021802d133e018c2fa8b37060100460ec80e112e600d44a2851700ca16542c9826b04f20ef40898217070e235c09d820700221e9c1fc88b5089205a448640358446164401a840107fa031201ac0930d1a1a2c3488669166e08fc01a8959117208ae21484d2806b010c13b803511aa22b402486ae806b010c59c83bb006a2272049c429008608ac13b845908b6136c2b3809312be236c01a8b390cde17fc45e804906e509de21481d9008609dc4a5893f11a215f401a8b390cce2cdc16e83cb11c60e24028830485bb240c0b688aa84ef05d40b588a3083e164c2c788bb0afa14c41ce83ca8457010c4a4822b02ea22e2115c45908b6136c2b3809313010766111891d03b203844cf84db0866010c5b6868b166e10344718043114e136c02482dc83b324f4111809303b2159c18780e10086267c5ad868d0cd2229c175891c8447038449441d98b0e024a0cdc38f06cd043613c82168127163c2c8809281c30cec0868065082a088c021827d04e616440708b2503b222843db87b5097a1e8a086c065082a088c49840e189f624f2021c313021a0384580804304ee066c115427784ee0c7418c895284ef22c418a88ac80870c4c0708b0100860434457894f0646258411ac96b03370f440cd422388722faa070c10d00860c4c070839103420f4c1bc819b8b1e16440cd41a180ca0f041a987d706a1066e2c584fb0ba90386086831300ca09ac13c80e10902066c2fd8235021a019418980e10902066c3eb804307820d4427d8378833701941e0819b08120d4c27b835681c3043403283bd01c200f45b740e184d609e4070419b84fa09ac0d0410d821a010c189806504d609e4196837f00790436021831300ca043401e83910446043617688af062e22b2029c10d00a5010e453839307ae0c4c19383b90336010c0ba816d04ee2c1448242778226108411689028337066c1c88065007a088e13582790469066e2b385930b22066c1e1895a833715b449f41838766)) (q (ReplayFast.packedGroup 6 0x7e60c281f902f901ae10d806a80ab01540c241f5831e0a4c6058af480b30bc419e4015856a0a4c3328059002a0fbc1ef87a1042d005615a818f0ed2199400a81f4837306fc20d81b88403053c100408b8326125a041cb4f0116020a106c5c9001907e620a8478810707e4041800e8413189c5f68144840312bc24f801c83f307e400740dd939e014406e8aa48167274c50680b313f907e610d8b84829b129c57340e790ea0e9443740a982a62baa03ac6850126107c14d84a515ce00e40c780e700ea0b045e080a905f21434047814d0039038e05082ae804318e414282a103160804010400781c60c3400341f7895a127400e41f587de07e20f9c88f111a20a20eec4e512a215c20e4c1c903b9053e2c98b16800f053c00341f1829e177a0eec14f07b5073e0a786868393053c2f440fb829e179203ac2c101ce12a414b818f00ea2eec34080fb0116023c48581dc83830a840c581cf066105ce0f28172818b16ec0624057888e015a0dbc0230b31031e063823c80af0c4402b814483332bac120817f83ea029a0b8c11d02f105a62ce859904ca12ac24d80a501d62d4405341678512247a0aec4c102b905962ee8004817316b405c414f829e1d4a0b1c2c51661053e1d2874c828f00ec26b41198b8a0c245ff8118825b0bdc17a8009177904662628182822f0bdc17a800904190456161826504ce09042d681e082270d240db407f85862bba001c00300fd03ae00182768173000c104406b800601aa040c003010100f6001803c814f000c09640a5800608d2050c003028d023e001822c811b000c11540418006088a011c003042100760018170801f008c001c0eb02d2045408c811300fa000c00782630082095400e8299011a08e42bf876c811b05a40078041003a0a6400182490e5d01061708168803b003c1318003058e04540b4811300fa03ac08c8255049e02940a7871e801f044c08c8213000605a4007816705c1003e00780eb0b921d6a007c0eb000604540b4811300fa05841f683e5023211ec170857f0b0a093c1248215047a1c5a001c0030206007408a8169022601f40758719001e16140b4811502260b840e4820502c500760b2826304d6029c00e82990e750076131826b014e04540b4811300fa03ac08c8719011a003e0b4873904a60b82001c00f003a000c02086c7022e023c0cc86cc808303ac001811502d2044c03e816107da0f9405080410b1611ea050c0a10e7502362bf823902fd000e0b4800f003a000c37a808d0d8e01e405c417f814a0b82075c0eb02d307043744117822e044c5c5800281d7044c08a80ea82cf093c12a871e82170ca410e40e98a9a07d411d407f8576063c0eb81530b1e0a6c085807f01d2186a085c29b0b1e0aec0c78269162e042a091c28502450146190805082bb16ec13c414d893e17f2008c01111ed048e121812281e316ec55b40df81120b6a054c58f015101360268c4a814f07c400140938536024a050c0a10ea1029613f871904921c5a050c1070e6a02c4052829b01420ab408b81130371029605280a10cf21d2a052c0b101420ab41d687590df61c6c128807913f502862e887350b9a1d5c2de81010b9a0eb416e86d90eb21d7432280df0e16196c0ae80a6810f0924166404d8cb6185c3598937119e299a018c62709de09c200bc2610069000e00b800304c6059200bc003056e005c15a86d30da21b5415986d700620704367401780060ad415982b9002e1c8c38287310e2a00c40e086ee806304540898141023a28b200bc003056a005c00e82b70206029415982b9053a0fb41fb814d009a157416a810702ce021c07880a100621b2a078c1e50c32008437f408781e21b12026c103029a000c15a8017003a0adc05282b3001e02340b3804d0de6021c3624167801e007404686f10d86021e04c83f0809b040c0f280870c320284366804d0d91021e00182b3053a021c010804d0df9053600182b50e261c1c0a6804d0e19053615982b50e120ae41f683f70aba00c438840878e5e1c0c0a687208063150c1238a688007059c001826b0b1e0b64043803102fe1bb2043c58f07ee07cc2c780870e41059e001826b02cb046408982128063045408981671251000e08b811900620a540014031806207043768703001e00740b280b9020602320b2c1150226068c0b4416382c6266205cc1150226279c4c2816513c9000e1408103000500c60008ae9006202e20e4ca3d14a205944d6414f8afe08e205cc2910172053c089811502061b0408e8169933228bc0b1c1691459053e08186c281730454089817d02061afa018c00115d20fcc1f683e5002e07dc25a81c9017213dc1a48369143a0454089818100fa00c437240b9801e0074058808d022a044c0e080b913ca279c4f481630dd902e60e08115022609f40a780b9134226640b1899c83ef0b5c5424003801e005c00e808d000507c608b8119052607dc0f88280833312c414d81f680830a4c00781170226007402081f6814f02c408a8117002e00740cc80a703c20aec39442e1822a044c07c42df8486096216ec2a3054a1b7a156c00f003a023400684b684ff09141278724836706cc12c427d80f21b8213cc49504f216d41da8afb04ce122a13cc26315f509de11a8b2084e7040c12ec0190ef508fe0ba8a2e83bb0774449823e8027004c004808e832f) (q (ReplayFast.packedGroup 6 0x212c405820b1035007e01a82890cb6197430b8649126e1e24019878a802f09bc335400d800e00340d8885e801b040c00185a3000e066c42f4003802e03f4003829b0006217c258800d165a16e444340038006001c14d885f003e1e4443c8007053602242588ae70ff6001c04484b10d0a145c011873d1152208c0e6865f10ee1eec2f6824c8047001c34285170045000e07e8003000e217c00685b910f9000e43c80070536217c00f8791000e00342b382c70bb6000c3428517096202240258801009a1cf402187a4809b2004151808905121fa4128822d0cb6197c30b85ed01ea15dc04b844f01721fd2025c0070d0a145c258808900461cf443b87bb0087076412a8064804702241448877101e094403f81b30cbe025c2f68577089e02e442a40078046001c42f84a50329007e078887c800f08c40034017820620fa007c5c9094a166428e8ab704c6148c0ae80a109460072003c103000e1f64011836f0fa2003c3f3804b01b5003e00f87dc800f203c08180fd10e2003c003878d1036212c02f86a2801f001c0278871001e20bc3cc8167073a2222007c871000e008c007804f00861e4400b839d0145010e1b7801f10661e7411a892e803f12942dd815d01e206dc13184c50b6210ec27e400f903e21a43c7805f0295001e07e802310e202041458007003e212c3cc8803112e21a4252836f0086029c02681531822003a00fc00710e2008c00f87f300e612941b78043013601ec1f1815081371664281852b0a3e023a03dc7b106de1294608800f013e054c03e84ef03b501ce41e801f80e6001c011887104a201ec252801f073a043a00fc36f04a20a2c01a8017003e196c29e84bb0c2e304449b800f012e02a43fd407b804621c4040839d03bd01ce003802310e20204145884f0f3a201c436815f04a20aec252836f00861f1c08e82c90cb6197430b863901ea025c608800f02a6032c0eb807303d1010e1b781490c4a311c0be800f08da002409e400790f2047c438883f0046020443e85b70316087c145816f06fa196c32e86170c1e010c0f38791051624dc01081a9013a026c03d8006811b16ec0ae8271012a11040db40818b760574075808c801f020400740db8f9a1f8c14787de818f114412980c681ab1ea40f287ac80bb017443e40238206008a063ca61132628ba05cc36b0195017625e87fa804720fc011887680970e743ee40238fb6008c090400f86b20d541798341001d008e01e805d00460a8c025850b0cb6185c35980b90b4e14f45df88750d7a208a05cc88b0a7620cc15d81ed177e124446381550a4e2be2025c05d00460a8c05c8097009502e640780b910ea0a3c11888788173203c06a82bb05460b1c28586610cbe18d42f688870e8a1f1c12783a90bb6031c05c40d59116206407088328173225c3e38577023a145c0bc859d027e2e6a02ec023029e1fea010c609004203b2011c023007b0e744384023804600f2025c1e301e900f615180fb0a15008e42f828900460f642978299174a046c0f6825b0ce20afc1518bcf017206e4052833f04f60624285865d0c720ec40d280730ded008e42f804b007a008c053834d04ca0172053c2c701d101760a48c3d030a05f420a80d480470a8c02582890592196c30b80f50cbe17b4330863500ba203c04b885f014e099c1738265007a0afc3e1811d1106031c0bc813f022a09040f081690aae132c01140a7812e099442f82bf014e114408e857702f2145c09f8115048206e42cc40a7812e099c17387ba80bb0a8c14482c90cb6185c07a8097101e0a8c14482c90cbe17b4330863510be012c053805d007a0afc3e1811d1106089c0638179027e066406ac0b9032e0292053c05d057e029c3dd8451023a15dc0bc8517027e16845758241095605fa063c3a70049029e2ab80b90372065c2d08517004615dc22887bc80bb052409880b903b5012e02582bf00ba050c407404b857e012c02ec5510a4a031a025c80f05460a24164865b0c2e03cc15182890592196c30b80f505460a24164804b10e2099433086351422035c06a80e30e9e0afc11b83a7027e01743dd802502e1012e15182890592196c30b887510f221c407a80f30096036c05380d70e9e038c1d3805d09020094530405d809602c40b0805d1341038e04d87fa814f0a8c164865d0c9218e430480b101da069c03b807b008601744c6403d858616e429180e3007a09940d580a7032e00720d5c5b90a3a2ca2071c3e7099a038a0d3c1a70356083a07dc65b0c2e21d429d882281d303ec1118814818f0afc2dc85510c0203a45ae80c715f506e624d84ab0149053e14384ed10f9048607e8790818719242f381890185043e143879902de1e52046c15d0b7606dc01184a10456023207dc12104a21f0a061c29b037501fe12886a680bb03ec02e4003831e0b0c14d80030186027c0878ae70372053c0fb80a702aa01fa11ac24b02cd08b662582cd05421e1a115c0a51745088e12a87a8810f0a8404341f58cca211c09481f484170a3414141d1853616843c984f4826704cc27a406588a20192075c3dd098a03aa0ddc1bb03a216820d3c285023a069c12f820a8437106420e82ce82cf0aa40b3414d85360532000c0b10001085e18e8406842b0564609843f09fd0846159814e800300042f1848d0eed01b61e4806c837f06fc28081930685) (ReplayFast.packedGroup 6 0x26e1908026812f0c7c0134095863a009a049c31b004d024618c8026811f0c54013408d864e009a043c44f004d01c619c8070810716b4071407b805a02a2025c04b00c901d62dc800480e30e94593406f84a21dba028c22900a2124c4f040658006097202fc3630bf2126200bc0170ef1014e2a285411071014605b80b5130d012e14c80478b9a2ada01fc33d008e009a01cc2d505ae0a02013c855074a214a00ec39104250056280887680270a545ba4001807221f400e80010072009c07f810304e60ad400c804b0f22063c0098161019a20c400784db102e07141228917002a2c0c04d40278206000401c801901fe004c139877b003a00fc2e98877004e1e2c41986450fd9009e3fd801302061dec00e827301fe000401c8019007e174c43b8161028201443c4879d004e09140da40518282058404c864511e2091440c403f82c2032c3cc882f100602640a088f0807300040098273003a170c2e385bf101e00e44028879007e21dc0b0845114c22fdc3ea88308073170c407803f0b8e21dc0b0803914c2114443c403f84a6032a000c0ff002609cc081801d0002170c2df803f0ef61e6c40b8805112a026412981d2807f004c081801d00020acc07f816104e600fc26685ad0106217a01fc2b3013500e614986031742103c075400180260584139805f031e000444c80cd10d9000600e8051003a09cc02f8103002603fc3c880010b9621ea000c77b031e0acc0e2815502c20a4c01f816b019a0004108828103ee01ec2d0401381fe00e400987c704e6040c3bd801d0f06014c3d2818f0f8a03343dc40138026017e3fd887d01fe040c3bd801d0f22014e322887700a3173c43d401381fe004c077887c8027007408180ff0026012c43d817b10f1012e43485cb10d500e600e85bf10f50076002801c805f0ea444340278f120914525401d82061dea00cc5670ef6006403184db001d006607f80138f22208c009877b103a006440c888700be222c2b380a707322174007835d09b60ddc52f40138ef602643fd877b0ace003c26d806300320ad440780bb10f9003e43d80f310ee012c0078019003a0a6c00985cf00e209bc16c4021851a0a2440540138096003c3dc804b10ee03cc43d800f003202c400e84a7002606f40a68137010d004e09780130042024c0ab80f8804304bc253829b007206bc09d812b03a20f841ee85c90b7615740298a68803b006405887bb101a024434187d90222264c09a80e4801f21dc079887b0096003c1588b0a801f12941588019025e030c02880210b9208340d08523001e02f41318267077e1474443802f011e065c00e846109fa0d6c1b487bd004e0b2433086350c0e196c325882510ae016c05f80c1012e2cc40f080e7027e11242a38177150608bc0d181e50f9900be09787bd0ffa20940a08215149500860178375018a0082017c01905620144061812f005e01d434287bd0d762ab441281590ffa05040298a54805f0efc0978027005d014606182b1003204bc25281ff011a0e741df80e706c2157c5418051004e0e9c03782c91486196c3ed8855033e183c06a805b13710146158812f00ea096432d86b3104611fc40c880700a21f1a025c87b01e621dc42f809d003208c4032837500960d841ce805381722092025c2b1046201941ba8075004e1f6c16081c3016202bc0b08095027e030c1df82cb0cb61974359864b0c12169c40c883300f2184c07080ed110e033c0c4818d01ae0e740eb80530abe012c53c40c3856220fa013c027051a202a04ac83f016202bc1df82cb0cb61acc2d38819024620ca032c2b10462129401080c5107e006414480dd016202bc411880f059619740f280c280430ac405880af003200842dd8065012a09c415e8843155a12ec284856102c6025c3fe81c10fb9008605880af107e006412c80270cba036c40c880700421f9a06dc019004e208c06d8878813b03cc058887710f6027442f40f390f6000c3bd407780ee07c2078c285004301e401040eb82b605b2074c89b111a20d2071c57f09de1752063c11d018d038614f82df03ca183c32d40dd81ba1d7c3f940dd854a0a8440340db8a860a9a043c83d0ff21f4c40f4051850a021c6228172808f036c06e8051008d037e1ca832b0d51036e06e80db06460c544e440db937e0c74553406980d20722065c82f048a205205cc8df110d02be12e8879107e094440740a986460c1a053c8971066091c40c40a3820a001a050c1050005027e1a58be0803f029c425880b04a61ec200bc017003d0276158810880d7099403540838272071c041818f05262bd413482008137063c0fa4089887e08f200fc01f0f010166235836900b101fe132826c80f709d40994071853601c2039c2b10b9e086c17a4065894a0232027c5591879013623f82d105bd012e587869a80872b44560838b14550106514838b157900fe2c8858f0ba900d604481bc8067073c34c84be8047086401f838503dd007e2a28772802f15042a38770801b219c2a28820800f21ec001c0070536000c2d1800d094e217c044868501be30041b78ae704de064c5dc801704061cf4020839108c622fc0df84bb088a2c5407e80cb035a025c1d087ad0f0603dc3df4017801a001c42f80df094e0dbc044829b180206440c486850236145c57382b1041a000c06580fd012e02bc00b804f003e)))) (q (q (ReplayFast.packedGroup 6 0x201ac5c5000100ce083800080630404000402f86da0002016c3ad0001006600c802d13a2026c4ea402d804e027456340199566270c0468aae8027024c04b89d0801f0f54000400787a60002001c481000611e2002ca7d135e023404a8a81055629ea000c0f30002136c007887b0002004c00084db1616001c00740018032001c3c8802d000a21ec2e580190b7e000429981fb10ee00bc3ed887910fa187c0638038805f1fec016800510f616fc00c800710ee02c40e18099015600ba00cc87b005a00142df85cb0162006443c402f815a0174503402d907e0014163802d024e1772016c87701620b1c002802d0b7202bc12c865f0bda1c04003882310f221c41ce80e70a8a0e9c030402d858e00142ed802f00ca0b1c3808007000a176c4078823009a039c1cd887080431204001801f011211e200fc48100062bb200ac39f0079002600a8008800f007c07f8006803f03fc07e877b046202bc12e802100c621c41ce801f01cd00ae15282d30109000e018841308e2000c0278b05006629ba004c02d1561000e02284150826103c23883fb02c2013c582800300aa00244db8a9501222a42004c02b006e0022015ca4913360244523400995522704024802a800701141e9877b081e1054238846d06e200d402b8003082a104c3f28009034603244f54057808a0f4c3bd841508e2000c0278b050822015c10c881680af002402b82051342024452e405794ee02444d64055881e1044561843101222762015c02b17ae102a027c46d07ba11bc23881f8808b11b42388bcc8067269c0488a72806311b401883dd008a104c236803110ee11c401940458dc621da019c3d5002900c623880a701e611c40538105081e10443be83d50b3100a655889d3004e2b22012c029004a027404d89b480532a344d98027153100964d8808d151d006e513809d1449005600a808f012a271200ac9cd013a2aaa008c01103e5002e54d89b9012a2a5a003c85f107e017c003877b015e002c43b82590cc217bc00a8029003601b402784bb09ca0e84012401b81ce017c41f80070ef6097400580af04b2005401481c30cbe17b433085ef10ee168c43c874f101e006c043806101821394216853f0aee121428c8032805300a443b4015800e1dec0058877002a00a600d80a6802b001c005805f0ef6059400a86850a2e21dc057883f0ff6096432f85ed0cc217bc32d861711a621e43c881dd010e006e1d38870802b017c00380af107e1dec12e8014801720fc003877b04ba017c0578045001600563fd87db0052203a005c045000e017c08481450016006c02a808b0ef602bc00a8555014a00c44d0805b0f7500c606880d2802b0824018801514be29840498a5c80ab12a404582bf00ae00c402c805500d608ea02ccc210c4d015e2ac80a500ae0162022c007008a042202fc05f10f50186043857480bf000c03a877a808b0dd443d40398c3e1eea016c9d301222af2014c37d01e2197200fc4db001e20fc43c887b02de020443e401584e213cc31340138b9e004a008c0e90186150441b4009803e28dc0048011065e0cd44cc8a3314620124200802d002a0dcc2fb8669017100465b58010802b266400f823f146d0046004801f07420ebc1d38999146a28dc517818702ea1f0c2b6856f148228fc51e85790cb22e9c00a4009803e28dc0048a35011a2662004c3d3003e28dc0048a33012e2662004c8f5005228c4004834500220e34201801f030201f45168a37141e28545178257044228f43d68b7701be08f2014c01f146e009c4cc40099332285400f8a37012e009c0468045146628c451a8125141e28f401480cf07fe00e408b809f02260bdc17a839f07460e544f28a3900120f7451f8b970216109c2b48507147627fc3b0848500d100e600f8a37074a0ea41ce840300fa06043e185690189007e4cc801f146a017c519833b012228c45ed8061069206f45078a15019e28bc01c802913ca012403380770b1201cc032825d033a0dbc62440738b122ab429a8c49000601cc0574077945e283c51e8219040e1f3403c877b0006205a033ca2f070a28f410c82070e3a03643e680770c15018602f8a33003e28d419d80911462283c5178039164e04941c181cb147a081c406403980ce007e52083d500be28cc04a801f08ee11a403d8339146200b40248061016e27fc01c80b50ce619a405d40399482004447a8433085e10dc51f8a3b145a16b40ea8b030bb61344119848900710186520805f1466025400f8161067228c4016804900c2085c3bd85f51476000c59b8083147e10cc05a401f96d601ec02f8a33012a29042c5805f14660e841d38a15145e02a400f82d701ce0e2c51f843b0af62e342d088848153019412e81030bb901ee02f8a33012a0ce451884db08ea01ec4ff80bf09a619d432980a8817f10bc21b8a3b168228b203dc4db012a012405b807b017e28e433d84e9166e28ec21780b48197002417d40c5882e28fa033c3d31469017e06689ff019628d40628a150666266404e80b714622e0c0338a0f09b6058402f40cd887a0ccc10e40cb818a032c27d8a4081970ccc2408b0502f903162c58a408187151407440c1814e021c27340618626018205fc31306c902ee18982e881730c4c59c40b586260c0a054c31306bd009e192802680b7016c01340a786ba009a04ec323004d) (ReplayFast.packedGroup 4 0x601e8001005a21ca000c015007a00e4003800f000a00040058bff00920032005c00b007d00060008058801b00e402d80150806039c11e80190a820032005cb2700850016002800f014600e400a800b017a00741558bff021900760078007003a00e453d8acb012a276a00ec031007200f4003800f008600240f5812900760e4410c80330ace1dfc42280510ad6007402740238072005402e82ab17fe006200ec2890055002e002800b005e159c00a803d033a2be401c83090a6a003c07380090722051c26b8023003a01fc0298035958a2b3404a89dc801700e401e8015000a00bc2b382b1008e012c01b826504c62ab41848af9014200c411d80090ace2ab457c8309028e135c09480350016014400b403589ae04a40a386210eea092c0374005805e00e400a80350009015604e809b13ad004e0098ac713aa025455f4027801e010a00dc0550036009c0468a2280b30aac00440438086016402f809513ad010e5648abd012e274a020c0430026010402fc09300b1017600a803d008b011418583dd0195016e01e812c8027004c4e5808d15750166560808d1399015e21c800280ab26544c8809b132d013e43f884104a22042000c0710001011e0238000809b060c000404982320002022c6e3000100f61d2800080730eac00040378b9a)) (q (ReplayFast.packedGroup 2 0x5401e8039001e028c0038005001200a4201823d005a011400d8025001a002c2b680551569003611280450049002e3b880a710690026002801501ce001c00780390081001600380a3001e00c401c8001005a00f400a80210006001400b8011014e00240f581fd025202ca002c01f00ae0132001c43d0005) (q (ReplayFast.packedGroup 1 0x8c01c8007000200b4001801f004d000e003800f00720004016803d002a00140048003006900260038019008a004a002c015007200f400480450002) (ReplayFast.packedGroup 0 0x380030a7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18797 : (runProg 6 (evenMask 217) (s18797,get4 s18797 0) p18797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h46 h64 h76 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5577 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1315,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1315,Z1315⟩,(R u49 Z2525 49),Z3375⟩,⟨⟨Z277,(R (R Z5843 u42 42) u48 48),Z277,Z277⟩,⟨(R u93 Z1499 93),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2679,Z3756⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6406 u92 92),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R Z1787 u39 39),(R Z2889 u88 88),(R Z4352 u48 48)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z6708 u64 64),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,Z2133,(R u108 Z3084 108),Z4902⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5679 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1368,(R (R (R Z7352 u64 64) u75 75) u92 92),Z1368,Z1368⟩,(R u113 Z2558 113),Z3488⟩,⟨⟨Z340,(R Z5978 u68 68),Z340,Z340⟩,⟨(R u29 Z1555 29),(R (R Z7731 u64 64) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2771,Z3842⟩,⟨⟨Z901,(R (R Z6460 u24 24) u88 88),Z901,Z901⟩,Z1830,Z2979,(R Z4462 u62 62)⟩,⟨⟨Z1112,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z1112,Z1112⟩,(R u108 (R u76 Z2277 76) 108),(R Z3209 u110 110),Z5326⟩⟩,⟨⟨⟨Z88,(R (R Z5731 u39 39) u103 103),Z88,Z88⟩,⟨(R Z1412 u75 75),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u113 Z2612 113),Z3538⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6054 u24 24) u88 88),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1593 93),(R Z7786 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2815,Z3990⟩,⟨⟨Z941,(R Z6500 u92 92),Z941,Z941⟩,(R u109 Z1906 109),Z3005,Z4568⟩,⟨⟨(R Z1147 u88 88),(R Z6843 u68 68),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2325 109),Z3295,(R Z5408 u48 48)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5792 u38 38) u39 39) u103 103),Z164,Z164⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z7637 u24 24) u88 88) u92 92),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,Z2659,Z3617⟩,⟨⟨(R Z535 u12 12),(R (R (R Z6248 u24 24) u75 75) u88 88),(R Z535 u12 12),(R Z535 u12 12)⟩,(R u113 (R u65 Z1701 65) 113),Z2846,Z4254⟩,⟨⟨Z989,Z6572,Z989,Z989⟩,(R (R Z2053 u38 38) u39 39),Z3049,(R Z4697 u48 48)⟩,⟨⟨Z1200,(R Z6890 u92 92),Z1200,Z1200⟩,(R u113 Z2508 113),Z3318,(R Z5499 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5593 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1327,Z1327⟩,(R u49 Z2530 49),Z3397⟩,⟨⟨Z289,(R Z5854 u48 48),Z289,Z289⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2720 113),Z3773⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z6420,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R Z1812 u103 103),(R u113 Z2921 113),Z4374⟩,⟨⟨Z1042,(R (R (R Z6736 u24 24) u68 68) u88 88),Z1042,Z1042⟩,Z2189,(R u108 Z3092 108),(R Z5242 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R (R Z7376 u64 64) u75 75),Z1376,Z1376⟩,(R u49 Z2578 49),Z3496⟩,⟨⟨(R Z349 u103 103),(R (R Z5986 u68 68) u92 92),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1565 29),Z7736,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2776,Z3861⟩,⟨⟨Z921,(R (R Z6472 u24 24) u88 88),Z921,Z921⟩,Z1845,Z2988,(R (R Z4482 u39 39) u103 103)⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z6823 u24 24) u68 68) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u108 (R u76 Z2284 76) 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5347 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5743 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1418,Z7534,Z1418,Z1418⟩,(R u113 Z2616 113),Z3564⟩,⟨⟨(R u80 Z394 80),(R (R Z6122 u24 24) u88 88),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7807 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2822,(R Z4022 u42 42)⟩,⟨⟨Z967,(R Z6524 u92 92),Z967,Z967⟩,Z1962,Z3023,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z1167,(R Z6850 u68 68),Z1167,Z1167⟩,(R u109 Z2420 109),Z3301,(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5808 u38 38) u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2664,Z3633⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6276 u75 75),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1734 u38 38) u42 42),Z2867,(R (R Z4282 u39 39) u103 103)⟩,⟨⟨Z997,(R Z6598 u64 64),Z997,Z997⟩,Z2068,Z3054,(R Z4706 u48 48)⟩,⟨⟨(R u29 Z1266 29),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2512 113),Z3325,(R Z5516 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5631 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z1342,Z1342⟩,(R u113 Z2550 113),Z3451⟩,⟨⟨(R Z297 u78 78),(R Z5863 u48 48),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1527 93),(R Z7692 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2758 u38 38) u62 62),Z3799⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6436,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1817 u103 103),(R u113 Z2934 113),Z4410⟩,⟨⟨(R u93 Z1076 93),(R (R Z6769 u68 68) u75 75),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u108 Z2220 108),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5287 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5700 u48 48) u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1383,(R (R Z7502 u24 24) u88 88),Z1383,Z1383⟩,(R u49 Z2588 49),Z3505⟩,⟨⟨Z353,(R Z6000 u68 68),Z353,Z353⟩,⟨(R u29 Z1569 29),(R Z7747 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2780,Z3875⟩,⟨⟨Z926,(R (R Z6480 u24 24) u88 88),Z926,Z926⟩,Z1850,Z2993,Z4510⟩,⟨⟨Z1138,(R (R Z6829 u68 68) u92 92),Z1138,Z1138⟩,(R u108 Z2289 108),Z3259,(R Z5368 u48 48)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5753 u38 38) u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1426,(R (R Z7575 u24 24) u88 88),Z1426,Z1426⟩,Z2646,Z3589⟩,⟨⟨(R u65 Z452 65),(R (R Z6192 u74 74) u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7842 u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2835,Z4194⟩,⟨⟨Z971,Z6538,Z971,Z971⟩,(R Z1971 u110 110),Z3032,(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨(R Z1173 u24 24),(R Z6861 u68 68),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u108 Z2478 108),Z3306,(R Z5459 u48 48)⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103),Z244,Z244⟩,⟨(R u93 Z1491 93),(R (R Z7646 u24 24) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2670,Z3642⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6350,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1750,Z2872,Z4318⟩,⟨⟨Z1004,(R Z6628 u64 64),Z1004,Z1004⟩,(R Z2077 u103 103),(R Z3074 u64 64),Z4846⟩,⟨⟨(R u93 Z1287 93),(R (R Z6977 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2516 113),Z3337,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5646 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z7323 u75 75),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u113 Z2554 113),Z3462⟩,⟨⟨Z308,(R (R Z5868 u48 48) u62 62),Z308,Z308⟩,⟨(R u93 Z1533 93),(R Z7706 u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2764,Z3820⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1822,Z2961,Z4426⟩,⟨⟨Z1091,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1091,Z1091⟩,(R u108 Z2270 108),(R Z3205 u110 110),(R Z5304 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5707 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1408 u92 92),(R (R Z7507 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2602 113),Z3528⟩,⟨⟨Z366,(R Z6020 u68 68),Z366,Z366⟩,⟨(R u93 Z1583 93),Z7770,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2785,Z3883⟩,⟨⟨Z932,(R (R Z6488 u24 24) u88 88),Z932,Z932⟩,(R u108 Z1858 108),Z2997,Z4542⟩,⟨⟨(R Z1142 u88 88),(R (R Z6837 u68 68) u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2321 109),Z3291,(R (R Z5385 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5779 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R Z7611 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2651,Z3613⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z6224 u74 74),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R (R Z1654 u88 88) u92 92),(R Z2839 u103 103),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨Z984,Z6560,Z984,Z984⟩,(R Z1976 u110 110),Z3044,(R (R Z4638 u39 39) u103 103)⟩,⟨⟨(R Z1196 u88 88),(R Z6875 u68 68),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u49 Z2491 49),Z3314,(R (R Z5476 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R (R Z5829 u39 39) u48 48) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1495 93),(R (R Z7658 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2675,Z3649⟩,⟨⟨(R u80 Z759 80),(R Z6360 u92 92),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1761,Z2880,(R Z4336 u38 38)⟩,⟨⟨(R Z1011 u24 24),(R Z6688 u64 64),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u109 Z2110 109),Z3079,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨Z1304,(R Z6984 u92 92),Z1304,Z1304⟩,(R u113 Z2521 113),Z3353,(R (R Z5554 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5578 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1321,(R (R Z7110 u24 24) u88 88),Z1321,Z1321⟩,(R u49 Z2526 49),Z3392⟩,⟨⟨Z283,(R (R Z5844 u42 42) u48 48),Z283,Z283⟩,⟨Z1500,(R (R Z7680 u24 24) u88 88),Z1500,Z1500⟩,Z2680,Z3763⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z6408 u92 92),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R Z1788 u39 39),(R Z2890 u88 88),(R Z4362 u62 62)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z6712 u64 64),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u108 Z2164 108),(R u108 Z3086 108),(R Z5203 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5682 u39 39) u48 48) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1369,(R Z7354 u75 75),Z1369,Z1369⟩,Z2575,Z3489⟩,⟨⟨Z343,(R Z5980 u68 68),Z343,Z343⟩,⟨(R u29 Z1556 29),(R (R Z7732 u64 64) u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2773,Z3854⟩,⟨⟨Z906,(R (R Z6462 u24 24) u88 88),Z906,Z906⟩,Z1831,Z2983,Z4466⟩,⟨⟨Z1114,(R (R (R Z6819 u24 24) u68 68) u88 88),Z1114,Z1114⟩,(R u108 (R u76 Z2278 76) 108),Z3211,Z5330⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5733 u42 42) u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1414,(R Z7520 u92 92),Z1414,Z1414⟩,(R u113 Z2613 113),Z3540⟩,⟨⟨(R u80 Z381 80),(R (R Z6056 u24 24) u88 88),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1594 93),Z7788,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2817,Z3998⟩,⟨⟨Z957,(R Z6510 u92 92),Z957,Z957⟩,(R Z1920 u103 103),Z3006,Z4588⟩,⟨⟨Z1148,(R Z6846 u68 68),Z1148,Z1148⟩,(R u109 Z2326 109),Z3297,(R Z5409 u48 48)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5797 u38 38) u42 42) u48 48),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2660,Z3619⟩,⟨⟨(R Z536 u12 12),(R (R Z6252 u75 75) u92 92),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u113 (R u65 Z1704 65) 113),Z2852,Z4262⟩,⟨⟨Z991,Z6580,Z991,Z991⟩,(R (R (R Z2054 u38 38) u39 39) u48 48),Z3050,(R Z4700 u48 48)⟩,⟨⟨Z1254,(R (R (R Z6905 u24 24) u74 74) u88 88),Z1254,Z1254⟩,(R u113 Z2509 113),Z3319,(R Z5500 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5603 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1328,(R Z7120 u92 92),Z1328,Z1328⟩,(R u49 Z2531 49),Z3412⟩,⟨⟨Z292,(R Z5856 u48 48),Z292,Z292⟩,⟨(R u29 Z1505 29),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2731,Z3793⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1813 u103 103),(R u113 Z2927 113),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6737 u68 68) u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2209,(R u108 Z3095 108),(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5697,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1380,(R (R Z7387 u64 64) u75 75),Z1380,Z1380⟩,(R u49 Z2579 49),Z3498⟩,⟨⟨(R Z350 u103 103),(R (R Z5988 u68 68) u92 92),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1566 29),(R Z7740 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2777,Z3864⟩,⟨⟨Z922,(R (R Z6474 u24 24) u88 88),Z922,Z922⟩,(R u108 Z1846 108),Z2989,Z4492⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z6825 u24 24) u68 68) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u108 (R u76 Z2286 76) 108),(R (R Z3237 u47 47) u61 61),Z5353⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5744 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1420,(R (R (R Z7567 u24 24) u88 88) u92 92),Z1420,Z1420⟩,(R u113 Z2617 113),Z3572⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z6124 u24 24) u88 88),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7816 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2828,Z4038⟩,⟨⟨Z968,(R Z6528 u92 92),Z968,Z968⟩,Z1963,Z3026,(R (R (R Z4622 u39 39) u42 42) u103 103)⟩,⟨⟨(R Z1169 u24 24),(R Z6854 u68 68),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2421 109),Z3303,(R Z5434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5809 u38 38) u48 48) u62 62),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2666,Z3635⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6280 u75 75),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1735 u38 38),Z2868,(R (R Z4284 u39 39) u103 103)⟩,⟨⟨Z998,(R Z6600 u64 64),Z998,Z998⟩,Z2069,Z3056,(R Z4708 u48 48)⟩,⟨⟨(R u29 Z1267 29),(R (R Z6972 u24 24) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u113 Z2513 113),Z3328,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5643 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z7271 u64 64) u74 74),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2551 113),Z3452⟩,⟨⟨(R Z298 u78 78),(R Z5865 u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z7696 u64 64) u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2760 u38 38) u62 62),Z3810⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1818,(R u113 Z2939 113),(R Z4414 u62 62)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6770 u68 68) u75 75),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u108 Z2221 108),(R u109 (R u93 Z3150 93) 109),(R (R Z5293 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5701 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,(R (R Z7503 u24 24) u88 88),Z1401,Z1401⟩,(R u49 Z2589 49),Z3506⟩,⟨⟨Z354,(R Z6006 u68 68),Z354,Z354⟩,⟨(R u93 Z1580 93),Z7757,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2781,Z3880⟩,⟨⟨Z927,(R (R Z6482 u24 24) u88 88),Z927,Z927⟩,(R u108 Z1852 108),Z2994,Z4512⟩,⟨⟨Z1139,(R (R Z6831 u68 68) u92 92),Z1139,Z1139⟩,(R u109 Z2318 109),Z3260,(R Z5377 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5761 u39 39) u42 42) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1428,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1428,Z1428⟩,Z2647,Z3591⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z6194 u74 74),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7852 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2836 u103 103),Z4198⟩,⟨⟨Z979,Z6540,Z979,Z979⟩,(R Z1972 u110 110),Z3034,(R (R (R Z4631 u39 39) u48 48) u103 103)⟩,⟨⟨Z1186,(R (R Z6862 u64 64) u68 68),Z1186,Z1186⟩,(R u108 (R u80 Z2479 80) 108),Z3308,(R Z5464 u38 38)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5820 u39 39) u42 42) u103 103),Z247,Z247⟩,⟨(R u93 Z1492 93),(R (R Z7652 u24 24) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2672,Z3644⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6352,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1756,Z2874,Z4322⟩,⟨⟨Z1005,Z6668,Z1005,Z1005⟩,(R Z2078 u103 103),(R (R Z3075 u44 44) u64 64),Z4848⟩,⟨⟨(R u93 Z1292 93),(R (R Z6978 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2517 113),Z3339,(R Z5537 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5658 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1358 u74 74),(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u113 Z2555 113),Z3463⟩,⟨⟨Z314,Z5870,Z314,Z314⟩,⟨(R u93 Z1535 93),(R Z7710 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2768,Z3823⟩,⟨⟨Z883,(R (R Z6454 u24 24) u88 88),Z883,Z883⟩,Z1824,(R Z2970 u42 42),(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z1095,(R Z6801 u68 68),Z1095,Z1095⟩,(R u108 Z2271 108),Z3206,(R (R Z5305 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5712 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z7508 u24 24) u88 88),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u113 Z2603 113),Z3531⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z6024 u68 68),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),Z7774,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2787,Z3885⟩,⟨⟨Z933,(R (R (R Z6490 u24 24) u64 64) u88 88),Z933,Z933⟩,(R u108 Z1861 108),Z2998,(R Z4546 u62 62)⟩,⟨⟨(R Z1143 u88 88),(R Z6839 u68 68),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2322 109),Z3292,(R (R (R Z5392 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨Z160,(R Z5780 u48 48),Z160,Z160⟩,⟨(R u29 Z1470 29),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2652,Z3614⟩,⟨⟨Z525,(R (R Z6232 u64 64) u74 74),Z525,Z525⟩,(R u49 (R u1 Z1669 1) 49),Z2840,(R Z4234 u48 48)⟩,⟨⟨Z985,Z6564,Z985,Z985⟩,Z2030,Z3046,(R (R (R Z4642 u39 39) u62 62) u103 103)⟩,⟨⟨(R Z1197 u88 88),(R (R Z6882 u64 64) u68 68),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u49 Z2505 49),Z3315,(R (R (R Z5483 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R (R (R (R Z5830 u39 39) u48 48) u62 62) u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1496 93),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2676,Z3689⟩,⟨⟨(R Z776 u75 75),Z6392,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1762,Z2883,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z1019,Z6692,Z1019,Z1019⟩,(R u109 Z2115 109),Z3080,(R (R (R Z4878 u39 39) u48 48) u103 103)⟩,⟨⟨Z1307,(R (R Z6991 u64 64) u92 92),Z1307,Z1307⟩,Z2522,Z3355,(R (R (R Z5561 u39 39) u48 48) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5579 u48 48) u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1322,(R (R Z7112 u24 24) u88 88),Z1322,Z1322⟩,(R u49 Z2528 49),Z3393⟩,⟨⟨Z285,(R (R (R Z5845 u42 42) u48 48) u62 62),Z285,Z285⟩,⟨(R u29 Z1501 29),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2682 49),Z3765⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6412,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1789,Z2893,Z4366⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z6719 u24 24) u68 68) u88 88),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,(R u108 Z2176 108),Z3089,(R Z5217 u48 48)⟩⟩,⟨⟨⟨Z35,(R (R Z5688 u42 42) u48 48),Z35,Z35⟩,⟨Z1370,(R Z7356 u75 75),Z1370,Z1370⟩,(R u49 Z2576 49),Z3491⟩,⟨⟨Z347,(R (R (R Z5982 u24 24) u68 68) u88 88),Z347,Z347⟩,⟨(R u29 Z1557 29),Z7733,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2774,Z3857⟩,⟨⟨Z907,(R (R Z6464 u24 24) u88 88),Z907,Z907⟩,Z1834,Z2984,Z4470⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z6820 u24 24) u68 68) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u108 (R u76 Z2281 76) 108),(R (R Z3233 u61 61) u64 64),(R Z5335 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5736 u42 42) u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1415,(R (R Z7521 u64 64) u92 92),Z1415,Z1415⟩,(R u113 Z2614 113),Z3542⟩,⟨⟨Z383,(R Z6058 u92 92),Z383,Z383⟩,⟨(R u93 Z1595 93),(R Z7796 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2818,Z4002⟩,⟨⟨Z959,(R Z6512 u92 92),Z959,Z959⟩,Z1951,Z3009,(R (R (R Z4590 u38 38) u39 39) u103 103)⟩,⟨⟨Z1160,(R (R Z6847 u64 64) u68 68),Z1160,Z1160⟩,(R (R u109 Z2328 109) u110 110),Z3298,(R (R Z5410 u48 48) u62 62)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5802 u38 38) u48 48),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2661,Z3620⟩,⟨⟨(R Z537 u12 12),(R Z6256 u75 75),(R Z537 u12 12),(R Z537 u12 12)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2865 u24 24) u64 64),Z4274⟩,⟨⟨Z992,Z6592,Z992,Z992⟩,(R (R Z2055 u39 39) u48 48),Z3051,(R (R Z4702 u48 48) u62 62)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6947 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2510 113),Z3320,(R (R Z5501 u48 48) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5620 u38 38) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,(R Z7151 u64 64),Z1329,Z1329⟩,(R u49 Z2532 49),Z3422⟩,⟨⟨(R Z294 u78 78),Z5857,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z7689 u92 92),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2734,Z3794⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1814 u103 103),(R u113 Z2928 113),(R Z4394 u42 42)⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z6753 u68 68) u74 74) u92 92),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u108 Z2217 108),(R Z3100 u92 92),(R Z5263 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5698 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R (R Z7489 u24 24) u88 88),Z1381,Z1381⟩,(R u49 Z2586 49),Z3500⟩,⟨⟨(R Z351 u103 103),(R Z5992 u68 68),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1567 29),Z7742,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2778,Z3866⟩,⟨⟨Z923,(R (R Z6476 u24 24) u88 88),Z923,Z923⟩,Z1847,Z2990,Z4504⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z6826 u24 24) u68 68) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u108 (R u76 Z2287 76) 108),Z3242,(R Z5358 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5745 u48 48) u62 62),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1422,(R (R Z7570 u24 24) u88 88),Z1422,Z1422⟩,Z2628,Z3575⟩,⟨⟨Z406,(R Z6180 u74 74),Z406,Z406⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7817 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2831,(R Z4042 u62 62)⟩,⟨⟨Z969,(R (R Z6532 u64 64) u92 92),Z969,Z969⟩,Z1966,Z3029,(R (R (R Z4623 u39 39) u42 42) u103 103)⟩,⟨⟨(R Z1171 u24 24),(R (R Z6855 u64 64) u68 68),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2424 109),Z3304,(R Z5438 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5810 u38 38) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1489 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2667,Z3639⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z6288 u75 75),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R (R Z1737 u38 38) u42 42),Z2869,(R Z4306 u62 62)⟩,⟨⟨Z999,Z6620,Z999,Z999⟩,Z2070,Z3061,(R Z4722 u62 62)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6974 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2514 113),Z3333,(R Z5527 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5644 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z7308 u24 24) u75 75) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2552 113),Z3455⟩,⟨⟨(R Z299 u78 78),(R (R Z5866 u48 48) u62 62),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1530 93),(R Z7700 u92 92),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2762,Z3811⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6448 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1819,Z2942,Z4418⟩,⟨⟨(R u93 Z1082 93),(R (R Z6771 u68 68) u75 75),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u108 Z2223 108),(R u109 (R u93 Z3151 93) 109),(R Z5298 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5702,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,(R (R Z7504 u24 24) u88 88),Z1404,Z1404⟩,(R u49 Z2590 49),Z3512⟩,⟨⟨Z357,(R Z6008 u68 68),Z357,Z357⟩,⟨(R u93 Z1581 93),(R Z7758 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2782,Z3881⟩,⟨⟨Z930,(R (R Z6484 u24 24) u88 88),Z930,Z930⟩,(R u108 Z1855 108),Z2995,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z1140,(R (R Z6833 u68 68) u92 92),Z1140,Z1140⟩,(R u109 Z2319 109),Z3261,Z5378⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5763 u39 39) u48 48) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1431,(R Z7586 u92 92),Z1431,Z1431⟩,Z2648,Z3594⟩,⟨⟨(R u14 Z465 14),(R Z6196 u74 74),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u80 Z1642 80),(R Z2837 u103 103),Z4202⟩,⟨⟨Z980,Z6548,Z980,Z980⟩,(R Z1974 u110 110),Z3038,(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨Z1193,(R Z6872 u68 68),Z1193,Z1193⟩,(R u108 (R u80 Z2480 80) 108),Z3311,(R Z5468 u48 48)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R (R Z5823 u39 39) u48 48) u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1493 93),(R (R Z7654 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2673,Z3645⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z6354 u24 24) u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1759,Z2877,Z4326⟩,⟨⟨Z1009,(R Z6672 u64 64),Z1009,Z1009⟩,(R Z2080 u103 103),(R (R Z3077 u44 44) u64 64),(R Z4852 u42 42)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6979 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2518 113),Z3351,(R Z5546 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5667 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R (R Z7334 u24 24) u75 75) u88 88),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u113 Z2556 113),Z3464⟩,⟨⟨Z317,(R (R Z5964 u68 68) u74 74),Z317,Z317⟩,⟨Z1553,(R (R Z7711 u64 64) u92 92),Z1553,Z1553⟩,Z2769,Z3829⟩,⟨⟨Z894,(R (R Z6456 u24 24) u88 88),Z894,Z894⟩,Z1825,Z2973,(R Z4449 u48 48)⟩,⟨⟨Z1101,(R (R (R Z6806 u24 24) u68 68) u88 88),Z1101,Z1101⟩,(R u108 (R u76 Z2272 76) 108),(R Z3207 u110 110),(R Z5306 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5720 u38 38) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z7509 u24 24) u88 88),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u113 Z2604 113),Z3533⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6028 u64 64) u68 68),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1591 93),(R Z7775 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2796,Z3886⟩,⟨⟨Z934,(R (R (R Z6492 u24 24) u64 64) u88 88),Z934,Z934⟩,(R Z1867 u68 68),Z2999,(R Z4556 u38 38)⟩,⟨⟨(R Z1144 u88 88),(R Z6840 u68 68),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2323 109),Z3293,(R (R Z5398 u42 42) u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5782 u48 48),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2653,Z3615⟩,⟨⟨Z531,(R Z6244 u75 75),Z531,Z531⟩,(R u49 (R u1 Z1675 1) 49),Z2841,(R Z4236 u48 48)⟩,⟨⟨Z986,(R Z6566 u64 64),Z986,Z986⟩,Z2049,Z3047,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨(R Z1198 u88 88),(R (R Z6883 u64 64) u68 68),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2506 113),Z3316,(R (R Z5489 u42 42) u48 48)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z5831 u39 39) u48 48) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1497 93),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2677,Z3690⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z6402 u24 24) u88 88),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1763,Z2887,(R Z4342 u42 42)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z6696,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,(R u109 Z2116 109),(R u108 Z3081 108),(R (R (R Z4881 u39 39) u62 62) u103 103)⟩,⟨⟨Z1309,(R Z7015 u64 64),Z1309,Z1309⟩,(R u49 Z2523 49),Z3357,(R (R Z5567 u42 42) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5580 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1323,(R (R Z7114 u24 24) u88 88),Z1323,Z1323⟩,(R u49 Z2529 49),Z3395⟩,⟨⟨Z286,(R (R Z5846 u42 42) u48 48),Z286,Z286⟩,⟨(R u29 Z1502 29),(R (R Z7683 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2708 113),Z3767⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6416,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R Z1791 u39 39),(R u49 Z2895 49),Z4370⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z6720 u68 68) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,(R (R Z2187 u74 74) u110 110),(R u108 Z3090 108),(R Z5230 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5693 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1374,(R Z7371 u75 75),Z1374,Z1374⟩,(R u49 Z2577 49),Z3495⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5984 u24 24) u68 68) u88 88),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1564 29),Z7735,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2775,Z3860⟩,⟨⟨Z920,(R (R Z6470 u24 24) u88 88),Z920,Z920⟩,Z1837,Z2985,Z4476⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z6821 u24 24) u68 68) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u108 (R u76 Z2283 76) 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5345 u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5738 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1417,Z7526,Z1417,Z1417⟩,(R u113 Z2615 113),Z3563⟩,⟨⟨(R u80 Z388 80),Z6118,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1606,Z7806,Z1606,Z1606⟩,Z2820,Z4006⟩,⟨⟨Z960,(R Z6520 u92 92),Z960,Z960⟩,Z1954,Z3018,(R (R (R Z4592 u38 38) u39 39) u103 103)⟩,⟨⟨Z1161,(R Z6848 u68 68),Z1161,Z1161⟩,(R u109 Z2411 109),Z3299,(R Z5411 u48 48)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5806 u38 38),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2663,Z3632⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6272 u75 75),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1712,(R (R Z2866 u24 24) u64 64),(R Z4278 u38 38)⟩,⟨⟨Z993,Z6596,Z993,Z993⟩,(R (R Z2056 u38 38) u48 48),Z3052,(R (R Z4704 u48 48) u62 62)⟩,⟨⟨(R u29 Z1260 29),(R (R Z6959 u24 24) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2511 113),Z3323,(R Z5502 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5627 u39 39) u48 48) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1333,(R (R (R Z7203 u24 24) u74 74) u88 88),Z1333,Z1333⟩,(R u113 Z2549 113),Z3427⟩,⟨⟨(R Z295 u78 78),Z5859,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z7691 u92 92),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R Z2757 u38 38),Z3795⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6432,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1815,(R u113 Z2933 113),(R Z4404 u48 48)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6766 u68 68) u75 75),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u108 Z2218 108),(R u109 (R u93 Z3141 93) 109),(R (R Z5280 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5699 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1382,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1382,Z1382⟩,(R u49 Z2587 49),Z3503⟩,⟨⟨(R Z352 u103 103),(R Z5996 u68 68),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1568 29),Z7746,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2779,Z3868⟩,⟨⟨Z924,(R (R Z6478 u24 24) u88 88),Z924,Z924⟩,(R u108 Z1849 108),Z2991,(R Z4506 u62 62)⟩,⟨⟨Z1127,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z1127,Z1127⟩,(R u108 (R u76 Z2288 76) 108),Z3258,(R Z5361 u62 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5746 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1424,(R (R Z7572 u24 24) u88 88),Z1424,Z1424⟩,Z2645,Z3581⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7841 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2834 u103 103),Z4190⟩,⟨⟨Z970,Z6536,Z970,Z970⟩,Z1969,Z3030,(R (R (R Z4629 u39 39) u48 48) u103 103)⟩,⟨⟨(R Z1172 u24 24),(R Z6857 u68 68),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u108 (R u80 Z2468 80) 108),Z3305,(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5817 u39 39) u42 42) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1490 93),(R (R Z7644 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2669,Z3641⟩,⟨⟨Z724,(R (R Z6292 u64 64) u75 75),Z724,Z724⟩,Z1749,Z2871,Z4310⟩,⟨⟨Z1003,(R Z6626 u64 64),Z1003,Z1003⟩,Z2072,Z3067,Z4826⟩,⟨⟨(R u93 Z1286 93),(R (R Z6976 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2515 113),Z3335,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5645 u48 48) u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R (R Z7320 u24 24) u75 75) u88 88),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u113 Z2553 113),Z3460⟩,⟨⟨Z300,(R Z5867 u48 48),Z300,Z300⟩,⟨(R u93 Z1531 93),(R Z7703 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2763,Z3813⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1821,Z2946,Z4422⟩,⟨⟨(R u93 Z1083 93),(R (R Z6773 u68 68) u75 75),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2241 u75 75),Z3195,(R Z5303 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5704,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z7506 u24 24) u88 88),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u49 Z2591 49),Z3527⟩,⟨⟨Z360,(R Z6016 u68 68),Z360,Z360⟩,⟨(R u93 Z1582 93),Z7760,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2783,Z3882⟩,⟨⟨Z931,(R (R Z6486 u24 24) u88 88),Z931,Z931⟩,Z1856,Z2996,(R Z4536 u48 48)⟩,⟨⟨Z1141,(R (R Z6834 u68 68) u92 92),Z1141,Z1141⟩,(R u109 Z2320 109),Z3263,Z5381⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5769 u42 42) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1437 u12 12),(R (R Z7587 u64 64) u92 92),(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2650,Z3596⟩,⟨⟨(R u14 Z476 14),(R Z6212 u74 74),(R u14 Z476 14),(R u14 Z476 14)⟩,(R u80 Z1648 80),(R Z2838 u103 103),Z4206⟩,⟨⟨Z983,Z6552,Z983,Z983⟩,(R Z1975 u110 110),Z3043,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨(R Z1195 u88 88),(R (R Z6873 u64 64) u68 68),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u49 Z2490 49),Z3313,(R (R Z5474 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R (R Z5828 u39 39) u48 48) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1494 93),(R (R Z7657 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2674,Z3647⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z6356 u24 24) u88 88),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1760,Z2878,(R Z4334 u38 38)⟩,⟨⟨(R Z1010 u24 24),Z6680,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z2081 u103 103),(R (R Z3078 u44 44) u64 64),(R Z4859 u38 38)⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2519 113),Z3352,(R (R (R Z5551 u38 38) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5675 u38 38) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1360,(R (R (R Z7335 u24 24) u75 75) u88 88),Z1360,Z1360⟩,(R u113 Z2557 113),Z3465⟩,⟨⟨Z332,(R (R Z5968 u68 68) u75 75),Z332,Z332⟩,⟨(R u29 Z1554 29),(R (R Z7722 u64 64) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2770,Z3830⟩,⟨⟨Z900,(R (R Z6458 u24 24) u88 88),Z900,Z900⟩,Z1828,Z2978,Z4458⟩,⟨⟨Z1102,(R Z6809 u68 68),Z1102,Z1102⟩,(R u108 (R u76 Z2275 76) 108),(R Z3208 u110 110),(R Z5322 u48 48)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R (R Z5727 u39 39) u48 48) u103 103),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z7510 u24 24) u88 88),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u113 Z2605 113),Z3536⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6046,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1592 93),Z7785,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2813 u39 39),Z3986⟩,⟨⟨Z936,(R Z6496 u92 92),Z936,Z936⟩,(R u109 Z1905 109),Z3002,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R Z1145 u88 88),(R Z6842 u68 68),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2324 109),Z3294,(R Z5403 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1477 29),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2654,Z3616⟩,⟨⟨(R Z534 u12 12),(R (R (R Z6246 u24 24) u75 75) u88 88),(R Z534 u12 12),(R Z534 u12 12)⟩,(R u113 (R u65 Z1695 65) 113),Z2843,Z4250⟩,⟨⟨Z988,(R Z6568 u64 64),Z988,Z988⟩,(R (R (R Z2051 u38 38) u39 39) u48 48),Z3048,(R Z4696 u48 48)⟩,⟨⟨(R Z1199 u88 88),(R (R Z6889 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2507 113),Z3317,(R Z5494 u48 48)⟩⟩,⟨⟨⟨Z276,(R (R Z5836 u39 39) u103 103),Z276,Z276⟩,⟨(R u93 Z1498 93),(R (R Z7674 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2678,Z3691⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z6404 u24 24) u88 88),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1765,(R Z2888 u88 88),(R Z4350 u48 48)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6704,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u109 Z2128 109),Z3083,(R (R Z4887 u42 42) u62 62)⟩,⟨⟨Z1310,(R (R Z7083 u24 24) u88 88),Z1310,Z1310⟩,(R u49 Z2524 49),Z3359,(R Z5572 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18797 ok18797)
