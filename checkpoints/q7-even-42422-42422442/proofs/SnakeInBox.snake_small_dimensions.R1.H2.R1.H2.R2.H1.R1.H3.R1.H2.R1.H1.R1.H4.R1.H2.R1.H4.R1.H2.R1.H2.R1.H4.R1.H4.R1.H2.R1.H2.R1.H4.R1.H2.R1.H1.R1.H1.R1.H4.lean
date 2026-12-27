import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 30239992635415) (lf 139651399532616) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 138001863180310) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445818463007429755056) (lf 17180049428) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 42334217674763) (lf 109964249595944) (lf 42334217674763) (lf 42334217674763)) (node (lf 581699) (lf 1080973869248479272) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1130512371275055172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224522429) (lf 8781587017975575740452) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 112159850332176) (lf 1269787) (lf 1269787)) (node (lf 1044949476249747652) (lf 116553870213174) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 1108016362028974190) (lf 3359007) (lf 3359007))) (node (node (lf 7181033515) (lf 13422362664) (lf 7181033515) (lf 7181033515)) (node (lf 12396644407632368042000) (lf 16845045768) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007368016167084) (lf 1044949469739221000) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490135))) (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 94905178124558540946620442) (lf 131956428636256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1130531060825522212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576213) (lf 936838887815544854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828891648401540) (lf 95662008352814) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 112713432342661) (lf 954857684640104492) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 108862053744710) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 96768164036646) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 774698304369164304) (lf 1335331) (lf 1335331)) (node (lf 59928820162573) (lf 1080980466318344256) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 140747017928712) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457321) (lf 9076861041537218084932) (lf 3457321) (lf 3457321))) (node (node (lf 103915728511117) (lf 123156845821996) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178579145) (lf 137998104690700) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584176538450182190) (lf 140753863868424) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 13691543628) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150015983770) (lf 963857187447767070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 137999850078246) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 114355115524118) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 918844280247222307) (lf 1187857) (lf 1187857)) (node (lf 14430052551) (lf 95661807009838) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 1062963871671484496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 9076861025044543668262) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 1143993478645465104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854109071898132676) (lf 9372081006510169096264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 140748494503944) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 1062963868517204048) (lf 3473723) (lf 3473723))) (node (node (lf 11142328850567594852366) (lf 524340) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 1071941932861472780) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 882782498684698636) (lf 1974385) (lf 1974385)) (lf 3457387))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (node (lf 4228309023) (lf 1008901980485435432) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 11812429912) (lf 8523620447) (lf 8523620447)) (node (lf 140753999134952) (lf 891809494249029668) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14027202705) (lf 1008922877850550356) (lf 14027202705) (lf 14027202705)) (node (lf 48933166964745) (lf 123151745204276) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 1071971072335528016) (lf 3260681) (lf 3260681))) (node (node (lf 126455515504802) (lf 10603626526) (lf 126455515504802) (lf 126455515504802)) (node (lf 1071971074081079438) (lf 10402037768) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057873101) (lf 129754184122376) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211591) (lf 140753326932056) (lf 3211591) (lf 3211591))) (node (node (lf 132503030833297) (lf 16912449590) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1130538755930636302) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 8560027918612425900046) (lf 141303419363505) (lf 141303419363505)) (lf 3162487)))) (node (node (node (node (lf 548883) (lf 10939924496) (lf 548883) (lf 548883)) (node (lf 11437260579116744491030) (lf 131955086458956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1549287205854937160) (lf 17181138966) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577880275) (lf 140748628738068) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 116561319460904) (lf 95117487743115) (lf 95117487743115)) (node (lf 1630403) (lf 1008918473160097832) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 138001863344196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445872513900345131196) (lf 1044925280483475492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 131951059927056) (lf 1269899) (lf 1269899)) (node (lf 127557309112518) (lf 1008916274136809526) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577798375) (lf 738667307118723080) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 891820484265033796) (lf 3490079) (lf 3490079))) (node (node (lf 11745452171) (lf 15033172008) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461164236816) (lf 138004547862536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007367613317292) (lf 127550328864776) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227993))) (node (node (node (lf 1089541) (lf 1335350) (lf 1089541) (lf 1089541)) (node (lf 1548443) (lf 139654083887216) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130537657895387172) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 936839987327189014) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81604190059559036492267526) (lf 117658683621428) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 125908377247941) (lf 1144008871808237612) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1062958374113345606) (lf 1990885) (lf 1990885)) (node (lf 17249067261) (lf 1153030367398641702) (lf 17249067261) (lf 17249067261))) (node (node (lf 417827) (lf 783705504295010320) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 1144037459110920256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 17180033032) (lf 16175145191) (lf 16175145191)) (node (lf 3506477) (lf 936857580050448454) (lf 3506477) (lf 3506477))) (node (node (lf 8707709976289488486564) (lf 11677368366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 96766419492876) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 792723703766220812) (lf 140203907735783) (lf 140203907735783)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 14228414548) (lf 1006706695) (lf 1006706695)) (node (lf 8389140541) (lf 8855337962174994251806) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1130533259983028262) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323415) (lf 17180590102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 44531361882121) (lf 963880284506996808) (lf 44531361882121) (lf 44531361882121)) (node (lf 14430036103) (lf 1144009971319881774) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 140751447654427) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 1153056755678101542) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284114751620) (lf 1143993478645547024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 9371900864724097204300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 936839987327189000) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440961) (lf 9076843033735778336848) (lf 3440961) (lf 3440961))) (node (node (lf 131404458762415) (lf 14362001460) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327403610133) (lf 1130494775464869902) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 1062926485121859596) (lf 62129722695761) (lf 62129722695761)) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 16913031292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8523341855) (lf 123151745187880) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 129754184507500) (lf 8523603999) (lf 8523603999)) (node (lf 1007723) (lf 1062946280089419812) (lf 1007723) (lf 1007723))) (node (node (lf 115460667555987) (lf 1080987068958376032) (lf 115460667555987) (lf 115460667555987)) (node (lf 44535120437257) (lf 1008916274136809524) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1130537662458789992) (lf 16443547845) (lf 16443547845)) (node (lf 3162383) (lf 127555160834136) (lf 3162383) (lf 3162383))) (node (node (lf 22542605918217) (lf 112160789856286) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 90170355646472) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 891820483057057800) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342663) (lf 8781713156148537688168) (lf 3342663) (lf 3342663))) (node (node (lf 131953275027600) (lf 14227767360) (lf 131953275027600) (lf 131953275027600)) (node (lf 65426781003799) (lf 16845766676) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347153) (lf 936845489046421518) (lf 141303419347153) (lf 141303419347153)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 79169333936144) (lf 1204357) (lf 1204357)) (node (lf 499763) (lf 123159530176596) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1130494776941264932) (lf 761931) (lf 761931)) (node (lf 68727329415221) (lf 140750642249748) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112709673787525) (lf 131954482479144) (lf 112709673787525) (lf 112709673787525)) (node (lf 46734412161093) (lf 1080980466318344232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1130534361507938372) (lf 15101305041) (lf 15101305041)) (node (lf 2089087) (lf 9076843009546522525732) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399822) (lf 9371657637358869921808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772262603) (lf 1135030259721961526) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 76971719622664) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8560226106682844512324) (lf 3260709) (lf 3260709))) (node (node (lf 11068316684945203691532) (lf 95669054717996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027432081) (lf 135250333057032) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574823) (lf 1062977062656868360) (lf 69826572574823) (lf 69826572574823)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1335360) (lf 4630585349) (lf 4630585349)) (node (lf 1564827) (lf 918821190502776862) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 140754334023716) (lf 2056415) (lf 2056415)) (node (lf 69826975260727) (lf 114361021104150) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671497359) (lf 123156241842230) (lf 10671497359) (lf 10671497359)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1130537660177088582) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 1153035864956862502) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 79169132593168) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 127550328324104) (lf 15638241481) (lf 15638241481)) (node (lf 3457327) (lf 1044943972181147718) (lf 3457327) (lf 3457327))) (node (node (lf 8707709976289488437388) (lf 112161863598126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 936833944040112140) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 792724803277864972) (lf 140203907735727) (lf 140203907735727)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (node (lf 16980091053) (lf 9371909846634584522782) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 140748629696550) (lf 15101305037) (lf 15101305037)) (node (lf 2023669) (lf 140753326931990) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 1008918477656555596) (lf 9731956877) (lf 9731956877)) (node (lf 44535120453701) (lf 963865983540789294) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 129752774836312) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 140750643134532) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8855355968876922372112) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382927) (lf 9372026969911710318676) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930637) (lf 1098969576328445960) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 1153055658985029712) (lf 3547567) (lf 3547567))) (node (node (lf 8781505959783715651750) (lf 17046683700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470319301) (lf 936833944174329870) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792527921232) (lf 9076861010750892507148) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3375473))) (node (node (node (lf 9740205152083120300036) (lf 89620801306654) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 139650795946142) (lf 138546787041320) (lf 139650795946142) (lf 139650795946142)) (node (lf 1827031) (lf 138004682637422) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 140749300858916) (lf 2056427) (lf 2056427))) (node (node (lf 10182981059645083369476) (lf 86871082516496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57730333810761) (lf 1080976068271767604) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 140754334580840) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 135251742343256) (lf 3326223) (lf 3326223))) (node (node (lf 1333088032240467976) (lf 131951999451166) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 62128917192781) (lf 11812429832) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1062957271447273480) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391821) (lf 1153056760107286632) (lf 3391821) (lf 3391821))) (node (node (lf 7717953587) (lf 16912449600) (lf 7717953587) (lf 7717953587)) (node (lf 135804653068487) (lf 129752774836244) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419314353) (lf 882783598196326414) (lf 141303419314353) (lf 141303419314353)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 548904) (lf 1204359) (lf 1204359)) (node (lf 516139) (lf 123159664394326) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 891802896575283236) (lf 1007711) (lf 1007711)) (node (lf 13724936101522781798484) (lf 1062977062656868372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 918813498284261508) (lf 918841537910636588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97926681079912863791333380) (lf 1144046255204073512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 140750642700356) (lf 843877) (lf 843877)) (node (lf 141304358953199) (lf 1153052357497307172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302673) (lf 918813493921382416) (lf 1302673) (lf 1302673)) (node (lf 1679437) (lf 1080973869248479296) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 747675606019325960) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1062957271447437380) (lf 3211559) (lf 3211559))) (node (node (lf 11068532865973856010252) (lf 109962706092076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16175079633) (lf 17181925384) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291503) (lf 1099008059235991560) (lf 69826438291503) (lf 69826438291503)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 13423108168) (lf 2483200005) (lf 2483200005)) (node (lf 2056371) (lf 8264925058224903012382) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 17181310998) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671480967) (lf 109962102112320) (lf 10671480967) (lf 10671480967)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 114359611883600) (lf 1925315) (lf 1925315)) (node (lf 141304224686305) (lf 8707908129171172032550) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 55528894341157) (lf 1143993478645448720) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 8855392028460266979400) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 936838887815544840) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 9076861042636729712710) (lf 3424567) (lf 3424567))) (node (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1044931879969292300) (lf 17114718439) (lf 17114718439)) (lf 3228009))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (node (lf 4362592303) (lf 918828887084204072) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 108863463579718) (lf 16980353229) (lf 16980353229)) (node (lf 17248985321) (lf 747687704002871332) (lf 17248985321) (lf 17248985321))) (node (node (lf 114910844559503) (lf 1135019267223158860) (lf 114910844559503) (lf 114910844559503)) (node (lf 48933703852103) (lf 8265042160611307880494) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304034852) (lf 138005084799064) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3383707) (lf 140750777352262) (lf 3383707) (lf 3383707))) (node (node (lf 88859811084653856798556166) (lf 9298167898639304491024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966907023) (lf 85221546491912) (lf 14966907023) (lf 14966907023)) (node (lf 68726792429613) (lf 108863462883336) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260741) (lf 140753058463832) (lf 3260741) (lf 3260741))) (node (node (lf 8781505959233624260750) (lf 14227767350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184283858) (lf 1130533258372415502) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363561) (lf 936826793187524622) (lf 141303419363561) (lf 141303419363561)) (lf 3228021))) (node (node (node (lf 5033287691) (lf 94568939094056) (lf 5033287691) (lf 5033287691)) (node (lf 175926223028284) (lf 139646432968744) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826975) (lf 138005219508342) (lf 1826975) (lf 1826975)) (node (lf 14020088513050138345532) (lf 1153030367264423972) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30238650327047) (lf 9664102416) (lf 30238650327047) (lf 30238650327047)) (node (lf 114912455614661) (lf 1135023662652096564) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 140753327317100) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 1099005864239333480) (lf 3277077) (lf 3277077))) (node (node (lf 1400875) (lf 11677319208) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 138001997414408) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 1044943972181000200) (lf 139104127590573) (lf 139104127590573)) (lf 3211601)) (node (node (lf 64324987412517) (lf 117661166649416) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254360342726) (lf 17181925396) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445818464107210014896) (lf 1062927584633487374) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 65424633258023) (lf 116561923440716) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 127553751547926) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 96768029392916) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217707533) (lf 112155286634531) (lf 42334217707533) (lf 42334217707533)) (node (lf 614467) (lf 1135017065582231592) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 936856485035114564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 9002947946860493013028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 253979) (lf 116557896908816) (lf 253979) (lf 253979)) (node (lf 114362699792580) (lf 123151745286198) (lf 114362699792580) (lf 114362699792580)) (node (lf 7986798631) (lf 140754334629998) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 140753864360052) (lf 3408159) (lf 3408159))) (node (node (lf 11745468587) (lf 13690830888) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226405969936) (lf 127553751547912) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8855504637150434525356) (lf 1062963868517138440) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539287))) (node (node (node (lf 1597579) (lf 11677491246) (lf 1597579) (lf 1597579)) (node (lf 1564861) (lf 138553498501216) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 1044925280483049494) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 125908377215173) (lf 1008900880973856812) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 138001997561926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099733975230) (lf 1044931881714122790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 774698305040252944) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 1080981565829988416) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 91262015406088) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375405) (lf 1153051260133146692) (lf 3375405) (lf 3375405))) (node (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724066449) (lf 738675560435449868) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735787) (lf 140753998102536) (lf 140203907735787) (lf 140203907735787)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 13690830915) (lf 13221798021) (lf 13221798021)) (node (lf 1548349) (lf 1008893184392560670) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (node (lf 17114783959) (lf 1044949469739221014) (lf 17114783959) (lf 17114783959))) (node (node (lf 9346855575561) (lf 918844288233209928) (lf 9346855575561) (lf 9346855575561)) (node (lf 15503794375) (lf 1008901980485484590) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1130533262801600592) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 1153051258119880742) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 954842291477413904) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 8265096220299510841420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 96768163627016) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 1107999865461997648) (lf 3350935) (lf 3350935))) (node (node (lf 11142328850567594819598) (lf 13422362676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 1130537656284774412) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946281) (lf 1153029266142167052) (lf 62129856946281) (lf 62129856946281)) (lf 3178861))) (node (node (node (lf 22541129293831) (lf 16107044931) (lf 22541129293831) (lf 22541129293831)) (node (lf 8523341879) (lf 1080959575597105192) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 16845766744) (lf 6510338079) (lf 6510338079)) (node (lf 2056315) (lf 936845490522816548) (lf 2056315) (lf 2056315))) (node (node (lf 936845489248256140) (lf 1008923975214694486) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 57729259986953) (lf 112155286831156) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 1098992670099800144) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 10603642910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978771065159822) (lf 16844488712) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057873069) (lf 130853695766536) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227975) (lf 140753461166168) (lf 3227975) (lf 3227975))) (node (node (lf 97318457409680) (lf 17046683702) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426915254343) (lf 90170355646484) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507191877809) (lf 1153011674090078222) (lf 132507191877809) (lf 132507191877809)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664225296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578662) (lf 138552156323916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346977352) (lf 17181925398) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16309182643) (lf 114361021104148) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 117658683621416) (lf 112709673787531) (lf 112709673787531)) (node (lf 1663171) (lf 1080976068271767592) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 1130531062973005892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345000124) (lf 1062939679261392932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 138548129792016) (lf 1302559) (lf 1302559)) (node (lf 127557309112516) (lf 1135017065582231606) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638257863) (lf 747674506507681800) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))) (node (node (lf 15772016811) (lf 16107044904) (lf 15772016811) (lf 15772016811)) (node (lf 14027432137) (lf 130852286480392) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 129749620555784) (lf 1957999) (lf 1957999)) (lf 3277145))) (node (node (node (lf 872488965) (lf 548918) (lf 872488965) (lf 872488965)) (node (lf 2056381) (lf 139654889193596) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1107975678689460260) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980628) (lf 1044926379994693654) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9961448974183116652550) (lf 123156241842228) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 117111747289221) (lf 1008900880973873196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1130533262130511942) (lf 1876163) (lf 1876163)) (node (lf 141304359002353) (lf 936839987864404006) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351843) (lf 8264925050528321617936) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114897932) (lf 1135039055815114816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 91262015422472) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522861) (lf 8560226107782356140102) (lf 3522861) (lf 3522861))) (node (node (lf 8707655931444491223180) (lf 11677384750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178546321) (lf 138000521592844) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343)) (lf 3228003))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (node (lf 4094074925) (lf 9298059819944828796958) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130534359494672422) (lf 8389369941) (lf 8389369941)) (node (lf 1144050111280365782) (lf 1062977062656868374) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1225023080250851340) (lf 1008916278633300040) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 15503777927) (lf 900815587818078254) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 140754334384208) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 936856486444400708) (lf 3293443) (lf 3293443))) (node (node (lf 125355399856260) (lf 7527172381168909221904) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898083468) (lf 9298167931624653324364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 91265370996744) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473729) (lf 1153049061915164752) (lf 3473729) (lf 3473729))) (node (node (lf 131403519221903) (lf 15033172020) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 96767426281486) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 140746884317196) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 17046986878) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226783) (lf 4295409704) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 138004548419692) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1071953479344177188) (lf 2072827) (lf 2072827))) (node (node (lf 46732801122323) (lf 1135030264486920288) (lf 46732801122323) (lf 46732801122323)) (node (lf 57730333745221) (lf 1080973869248479284) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1108013062084804712) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 129754184122456) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 137999715434504) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 936856480001851400) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195211) (lf 9003074085033454960744) (lf 3195211) (lf 3195211))) (node (node (lf 131953275011216) (lf 14362001472) (lf 131953275011216) (lf 131953275011216)) (node (lf 65426780905495) (lf 138001997414420) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347121) (lf 96766553423886) (lf 141303419347121) (lf 141303419347121)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 10940039198) (lf 1335429) (lf 1335429)) (node (lf 499755) (lf 131955623329876) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 96768030367780) (lf 1007709) (lf 1007709)) (node (lf 68727329300533) (lf 140750776483860) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112711552868493) (lf 783720904101576748) (lf 112711552868493) (lf 112711552868493)) (node (lf 55531042021381) (lf 1135023662652096552) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821469) (lf 1130537660042870852) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902398014) (lf 1153049058962374692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095695) (lf 79168327188496) (lf 12819095695) (lf 12819095695)) (node (lf 13758980235) (lf 1144037459110920246) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 1044912086343319560) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8707800059272789360708) (lf 3309861) (lf 3309861))) (node (node (lf 11068532865973856059428) (lf 11543150636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206729) (lf 138005219033096) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 1099005860212703240) (lf 62129856897071) (lf 62129856897071)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 548928) (lf 1409392645) (lf 1409392645)) (node (lf 2056383) (lf 1008893184392364062) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 96768164585510) (lf 1826971) (lf 1826971)) (node (lf 65428660084791) (lf 11811880982) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745239183) (lf 138546787147830) (lf 11745239183) (lf 11745239183)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 140750776483867) (lf 1892547) (lf 1892547)) (node (lf 141304358904033) (lf 1044926379995103270) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1351717) (lf 1008885487811067920) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 9298077857433082495048) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 129749620015112) (lf 16175145161) (lf 16175145161)) (node (lf 3391797) (lf 1062958370959065158) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 116559910174766) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1130517865075179532) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 1153012773467504652) (lf 16175194287) (lf 16175194287)) (lf 3539301))) (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (node (lf 16912982188) (lf 9298167906335885885470) (lf 16912982188) (lf 16912982188)) (node (lf 16980386013) (lf 140754334040102) (lf 16980386013) (lf 16980386013)) (node (lf 17249001705) (lf 140753461166102) (lf 17249001705) (lf 17249001705))) (node (node (lf 97316511015053) (lf 1008918479804039244) (lf 97316511015053) (lf 97316511015053)) (node (lf 48933166964805) (lf 1008901980485582894) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 138004547862616) (lf 7852564549) (lf 7852564549)) (node (lf 3416479) (lf 108863463030854) (lf 3416479) (lf 3416479))) (node (node (lf 56628003282983) (lf 8265096187314162008080) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040730767) (lf 9372081019704308629600) (lf 16040730767) (lf 16040730767)) (node (lf 68727060930605) (lf 1107976775717404680) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 1153056758496673872) (lf 3178821) (lf 3178821))) (node (node (lf 8781442908838841073806) (lf 524342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206597) (lf 1044920335231418382) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 78071231315982) (lf 132507192107241) (lf 132507192107241)) (lf 3408241))) (node (node (node (lf 1138699) (lf 918823944785068062) (lf 1138699) (lf 1138699)) (node (lf 175926223028284) (lf 139646432886824) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 134152231018612) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 7674728330355460833316) (lf 2072701) (lf 2072701))) (node (node (lf 30238650327059) (lf 9664004112) (lf 30238650327059) (lf 30238650327059)) (node (lf 48933703852041) (lf 1144026463994478644) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1071986464089030764) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 17181311064) (lf 3457297) (lf 3457297))) (node (node (lf 1333122667058085924) (lf 138549069316126) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 53331750395921) (lf 16845766664) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 140750642249736) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 9076870070726705397868) (lf 3490125) (lf 3490125))) (node (node (lf 7717969971) (lf 17046683712) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951430) (lf 138004547862548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132506789224625) (lf 1153029266276384782) (lf 132506789224625) (lf 132506789224625)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 11543085091) (lf 1335431) (lf 1335431)) (node (lf 516123) (lf 131955757547606) (lf 516123) (lf 516123)) (node (lf 778267) (lf 1130512369127571492) (lf 778267) (lf 778267)) (node (lf 13724904574675183108148) (lf 140753058463764) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046280383705464964) (lf 963864889196724268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97926681115941660810297348) (lf 1144052852273938472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 140754334285892) (lf 942181) (lf 942181)) (node (lf 141304358887615) (lf 1153055656032239652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1843359) (lf 1008885487810969616) (lf 1843359) (lf 1843359)) (node (lf 59928551710733) (lf 954875276826345536) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 96766552817672) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 140750642413636) (lf 3260711) (lf 3260711))) (node (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 698136016963354636) (lf 15101206673) (lf 15101206673)) (node (lf 13503521126143666995246) (lf 1108015258624950280) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (node (lf 1400987) (lf 9371729702649489375262) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 13798700558169410289718) (lf 140750642249750) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11745222791) (lf 112161125400640) (lf 11745222791) (lf 11745222791)) (node (lf 12027664485213765386246) (lf 8265105209906579554348) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 138002668650576) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 9003056034351061729318) (lf 17248952545) (lf 17248952545))) (node (node (lf 55528357404677) (lf 79169132609552) (lf 55528357404677) (lf 55528357404677)) (node (lf 130306960629957) (lf 9298113886230101524552) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133265261412394) (lf 90165859352584) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359035) (lf 1153051260267364422) (lf 3359035) (lf 3359035))) (node (node (lf 11142112669538808283150) (lf 138550143057966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 1130531059214909452) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1071953477733564428) (lf 16040911023) (lf 16040911023)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (node (lf 4362592287) (lf 1008900880973791272) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471756) (lf 138001998282822) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2105589) (lf 8707610890496253411364) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 1144026466477916236) (lf 11879456909) (lf 11879456909)) (node (lf 57729796874311) (lf 8265105211006091182126) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 17180590107) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 114361021169744) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 10603528222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040648847) (lf 137998104625160) (lf 16040648847) (lf 16040648847)) (node (lf 68726792233005) (lf 114361021104136) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 1071986461069115480) (lf 3293509) (lf 3293509))) (node (node (lf 97318524526737) (lf 14362001462) (lf 97318524526737) (lf 97318524526737)) (node (lf 134154714497220) (lf 1071941932995690510) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507192074449) (lf 140747017994254) (lf 132507192074449) (lf 132507192074449)) (lf 3277173))) (node (node (node (lf 9597722763) (lf 3624206371) (lf 9597722763) (lf 9597722763)) (node (lf 21475369022) (lf 918844280247222312) (lf 21475369022) (lf 21475369022)) (node (lf 17114587295) (lf 17181311131) (lf 17114587295) (lf 17114587295)) (node (lf 114852565098911132447113276) (lf 936838888352776228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47832447049751) (lf 9664118800) (lf 47832447049751) (lf 47832447049751)) (node (lf 128106595147973) (lf 1144030862041055284) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 140754334613612) (lf 7986864231) (lf 7986864231)) (node (lf 3162391) (lf 140753059053672) (lf 3162391) (lf 3162391))) (node (node (lf 3154485291) (lf 426024) (lf 3154485291) (lf 3154485291)) (node (lf 62127843385361) (lf 114359611817992) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 1062958370958917640) (lf 130307497500845) (lf 130307497500845)) (lf 3244369)) (node (node (lf 64324987297813) (lf 123158724870216) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145734) (lf 90170355646486) (lf 135254830145734) (lf 135254830145734)) (node (lf 8892402629997261095088) (lf 140747018534926) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3383707))))) (node (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 65424633258007) (lf 117661435084876) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 138004279394326) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896691) (lf 936838887815544852) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217674757) (lf 112163272884264) (lf 42334217674757) (lf 42334217674757)) (node (lf 680003) (lf 1144024264971190312) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 1130517868833275972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 9076734923155465437220) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302683) (lf 117657408552976) (lf 1302683) (lf 1302683)) (node (lf 1044949476249747652) (lf 139646432968758) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 140753998577782) (lf 3440927) (lf 3440927))) (node (node (lf 11611234443) (lf 14227767336) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078755344) (lf 138004279394312) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9298240007368015970476) (lf 1107999865461932040) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178841))) (node (node (node (lf 1335443) (lf 1335348) (lf 1335443) (lf 1335443)) (node (lf 1548467) (lf 139653010145376) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 140748494503958) (lf 16980549845) (lf 16980549845))) (node (node (lf 25840603766799) (lf 1008901984982138926) (lf 25840603766799) (lf 25840603766799)) (node (lf 117111478853765) (lf 1080958476085526572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 1044943975603830854) (lf 1892581) (lf 1892581)) (node (lf 9445881521099197104318) (lf 140749300875302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 9371720687753653223440) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 1144031961552699456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960348811304) (lf 114354578161672) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391789) (lf 1153055658179723332) (lf 3391789) (lf 3391789))) (node (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 1130494775330652172) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 792711609138135052) (lf 16175194347) (lf 16175194347)) (lf 3539297))) (node (node (node (lf 107763146522757) (lf 13691805772) (lf 107763146522757) (lf 107763146522757)) (node (lf 4362575925) (lf 1144001175226941470) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 1130531060959739942) (lf 6510321741) (lf 6510321741)) (node (lf 16577781975) (lf 1107999865461932054) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898509) (lf 954873077803057187) (lf 44531361898509) (lf 44531361898509)) (node (lf 13490512007) (lf 95661807026222) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1130534362313244752) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1153052357631524902) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 1008885487811166224) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707800064226900869260) (lf 8855392030659290234956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 882796790993436680) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 140751447720016) (lf 3375425) (lf 3375425))) (node (node (lf 97318524477583) (lf 13690830900) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610181) (lf 738675560569667598) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 936825694213242892) (lf 62129856946257) (lf 62129856946257)) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243487) (lf 3624304680) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 127555161251944) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 96768029818916) (lf 1024123) (lf 1024123))) (node (node (lf 1543675923) (lf 1008923977362178134) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852101) (lf 123151745286196) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1071984265065775208) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 1107999869354557520) (lf 3326217) (lf 3326217))) (node (node (lf 126455045701766) (lf 10603724830) (lf 126455045701766) (lf 126455045701766)) (node (lf 1071978771065127054) (lf 10402054152) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127639757) (lf 134152230699016) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260743) (lf 140753863868504) (lf 3260743) (lf 3260743))) (node (node (lf 131953275027628) (lf 13422362688) (lf 131953275027628) (lf 131953275027628)) (node (lf 48934106488855) (lf 137999849668628) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 792724803412082702) (lf 141303419347177) (lf 141303419347177)) (lf 3342711)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578646) (lf 139651667968076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549291054346960968) (lf 747687700647411739) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9224480056519836713138) (lf 11811880980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835723) (lf 131952334995496) (lf 112711552835723) (lf 112711552835723)) (node (lf 1728707) (lf 1135019264605519912) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1062957274601717828) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513899808129212) (lf 140748494929956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551816850382935736334) (lf 139647641436176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12175328511995280900106) (lf 1144026463994478646) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257831) (lf 96766418583560) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 1153030369411907652) (lf 3178789) (lf 3178789))) (node (node (lf 1417261) (lf 16912449576) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 138004682096648) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574827) (lf 135247849783304) (lf 69826572574827) (lf 69826572574827)) (lf 3293529))) (node (node (node (lf 1409359877) (lf 1597494) (lf 1409359877) (lf 1409359877)) (node (lf 1564851) (lf 86865042800670) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130538757407031332) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 140748628738070) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 4496818230) (lf 9731956875) (lf 9731956875)) (node (lf 125907840311429) (lf 1008900880973955116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 1071965573368102982) (lf 1876131) (lf 1876131)) (node (lf 141304359002337) (lf 8560226090190170095654) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368227) (lf 9371729694952907980816) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 108856348950536) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 8707800060372300988486) (lf 3359023) (lf 3359023))) (node (node (lf 8707709976289488486540) (lf 11677466670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8855446076609772716176) (lf 1130511268005314572) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192058031) (lf 738667310608580620) (lf 132507192058031) (lf 132507192058031)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 8389107765) (lf 9371864810638310735902) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130537658029604902) (lf 8389369933) (lf 8389369933)) (node (lf 17249001717) (lf 140753058463766) (lf 17249001717) (lf 17249001717))) (node (node (lf 1225023080250851336) (lf 954875282128011340) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8486466154191170060422) (lf 918829986595995694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 127553751547992) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 107763951403076) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 8855337954478412857360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027415751) (lf 9372026965513663807564) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930661) (lf 1044926379994693640) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 9076861048134287851600) (lf 3506497) (lf 3506497))) (node (node (lf 131403384938639) (lf 16107044916) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 138000521609230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 8707908114877520871436) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 17046683715) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 17114325167) (lf 112155286749224) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 130853696135278) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 1098975077108449316) (lf 2089211) (lf 2089211))) (node (node (lf 46732801122309) (lf 1144037461594194016) (lf 46732801122309) (lf 46732801122309)) (node (lf 48933166948361) (lf 1144024264971190324) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1130538761970434152) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 130853695766616) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 117658348077086) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418185) (lf 91269867290632) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 107758045659144) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244363) (lf 9076861061328427384936) (lf 3244363) (lf 3244363))) (node (node (lf 3691421747) (lf 15033172032) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 138002668584980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 1044931880103510030) (lf 132507057660081) (lf 132507057660081)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (node (lf 499739) (lf 138552693194836) (lf 499739) (lf 499739)) (node (lf 761883) (lf 138000521789476) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 1107999865461932052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552835717) (lf 878297596391964716) (lf 112711552835717) (lf 112711552835717)) (node (lf 97926681115943860034904130) (lf 1135030259721961512) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821457) (lf 1130538759554515012) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544365527102) (lf 9076861023945032040484) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841503) (lf 79168461406224) (lf 14966841503) (lf 14966841503)) (node (lf 1925323) (lf 918844280247222336) (lf 1925323) (lf 1925323)) (node (lf 16577781959) (lf 140746883694600) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1153035866970128452) (lf 3326245) (lf 3326245))) (node (node (lf 11068532857727317475340) (lf 11543167020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948553) (lf 17181138952) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574767) (lf 1108013059601661960) (lf 69826572574767) (lf 69826572574767)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 1597504) (lf 2483134469) (lf 2483134469)) (node (lf 1466539) (lf 1080950779504033822) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 96768164323366) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 127555160834070) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10671480971) (lf 139648916504630) (lf 10671480971) (lf 10671480971)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 140750777180230) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 1062940778773020710) (lf 17249050865) (lf 17249050865))) (node (node (lf 29140078370853) (lf 1080943082922737680) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 17180049416) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424565) (lf 140750776631366) (lf 3424565) (lf 3424565))) (node (node (lf 25841409253391) (lf 117659421818926) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 85221547114508) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 936845488912203788) (lf 17114718443) (lf 17114718443)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 14362894422) (lf 4764852231) (lf 4764852231)) (node (lf 1564735) (lf 9371954882630858309662) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 107763951951940) (lf 14832804045) (lf 14832804045)) (node (lf 2105591) (lf 792724804888477732) (lf 2105591) (lf 2105591))) (node (node (lf 11879456911) (lf 1080976071694614604) (lf 11879456911) (lf 11879456911)) (node (lf 57729259987013) (lf 1135002771931004974) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 130852286480472) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1044943977013116998) (lf 3482023) (lf 3482023))) (node (node (lf 56628540203047) (lf 9298113855443775946768) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729743) (lf 129752774959212) (lf 13624729743) (lf 13624729743)) (node (lf 62129722466349) (lf 140748628738056) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 1062977062656868440) (lf 3195205) (lf 3195205))) (node (node (lf 8781505959783715651726) (lf 13422362678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 1130531059349127182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363565) (lf 747675606019391502) (lf 141303419363565) (lf 141303419363565)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 918821190502998046) (lf 1006739467) (lf 1006739467)) (node (lf 175926223028284) (lf 116553870213160) (lf 175926223028284) (lf 175926223028284)) (node (lf 14967038111) (lf 138005085290612) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675347516) (lf 1153029267752779812) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 47830836371475) (lf 94567664025616) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729796874249) (lf 1008922871206674484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1130534364192292972) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 1062977067220303976) (lf 3178773) (lf 3178773))) (node (node (lf 1333122667058085896) (lf 139648580960286) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 62127843418129) (lf 138001863180296) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 936857579513495560) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539277) (lf 9076897092324469669996) (lf 3539277) (lf 3539277))) (node (node (lf 16308920467) (lf 112163608428616) (lf 16308920467) (lf 16308920467)) (node (lf 122060220809414) (lf 138004682096660) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303419117745) (lf 936826793724870670) (lf 141303419117745) (lf 141303419117745)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 1007679) (lf 138552827412566) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 90170356072484) (lf 680011) (lf 680011)) (node (lf 16980549875) (lf 1108015258624950292) (lf 16980549875) (lf 16980549875))) (node (node (lf 918828891648401546) (lf 1080958479508570156) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 117111747322053) (lf 8264925065921484406828) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 936857584546742342) (lf 827459) (lf 827459)) (node (lf 141304358756543) (lf 1153056755543883812) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1843345) (lf 1143993478645350416) (lf 1843345) (lf 1843345)) (node (lf 59928820162629) (lf 1008918473160097856) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 936826793187459080) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863))) (node (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 1130481581190922252) (lf 16174948497) (lf 16174948497)) (node (lf 13503584177088541573166) (lf 140753326931976) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (node (lf 2056363) (lf 1008893184392478750) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 936839987327189019) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 936857579513495574) (lf 17114783987) (lf 17114783987))) (node (node (lf 11745353871) (lf 116559171977280) (lf 11745353871) (lf 11745353871)) (node (lf 12027736542807803314182) (lf 9298167914032467279916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1044949473161969744) (lf 1990851) (lf 1990851)) (node (lf 1157564759124345056) (lf 9076843010646034153510) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88255274378863047984037892) (lf 954842291477331984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 9298122893429356281928) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 1044925280483049480) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1153056757825585222) (lf 3391803) (lf 3391803))) (node (node (lf 11142328850567594852390) (lf 139649654702126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 1062934733606715404) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1098975075497836556) (lf 17114718383) (lf 17114718383)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 8523358271) (lf 1080958476085461032) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 114361021718608) (lf 1826911) (lf 1826911)) (node (lf 2007273) (lf 1153012775078117412) (lf 2007273) (lf 2007273))) (node (node (lf 14026940557) (lf 1144026468625399884) (lf 14026940557) (lf 14026940557)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 17181139032) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 1044949474571255888) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 94568603549726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978771065159878) (lf 85221680726024) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 110016382146554406048989228) (lf 11811880968) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342661) (lf 1099008059235991640) (lf 3342661) (lf 3342661))) (node (node (lf 132503030849709) (lf 15033172022) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 1130534357884059662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074417) (lf 6125057700878335901710) (lf 132507192074417) (lf 132507192074417)) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 109962102112296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 21475369020) (lf 954873077803057192) (lf 21475369020) (lf 21475369020)) (node (lf 1843297) (lf 17181925552) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8560226089090658467876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256777031044682629126) (lf 9664200720) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 128107132035271) (lf 1135030259721961524) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1130537662861443182) (lf 7449927751) (lf 7449927751)) (node (lf 3277079) (lf 1071986465498316908) (lf 3277079) (lf 3277079))) (node (node (lf 3020251147) (lf 442408) (lf 3020251147) (lf 3020251147)) (node (lf 62128917192721) (lf 138002668584968) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 140750776483848) (lf 139104127393965) (lf 139104127393965)) (lf 3391829)) (node (node (lf 11363464594523139899412) (lf 131954818023496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951430) (lf 137999849668630) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464107209818288) (lf 8707908115977032499214) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408255))))) (node (node (node (node (node (lf 155659) (lf 1335363) (lf 155659) (lf 155659)) (node (lf 65424633159703) (lf 123158993305676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977364) (lf 129752774836246) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16443662547) (lf 140748494503956) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 116559171977256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1614019) (lf 954875276826345512) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 107762542116932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131228) (lf 1153035864822644772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 123154966773776) (lf 1269907) (lf 1269907)) (node (lf 127556839325892) (lf 963880277192015926) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040927463) (lf 140754334695542) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 7674737355146901635140) (lf 3473695) (lf 3473695))) (node (node (lf 15772000427) (lf 14362001448) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078722576) (lf 129752774836232) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9298226494919463764140) (lf 140751447654408) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 548916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548459) (lf 138554572243056) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130534359360454692) (lf 1810635) (lf 1810635)) (node (lf 16443547861) (lf 891803990382395414) (lf 16443547861) (lf 16443547861))) (node (node (lf 25840603750411) (lf 116559171977268) (lf 25840603750411) (lf 25840603750411)) (node (lf 125907571875973) (lf 1135001672419278892) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 1153029267886997542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 783705503489703952) (lf 352291) (lf 352291)) (node (lf 100344827885064449117683724) (lf 1135030259721961536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960214593576) (lf 129749619998728) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457325) (lf 1153056757691367492) (lf 3457325) (lf 3457325))) (node (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178579089) (lf 96767426265100) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090799) (lf 140746883776524) (lf 132507192090799) (lf 132507192090799)) (lf 3162467))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (node (lf 4362575917) (lf 8265042151815214858270) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1062940781927301158) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421719) (lf 140751447654422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 44531361898505) (lf 963880282359513160) (lf 44531361898505) (lf 44531361898505)) (node (lf 15503909063) (lf 1008901980485500974) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 1130537660848177232) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1153055656166457382) (lf 3227907) (lf 3227907))) (node (node (lf 125355869642914) (lf 1134986279256588304) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 9298113888429124780108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930667) (lf 891803990382395400) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 8707908152260916215888) (lf 3408193) (lf 3408193))) (node (node (lf 131403519221927) (lf 14227767348) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 747682759824424974) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 8560226075896518934540) (lf 62129856913489) (lf 62129856913489)) (lf 3162479))) (node (node (node (lf 9740061023700435124228) (lf 16912449603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8523341871) (lf 109955995041832) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 138004279984232) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 1044931881579905060) (lf 1040507) (lf 1040507))) (node (node (lf 14161436819) (lf 1080987066810892384) (lf 14161436819) (lf 14161436819)) (node (lf 57729796874309) (lf 138546787123252) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1130534363923857512) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 140751448440912) (lf 3195149) (lf 3195149))) (node (node (lf 1035923583015338118) (lf 109961766567966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770662473870) (lf 16844505096) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127639725) (lf 17181310984) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 140753998102616) (lf 3293511) (lf 3293511))) (node (node (lf 1080961229026328720) (lf 13690830912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426915254295) (lf 11812429844) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 8560036925811680657422) (lf 132507057856689) (lf 132507057856689)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 89619861667856) (lf 1138821) (lf 1138821)) (node (lf 516157) (lf 117661971955796) (lf 516157) (lf 516157)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 127555160834068) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 131948912074792) (lf 95117487743109) (lf 95117487743109)) (node (lf 1613893) (lf 1144026463994478632) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1130533261996294212) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 8707908128071660404772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399830) (lf 6420178585559972954128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679563) (lf 1135023662652096566) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 936825693675814920) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 936856480538820676) (lf 3195173) (lf 3195173))) (node (node (lf 59926403915789) (lf 17046683688) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948557) (lf 138005084798984) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929839) (lf 17180590088) (lf 62129856929839) (lf 62129856929839)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 524323) (lf 2483101701) (lf 2483101701)) (node (lf 1564843) (lf 86865713889310) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 140748495478820) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 108863462883350) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9731956871) (lf 112161125400630) (lf 9731956871) (lf 9731956871)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1130534361642156102) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 8707800042780114944038) (lf 17249067249) (lf 17249067249))) (node (node (lf 1400995) (lf 79168461504528) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 7896125307828606435400) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 114354578178056) (lf 16175145189) (lf 16175145189)) (node (lf 3408175) (lf 1153035867104346182) (lf 3408175) (lf 3408175))) (node (node (lf 8707709974640019669132) (lf 109962840309806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1153011673955860492) (lf 17114734831) (lf 17114734831)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (node (lf 8389107757) (lf 8265096195010743402526) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1130538757541249062) (lf 15101305045) (lf 15101305045)) (node (lf 16577896681) (lf 1108015258624950294) (lf 16577896681) (lf 16577896681))) (node (node (lf 1225023080250834952) (lf 963882481382768716) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1646665) (lf 954858784151830574) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 138004279394392) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1044942877501489220) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 7822338300747308433424) (lf 1368103) (lf 1368103)) (node (lf 16040730823) (lf 9372081008709192351820) (lf 16040730823) (lf 16040730823)) (node (lf 62129722662957) (lf 1062940778772611080) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522881) (lf 9076897076931306881104) (lf 3522881) (lf 3522881))) (node (node (lf 7010555477762724118670) (lf 16912449588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 1130511268139532302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 1153049057351761932) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3342703))) (node (node (node (lf 9740205152083120300038) (lf 17047249022) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 17114325151) (lf 131948911968296) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 130853695873134) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 1107982276363206692) (lf 2056435) (lf 2056435))) (node (node (lf 1243039678052057092) (lf 1135039058432458864) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 57729259970569) (lf 1008918473160097844) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 140753058881640) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293455) (lf 134152230699096) (lf 3293455) (lf 3293455))) (node (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388905489) (lf 137999849668616) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1044942872669356040) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375437) (lf 1153055660595642472) (lf 3375437) (lf 3375437))) (node (node (lf 3557187603) (lf 16107044928) (lf 3557187603) (lf 3557187603)) (node (lf 135804116164807) (lf 138004279394324) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419314385) (lf 140749300678670) (lf 141303419314385) (lf 141303419314385)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 1335336) (lf 1138823) (lf 1138823)) (node (lf 1007677) (lf 139652204838996) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 882795697320525860) (lf 778315) (lf 778315)) (node (lf 64328208916533) (lf 129749620555796) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 774698310208405636) (lf 918828892922937388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97926090784102505085681668) (lf 1135039055815114792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 140750642962500) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457101795695841518534718) (lf 1153051257985663012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552459918) (lf 79169132494864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663115) (lf 1008916274136809536) (lf 1663115) (lf 1663115)) (node (lf 16577781927) (lf 738668406630367240) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1044942872669519940) (lf 3162407) (lf 3162407))) (node (node (lf 11068532865973856059404) (lf 11543248940) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027399313) (lf 17180876808) (lf 14027399313) (lf 14027399313)) (node (lf 69826438324271) (lf 140753058463752) (lf 69826438324271) (lf 69826438324271)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 13422362659) (lf 4630618117) (lf 4630618117)) (node (lf 1466523) (lf 8264916051025648255006) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 138000521805862) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 135251742343190) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745222795) (lf 139646432993334) (lf 11745222795) (lf 11745222795)) (node (lf 8412670172895966150788) (lf 9371864818334892130348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 140754334302278) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 140748629147686) (lf 17249050849) (lf 17249050849))) (node (node (lf 29140078338053) (lf 1134986279256490000) (lf 29140078338053) (lf 29140078338053)) (node (lf 121510062301325) (lf 7896161336625625464904) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 96768029392904) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1153049061244076102) (lf 3359031) (lf 3359031))) (node (node (lf 34637770711055) (lf 123156980039726) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 137998105247756) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 96766419206156) (lf 16040943791) (lf 16040943791)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (node (lf 4362592311) (lf 900814488306286632) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 138001864065092) (lf 16980353237) (lf 16980353237)) (node (lf 2023657) (lf 7674593222366639472676) (lf 2023657) (lf 2023657))) (node (node (lf 14026940559) (lf 1080976073842098252) (lf 14026940559) (lf 14026940559)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 138004682096728) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1107994371796418630) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 8855401004873196158992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845511) (lf 138004682096667) (lf 16040845511) (lf 16040845511)) (node (lf 68726792429645) (lf 107763951239176) (lf 68726792429645) (lf 68726792429645)) (node (lf 3227973) (lf 1108013059601662040) (lf 3227973) (lf 3227973))) (node (node (lf 8781505959783715618958) (lf 13690830902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960574963908) (lf 1062934733740933134) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192107185) (lf 891790796242731022) (lf 132507192107185) (lf 132507192107185)) (lf 3482023))) (node (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 175926223028284) (lf 123151745286184) (lf 175926223028284) (lf 175926223028284)) (node (lf 2089183) (lf 135251742646390) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675216444) (lf 7674737337554715590692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47832446984211) (lf 95667175669776) (lf 47832446984211) (lf 47832446984211)) (node (lf 57730333745161) (lf 1080980466318344244) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 1071984266475061352) (lf 3195157) (lf 3195157))) (node (node (lf 1333122667058069512) (lf 11543085096) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 62128917192777) (lf 108862053597192) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 108857557303304) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178833) (lf 1153056760375722092) (lf 3178833) (lf 3178833))) (node (node (lf 133052920774802) (lf 116561655005256) (lf 133052920774802) (lf 133052920774802)) (node (lf 135254830145746) (lf 17180876820) (lf 135254830145746) (lf 135254830145746)) (node (lf 9445818464107210014928) (lf 8560226076996030562318) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 11543273516) (lf 1204363) (lf 1204363)) (node (lf 417835) (lf 139652339056726) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 1044925283906158628) (lf 1007691) (lf 1007691)) (node (lf 16443662549) (lf 96768029392918) (lf 16443662549) (lf 16443662549))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 125907840344261) (lf 94562295382060) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 1130517868967493702) (lf 876647) (lf 876647)) (node (lf 9445881521099734106334) (lf 936845490657034278) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15033680016) (lf 774698304234946576) (lf 15033680016) (lf 15033680016)) (node (lf 44535388872717) (lf 1135019264605519936) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 1044913185854963720) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 1153049061109858372) (lf 3326247) (lf 3326247))) (node (node (lf 130304007577765) (lf 117659287601196) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556937) (lf 85221546557452) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541540398) (lf 140753461166088) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 13690830883) (lf 11074117765) (lf 11074117765)) (node (lf 2056347) (lf 1144001175226859550) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130517866820010022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577880279) (lf 140750776483862) (lf 16577880279) (lf 16577880279))) (node (node (lf 6420178585566483398790) (lf 123156241842240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1130531063778312272) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1008885487811084304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 9298167929425630068808) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 1062939679260966920) (lf 15906726091) (lf 15906726091)) (node (lf 3440955) (lf 1044949469739286608) (lf 3440955) (lf 3440955))) (node (node (lf 11142328842320922066958) (lf 442420) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8929188018558074372242) (lf 1130533258238197772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 140749300662284) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3391851))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (node (lf 4228309039) (lf 1135001672419213352) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 138002669371472) (lf 6510338135) (lf 6510338135)) (node (lf 2105577) (lf 882802294994272292) (lf 2105577) (lf 2105577))) (node (node (lf 114910844559501) (lf 963886881576763476) (lf 114910844559501) (lf 114910844559501)) (node (lf 57730333745223) (lf 9371954891426951331886) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 17181925464) (lf 15638241477) (lf 15638241477)) (node (lf 3227913) (lf 1062963873080770640) (lf 3227913) (lf 3227913))) (node (node (lf 95668720124038) (lf 95668115193886) (lf 95668720124038) (lf 95668720124038)) (node (lf 999913480043151502) (lf 137998238859272) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104396091627) (lf 127555160834056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 1108015258624950360) (lf 3162439) (lf 3162439))) (node (node (lf 132503030849681) (lf 16107044918) (lf 132503030849681) (lf 132503030849681)) (node (lf 134155184283844) (lf 1130537656418992142) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419363537) (lf 7674584203072756809742) (lf 141303419363537) (lf 141303419363537)) (lf 3342709))) (node (node (node (lf 1155085) (lf 109955995164712) (lf 1155085) (lf 1155085)) (node (lf 565315) (lf 963880277192015912) (lf 565315) (lf 565315)) (node (lf 53332555800657) (lf 891820488761327684) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224653501) (lf 8707800041680603316260) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256777044238822162438) (lf 109960827043856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 128107132035269) (lf 1135039055815114804) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1108016360619688046) (lf 7449927719) (lf 7449927719)) (node (lf 3326231) (lf 1108015262517346412) (lf 3326231) (lf 3326231))) (node (node (lf 7181017131) (lf 524328) (lf 7181017131) (lf 7181017131)) (node (lf 12396716473473078755400) (lf 10402594824) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368016167116) (lf 114355115524104) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408215)) (node (node (lf 11363716799950764785700) (lf 138551887888456) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332287348821) (lf 11812429846) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464106941382832) (lf 9076861011850404134926) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p27709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a85ac435085e0fca037c7550fd6016c03750b3844e073a858c7e90df542be21a83f2a1430a1c02090a0a15b06cc2cd50ab861e0d8a3c3c755078e1fac3c3840ca15314e42ae50a781ca03fa852c1c51fcd428e25984b5004d428619f82b2a13f012c0364331867a0cc421f509d87de10fa0d0c1a100d9426e238843ea13313f415e50978c7a130284ac04f0a01424e17d85348fc31d0c3f2475b8fd61ea425146cd825a059230cc031078a41ec30c86cd0eb501c63f487e080df1d8434d400180de000403850918cbe3a1a810d0210ea9423e018907aa11b0494281820702b54226092850502b51406140850107c60afa740cd391cfe0304844816d00ca398c72b8e8100c239dc27b82811c42011c73d83e5057e1d9c3cc87bb0a3d3a062e085c303d2071c7405089a112422e17b8e7aa113011c84480611cae13e4702802d00da1b943a187bd0a4542260d08e7709ee011c843c3fb00d906860168e04833706840cd8240a10b3ed43b05083896e16fa04dc1a301360c6419f8e7300620a62840c00d002e131473f84c9034639cc19f809aa0ff1314291507da0261ed283dc27f09a60f1414d43fb8dca1d0c3b482bc85770a0415d43f987f210b41fd507987660fda83bc60509d2130283ac3c7053541ce018806ca0e3081c832506f8a020fac15f506da0ae013c835c7bb00da41a63cc86e2a0cf014403a800aa0cb049483046ed8fc61bb2831d02700d9418627c805702b51c6e38d905f8f9a1bf282ec47105820fca7d9c0611f65416e23a83f69f7711dc2d7869e95cf09b47dd4a9f954e2b9c1278a9e954f09241228247154d0516095803f028936ee12d846320091626187835e8b0b36e46da85c71b75129e2c484a70b094166332844d01063ffc2ad81970fe71fcc393c7d70e4d1cae3a8872aa0af13dc291505582f607020a6c4ed0299414e03d809682cf09ac0b35051897e009a827c4a5094e16fa826c4e5067e1622400c1c10cce2002825c7430f7941263f4875f057904f60918035031e04f2823c07b017d411603d809aa0873b7c77085c31db94106096851702cd40fe143844f08a20ada81ec20d20771ffc39cc7e70e7140e603d8098a06f042404c5035876a1832819c12f030a009a818c6990b7d4076027901ca05f006c260469b8a0a0af614082bc8393072434d85bea05b0a0402d82bea0571c443edc7cd0fb540a609685130981409e38b86daa04b11b41af502380d61c3e38790218fd61b7280fc7170f69407614082bd00d6406e3af87e90db5406611087450ff61cea3f7c25904e91b4e3f786d30f3a121280bc2490ce9405613f8298a0271fa43af5011885610f41a1500f824604f233ac6650ce94036332824d0ce9181e3378606a01709fc26482e70531181e303843ea01313241758522a00f11d408b40a188f609bc352409d813a003c05050059ff21212801c455053a0d0a7f0c2591fc14006314862109813ffe127855b0cf13ff6124844708be3fee2438ff984f20cae3d087a30e990c9e193841106553fde221840509013fd633584570c4a1a3a7c3c44d0aa23e1a346c4590d193fce18a867108ee16d4352822f0a853fc6335868b0d1a181427184c09fdf1b74362c00b0d8a1b0a7f6c66d0c7a1a8c216860c9fd7121c34a8fdf9ef61e6a71ec26d0d4d376626f82ae9baf132c09e4dd580963754027804d1c4e38bc0248dd7038a032471e80c11c7e17d40f44dd58192012c0268049008e37547188e291bb23ee26eac04b009a01247ef8dd487a70f441e9843e9fd311f408f4fe7825a14340b1449b8c76126c2914fe588aa0d1a7f1c28905fa142c1664fe1849209e2353c66d0d4d3f7e0238fdd825a3eca7ebc2871fad3f6e143812b0086009a7ecc3b3087d3f5e15b838b05692f76272833b056d1f7622a843e8def1fac37b47c78fd21f1a366c6cd0fb92f6e5ee8bdb087d3f562768043056537561a88dd49fa7125408f4fd18f0e1c563f5870e8da31b4438a407d821201f27e7c0c1023d1e2e3e6878a9e0313cc27a8f009bb337640e28e289f931144187838d06853f0e1a88fc88e033f0c3804fcd8b16075236cc7010db21e6c2434fcb888e27fa7e4c34f03a93f1e08d89649f8b02f40ea4fc38ff61e6a7e0cc5d06a231627dfc45507ad3ef67d784869f7719b423b85bd0d493ee6096851902cd1be63e686f88f8b1f8c3e24fb78cd61a327dac7eb0ea93ece28c81649f631f143f187568e4b1fc43924faf9f0a1e723c0c7a30f013eb63ad87990e253eae22c83489f5310247d3c7550fd61e1a350c66d0d413e963aa87eb0f6d2b2e12e826715953e8e29e85808fa31f442e647f9830607423e8c7f90ff61f427d0c2ab07bd1f562e686d58daa1f527cfcf7b0fd93e76097813104813e6e0c181ac9f3319ac128857d0d1d3e3612b8f8c9f2f3e3c13a4f958e8e1cce3f887329f270a2c146843e8fa71f4c2e84f91849227fa7c7cf850e8d3e360f6820c9f171c3438bc7e90e2d1e9e13d820e8e9f09d436bc6d70e9d1b0636087a70945200634a88010e631f5c398472d8ff61cb27c4c3b307b13e1e2e686790fa71f4c7c2c7f10fdd3e0e081825b04f204447c0c7451eff1fec3804f7d90061c263d187089ef71fec3fc427d84f209ee3fc87fb0e89083e13e820f04f5122e081846304b6043a244c48b081e12227bcc31506b9) (q (ReplayFast.packedGroup 6 0x1de601b831f0ef1416624287410f391de61c187790eee3ed480990589cd7171c73550cd83161302865c42d086a0d8a0b3c167217518ee1f3863aa18710cc21e835ea17f12bc2bf50bb88f2045a85bc751214f3e9428f50a5863a402a292c525070542861e38408852f0f1c14b5099861e0d02848c5e103d1140628083e32121057638e815ca12b13142e4851ea1231d943c5840aa117081c1f390b68f0f1e1c3a85089a0261a6a840cfa70529375e01b8dd6a0ff134c14d50779cca0f9c73750758dd602aa363c6c701551bb626f82b28d8f1bb43634527861e0d0a292c77b0ead126629384990a4941be3da851ea0db13946ef506788f6045a189c31300f9306e60c8c1b087d418618f9014a0b342ec80a503589b6174c29a4fff8e8a09da7d0ce73099200ec3db8fb505353e1e7bf810e9ce713242904e3d8a220b326ebc31f20151fae3f5869a8ff7139415947f1885a10d41af47eb8ed21c7c0ac47e9838e1f9e28981628f7f108c3df47e388da1622005c6f900151f5e28c82cc8f83142c16647bf884e0d7a30cc2ed0c311ece171906c8f6319947c3429984fe0a623d7c24f20b11eb61438e728f570a1c83b41c98bc207223d1c1231bad1e863328ffe8f3311547d0410d82060432088c103022119ee332867a8283048c0a0413f824604fa14ac27f05290a5e13f8296821f040c087415d824a05720abc12502ad0afe14082be82b304940ac46978cce1a5a349c6670d2519de33286768cf3199433c46958cce1a523a8c2eb1c791c2e3a8870a8ed71e8c3b547738f461e823a1c7a30ee51b3e3a186ce8de31d0c37846e58e861b92365c7990d951e363cc878c8ecf1e643b346ef8f321bba29dc7d70a751c863eb87208de71f5c37947358fce1cd23cbc7f10f2d1d063f887408d931fc436447718fe21dc23b6c7fb0ed91cde3fd8736861b1f8c186477b8fc61dea39fc7eb0e7d1b9e3f586e68d7f1fa435f453b8f8214ea3cbc7bf0a7513663d984d889471ec425147958f5e128a3c9c7ad09451e463d584a288431e5c210476d8f2210823b5c79508411d063c98420861b1db4186473f8ed60c32110c73f04411cf63a082208d931cf4110400b8d92002a363c6c700151afe35f800a8d971b2c00546cf8d9e002a803c05521313f5602d90889f770b8484a4167825a059a0a6c12b02993e663379034827b134409e4e878cda3eea34dc05b0d353a1608290068d1b19ac3464bdd850e2f726ecc2871bb103a608380e88c1b19bc306469f8cda1a7a351c66d0d451a9633686a482c704b40b14161825a05820a5c12b0295051e0958146829304ac0a4415f825a057a158c28705610ade14382b68a8719c42a1468b8cd61a2a344c66b0d111a1e3358686859b0a2416641f7826207da1dfc28d077d045e08281168d1f19ac34742b3850e0aca157c287055d3a0e23b90909cff017485240a18cda028273ec0611f7139ee1438fd49cef11647cc4e73866a0aca3dec2eb0f7906c631286bc82b713e4092877d02b506ae0d582270361398e21383629caf170c28f471b80ae0494853871b20c11d7e175875e9c7b00ec3af4e218a7a15fa702c4e521411c7e3a1871e853300dc04182989bbf0c3c1a34daba03e148269cc53d1ef11f862398e3c8f7b00ec8048fa50ebd1bfe31d87e10dfd1df680f852281371b143b040739a7243340398d391cfa05b472b8fb301351d560d980aa8df704b428b81608137388404d8e048dc711e40b2c30f06b9026e73e8d391cee01cc0b68e57025a398c0b2805d01363a1428b90d502c1026e73e8d3900e605b472b805d1bbe0034171828120de0fac3b090bf0fd6030c3aa809b1b55059669c8e7d00e605b472b812d1cc642040b246c3825a432a039cd391cfa422c03941a18fe21df2039cd3920ea395c0268e051c42398c69c8e7b21ba068483a8e571cfa13e486d8e7321a61b943a187bd0a4614942e083e10f1e430c741907f1cfe3a1c6d581250dc61e6438e81590366127436d87e90df61b743f586c3005a039400580fd20ce01cc0858ddf00be437e06a80bea0eb3ecc0d0475f84fe132483a41a1a1ba0f8469c8e7d1cee0a0427b804f057e1d7c3f486db03414136085811e9d0f3a1c82650dd9c42437472b8d390096068473e84f90dca1b8c3a187990f7a1c742919071098e3a143288e82a1bb39ec73e851b1f6639dc18483e514fd433e14090cea1b700c48359008a09b068c82650d9824a06e40ac429b84fe0a6a86bc12502b543560e38360a103057c28981c506c13a06061806a813703047318d391cfa005c840809b1d011f9627b82bc893713e4092815b0e3e1d0c3de87e50935434e016806ca1a302dc01350cf87ca0afa866c04b1c41432e28b8164a19314fc21f50c79f4a415a825c6e52096148284ed04b0dc942462de8e3c9fd740840364e7da12239f21f8c3f121390d661ac843e8f5314e42cd84a30f921fac3d44007800e02aa1b2c4611fd50d861b0842f06c91f3605586e98fd21ba23e5c7e30f951cee3fd873b04411bf637e87cd0dc1431606d81aea1870f2420450c188da125a85fc02d217342e403450bd89b614f42e98582a177126415e50b98dca1d0c3b482ba9d0f19f47434fb3825a3eca1efc63b0fc21c7a1edc3db084a0f7a85bc0e5078e03fc20486ff0e861e3a15ac28705691d8e15e80ab0dda) (ReplayFast.packedGroup 6 0x2043cfdd1b361eb46e8802b010e012c03687cd1d2a0a5c7b686dd1f6a1eb46e887551e9a375c79080431b363dcc0438fdd00963fac261814a9bff010c15a47558db61ba480987171b36012c7ee87ad1ba2021c7b990491bfe401c03a80c305323ce47608fe70a321d540b150498db6404c7ee8f73052e3db42798351057a3ce23e6cd9b00963f743d68dd11ee60a5c7b684f3010e132c7f58f4d0f9a3ce41fd80871fba366c3d68dd1009600ac0364feb805613cc06485c7209601aa3e6cd9b0f5a37443e682971eda132c6cd804b1fba1eb46e8802b1ee613cc043806b0dba1b6c83487150dd21eec3d18521031a3bfc2e083511bfe01d405581b301c2079a7eecd9b052e3f747b64fe7852e3db47b98d9b00c2017c7608fb91bfd1f3606187cc8f5b0a5c7b68d9b0f5a3f7617b8f5e8df31be409f47ad9b361eb40258e4e8f5b0a5c7b690fb1d2a132c3d68f7309e6021c6cd806d0dba41a438a87bb0f4614840c685c10b8e3bfc7a680df03d53ee60dc90c69eeb0be42cf47ad9b3600b470e4297852e3bfa36fd0490e19167e02087ac86b3137c883435586aa0d622cec77b0dbd127e2ce849f0b3d1b9e26b9014853313fc01580c30dcd0a5e04382971ba2366c14c8f4d22023d7c1798f7509be3dcc8738f390a1643fc29a4f759e9a37446cd8f21068a0ba487a429985323d7a26ec2d705790a666cd8fdd1b360a5c6e8802b1fce021c14c8f2109be443c278850b210e3ce214ccd9b052e37440158fe7010e3fac7dc8e9509ae44042f98d9b052e37440158fe7010e41ec87c8f750dba137438a8535201e142c14c910d1e7144067dc8e95221244047a65109859e366c14b8dd100563f9c0438f73019201ac36e8fb520c24424790506189ae4182880c2cf22213ee66cd82971ba200ac04391011f7213c42858f391fce421c6cd4fb989c23ee47a685f30a6a3ee47a691012223366c14b8dd100563f9c0438f7305fa3ce427e9086a21b3dcc27e8d9b052e3744015808720393ee68868f212202366c14b8dd100563f9c04380c9063e01ac36e8fb5202a134c7dc510985f63ce427e9108a21f17cc17fc2ff0a694436270910b8086052a884c02b01924072880c4e1221143f6188854292330c7c06a8918a1f3366c015806d00ce0ba416b80c31e9a1f3479c4fe79b3601340248ec11cfe37fa7eed10905da3f7214bce1d052e17cc06f81eb1c9e067474a818d1b3600b47af808701ca19747ba84d5079207ec80786f98df203c214bcf4d1fce3dcc6cd8297033a3a5401790fd1d82143473f90631bfe3ce406390f8a1fb366c7a68fe7052e067474a802f031a021c026806d1b3600bc36e8715201e13547dcc65d1ee90a5e14b8fb91b3600a401781491d290a5e7f380871ee6366c25284e11d2a00bc14b8f3920c63b0438f8dff01a64402831c0610d993f9e6cd82e922123f7626f8f209f733ee487e8ec09f73021c7b98d9b009a13fc38f8dff01a6078c0d9906302b11c7e27f804d018e1b9e0dc806b0783409c0ac4297810e3dcc6cd804f09fa407415e80c1018e1da40f18dff0e3e06cc73f81591d81021e7b98d9b010e00341e08f6d0dce0a5c6e8803f1d2a05a4760850d0d991b9e77f8fb90dce3c827dcc4df22111b9e6cd82ed1ebd0a5e77f83c11eda00a40068d9b0dce3b040b484ff1d2a010c7908e1d052e3ce46cd81691d2a010c79080290cba3d7c7ba907b0ea6404c8678e4e852f366c14b80c901863d343e6c3511bfd0a5e6cd804d00d21b7436d8fb50dd21f346ff83511e9a0c7c14b8f5e8f9b366c0268075037202aa373cd9b1cfe3f9c6ff81b3009201d406180690f9a1b6a1e0c00d1b3605b40b78ec11dfe3a54021803f1e42374417783c11e72366c881910b1bfd0f066cd816d1fba3b02043cf731b360f046e880870dce3db40b682e31f723b02373c6e71d2a138477f91099ebe0b3c6cd82e105e63ce47a6850b21c11b9e6cd81691d821b9c7dccfb31e711b9e6cd82e11ebd021e6cd802b22123ce47dc8dff0092030c03486dd0db61b9c37480871eda05b47d98ec0810f366c06180750092021c74a81691d8201843aa8fe6810f142c6cd802b09c205240c680870632441c790831f1e9a0bf429a85f31dfd441e17d82b29f73366c7dc91071ed93dde32f8f769f73017c6cd816d1d823bfc0e28fb8a213366c8818dff22123db40b68ec11dfe0174885c1c502bd44266cd91079dfe39fc76081691d2a4416270814aa20700ac06190f8a1cf13f4027802b019243dc15e43c19ee6366c87d8e9502de05a40178f6d1d823bfc73f850d1bfe393c36680611e72439c80387610eca3ed43c590f9018e3d34873865d1ebe3dd41f2907b08123c841e0833505fe0ac2873cd9b059e0b7416b90e6a1f3012487c510183d643fe2f88f76a1fb14343668e7f00c20d8406f85f303d543ee77f819d028943e680390f7a03601a287ac31f14f5421618c82bd210a4052879c4eb029543c621183f6a1df13840a450ed8766426a875c4551bbd43a61e3829aa1cf3d3479084df0f594396276814aa1c708bc0d650e18be614d286ec19d0291026e072807500660a0404d90ce8e2311c41f946f98df21c4286dc70d027d431e27c816d02b10d2e026816d21a50d161a2842706950a5e01d82968fcf13248638dd6839b07343f350cf80b2433a86ac61d0981))) (q (q (ReplayFast.packedGroup 6 0x3ed405487bb02aa435c832850319c2195c043415582aa081c043865719c2375c64690e51846132c29150e5808643928c0c2f319a145fe167806882af197c67c40a9824a1ba438b815902ae02a425080f30d7d45f62348110a2f7311c0b68ce0a2f30c1453d5177898a05b42905175887a10cc73e835ca2e710cc215810501aa125c08f4ce59f0209da612cc6505c63162393c7270e952f46612816f19c92ec65e88bb1018603145bd4bb196b2031c5d84bd196ba2e6c0648bd0a2e3041408f516f986605b4632516d96ee0b7c5bf4fd3972a03c60828fd28017002c07851618a2645828b5c4db0a6945a632183f2a2cf0f947604b9f805a2e7a8b2c297174e45945e580c316e14596006805f00ba2dc462c8c3317fe00ac63083e51d8205b40b48c65220a304a8b1c61d0c19458609691609ee711a47b9516189b608dc21c853d0982197432b860ca2bb3e2c0ac50a1805e00ac5d148c9896e161a3b1c0550ec50a5e8ae85db18ca0bfc630829722c62ffc08381092142009c143828918b20c1c1f288c8a1434284632515d8bb6319414b8107086604248ae8027214304ac0968c13186605ac40b429798c2176c6328ba7086610e48b08c330d8631dc5ff83f7052e0b3c16f87d718b10a5e1f3829716e243dc083810902de304c7ed8c5517ce0d2c7d390a0852f43dc14b915ea2c70b3c17582f118aa317479cc4e51e7145868b082f716e145868b084f921ee2e9c291829780521eec834829716e145860b68b70a2bf13d429150f78992132c62a80431825428e0258bfea0a3041c08484bd20a13ce619982b2912b041c08490a290f343dc7dd461989a61862257c4af0b0d211631283d88bb7197c63d42ff847608a40d682ff18d22e9c43c8c5516e2010c6098029047608c463085db05c20bcc17b8c5918ba31941a8850b1f862f2c02480c3108a05a40b18c328bb72dc463080431826063c01484330872176c0b48c330d8631dc1fb8bff07ce267a2edc5db027921e65d38c69087a10ac21c828f06460d245f38c6107ae0f1c5014001859e0002422c13d1e721c4a2edc71320d20a5a2b6c463229d0bfe42282ff045208ec0d6843d020e08c42158109020a31a45d38c6d182622540c7834706920a1c013812d03a230cc2b681b917960e4405f42ff845208ec0d6843d020e10ac0848c69174e2114609818f112a0d1c1a48287004e04b461984b5095a21e40b58c650bb60bfa44acc13031e041c0848895064631541438027025a30cc5b8816910f121165d38c69087a041c215810902563f6c013834918aa0c8c422489984b609da44ac1070212225c44c80268adb041c08488951126009a2b0c5610ada13028aec28d05120fd28adc4e509c60f528acc44721f1082612b820904ee1d2639c8748a2af04bc09681cea2ab0ecc1eb51538ad6157c2605151886a10bc1fb514f822206663808484832b06641098194a29b3dec7bf82690e6a04442c580a306cd452e23890af06cd45261d9914788e20b041fa5145871e42aa522c46108c629128a1c30f0691450617482e71b2d44fe78a8d7305ea3c7a89ec4a5095e161c2fd513b848e445272dcd3f1d1e05b472d513988e20b241b341d78c8611cc35141d383ae08bc0e9513788e20fda89ac6af0c863a1a899c6431d0544c602f82cca25b16c4896512f8d6e3eda896c26d0d4944ae13d8692a2531cb40dd512782f61eba892c3bb01d1448e21283f6a2433ecc1b0511f8b2a1cd613484690d290c5e39a81fe80fb0c5c03e47d186e21f42841c4b12105447622686789f9b028c7e6511b8e761c8c0c9511989ce051a240c329082e120288bc21f03fd44560bd81968f4311343d05113862e02b403e51118d961e52887c56f0ac61302886c25d0d25442e12686150ced44060479100a213060c0ed80b30b7a09b40ea51078b2a1a52880c089004d43fe27282b4a1f73e5c33b50f984ea43d67c78678a1a7094435b909388a61a2a790cf2106491c1639c8704a10f144c0b0507f9ef61a52825c3b701d13a8e0b48ea28297069c273814aa0930ecc1fa503b83da0544349903b041540860a8820aa03716543e84fe785920fe2696c4a91a591ec61ba87b09fbb15cc7db4fa98fea1dcc2404f77812606b23e8c7d10d291fce3f981929ee709a43498f7d02213db63b588029ebf18e43494f4d83da1cea3c0c78110053c863a187f49c4f13ac0a34d4789ca069c0c3857e9a5b12dc2bf4d2b89c2051a02cce271a5a016c02c8d2a9a5b389c6a380571a59389e025804d009e389a760c04d05c21414036901b057d0a6e1e3803b1f520a6a74ac4df21253876265802f0dba1b6c38a87170f4604fc863824b02f61cf214bc29700d91cf627c804d218e435c0f6825f03821cc439e4d9b8bb614d23afc02d21a640843af41cd879641fa0dbc05d039906d6265802f09f2012436e86db0e2a1c5c3d1813f218e435c0f6824b036a06dc39d8723032d0d2e01682ed21d1021e70e8f771eda021c7608f5f1b360bdc1a5802d0dba3ed43af8f211d2a3ddc7b680871d82366c7af82f7069641a43dd84f902da148a74ac4c30996442c74a4dff89da37fa79cd06900cd3bfe02082b0810f021c77f4e8189da010c15b4e4f8e8e09da6e8c02b2039021e0438513038e05823e6c02f00d9021e0438e4e8f5b00ac0248e808eab03540f442979baa) (ReplayFast.packedGroup 6 0x407462c469980562e9a1fdc0df07f6316211bc433046208dc21c860d0cfa1a8a1fdc297008e459404d8c6505c613dc6e884f705c6026c5cd83fb0db50a66264901481bf1a6414b806101be017c006809b01520d3c3d6829918651eb617c8f38853331b48508297008e459414c871d20d201ac3a8cc6505de315214cc4ff02b206e45e540df852e017c0308047013602a434c834f01be31b462a8c33179631945d382ef0531037e17c80de8db701ac3d68b9e8d3308c414b805f047601840e7801b013602a46198bcb18ca2e9c5ff8c5d09f200ac17a871f0f5a31b436e86db20d214f42888fb50e2e1eec6eb907118aa31dc3d58c73098e14842e085bf0d3231ea21ecfbd0cf103c67d7867881bf0ccc73d409b8152026c2ed8b7122de03c406c829700c2037a078cc6502de304a06fcb710bb6309462c8c65214605bc27b8c13057a03643b49165174e1b94015806881b300fc48c409b8152026c3a880d901e2197c5eb40d9887a10cc06c8bbd16b2195c5aa895716b232b45de80df19aa10f406c842b086610e45ed82cf0ea203c4850887896b31fa400e916090f301245e08cff018621e2078c4db01e1255e219858b177a036421e895716ab0bf41b1495781b22d5206fc1090346255c06f830300820cfc04f4b55887a10cc2c5836692af068c5aa809d00820ce418147518cbe2e5204dc0a90136139c078c19f028d026e21e843316da1d445b48b8302462d6406c809b01e21fa4070836281e32db43a88b8316d2048c5ac809b01b2018407090c281372d9406c8b5d00a22dfc04d8b7f16ca10cc21c86c30fd22e441fb8b8b07ce2e542f580f112ae171c5bd40d9a04e017406c4b5981822d645ae805d170d2d660608b590346300c5ca4b59814603047e98bb0813700340308b5516ee45b45ac84f701362d823a8cb6d17e21d445d1800d00ba2f4c5e280c101862d545dc4bc596da2fc43a88ccd1746018465283e505c2307c017804b21712e8e5b68bf10ea2307c0178ccd009610cc21c86c319d60fdc5d18bc50db601a416782e10fae32925e2d0131f763ecc6524007800e03fa5d1cb6d17e21d440608b8717a6030c0638bb9197a068c19c809c8ea305bc60e8b6d0ea20bdc21e843308722f8c00680410d861fa45d183f717a22f1460c8e7d0fae071417c8362978b439c8818073178a036606c8b8697c7012c0b78c1d16da1d445f1802d050e0bdc096843d020e10cc21584390212301c0138c1b00ba13dc5e990cf0ed21b9403480c101862d545d1475182de30745b68c1717c60bdc0b7843d086610ac21c8751078e1d4c3ac90130f162fec61586c30df6018402e81c718362f4c8038bd097f70bdc20483e717f5300e2f581ea96ab04245aa4bd7985e05a46284b6d97ae2db45c14bd397a605bc5e24bf1980605bc5fd4bd797ae310c0b48c1e97af05b40b78c0e96db2db40b58b68977b179c286916a970f042408281c5017d2d560d180969233139c0d28148912b0ce481b46f98bce136c2c141b589aa07ec37c40a998d202a466080e10369223627090e0836b03c467c41579f16403a080c04f0ea6404c26e40a9970e460444a828701522ef40208bf1180e311c5c3891918d222345eb8049018e055c611802f16aa0404035871f036a33cc67085110bba3a52603c107021204b40308026912b22545f8c88d086610f41b4835e912b055c6118c8d09ae00f44468bd7112a03045c382e90092246403586dd1f6a2fc41a58cd0923322340ab8c2306d210f4219816918d2311c0308918912b0da4215843d068232344468bd702ae308c0548bbd047608a421982ff206e06340d4800d170e031c1748049112a05a462389198fd20d8a44ac4d7007a408c807488d82ae308c0548bbd06d204240828c6901a60bfc0c6889500be223405f8c8d0366072c0e2803d09ae33cc62384ff170e05a4026915d201d22560548bbd18d2034c0ab8c2306d222545c3805d188e05a46548b8702ae308c0178c0722ce334244ac43d0866042408280bf03960d72446c0a9177a0104143836918d2034c17f81571846041c084810500be02fc0138895039607140ee8cf3188e3a54670816b0b8e223217fc43d0856042404e809700820d0215fc0a306bd055e0548bbd06d2055c0ce8c6882af00fc21e842b0212027c0a6834081530da403f80a917ae41840ab8c4700ba409c17f4157970e053c0ab917b18d202a45eb83690cbe45ca0abc157170e03240548bd706d210f4215807f068e041c08482bf05fe3f6c48c8c8c857f00ac026806b0db6404c38b810500be32a460385051faa0afc07d895a82af2e1c01580c901522d540808c2302ae338417a816f09964194623804d1fd63874035506581522f5c03f8109020a017417f81c521bd409e0e2805d0fd245d20abc0a917ae01fc0ab8c471cfe017414b41579846055c6469061170e05a48135061a3022e1a813cb87009a137c01580c901522f5c1b4843d085601fc1a3806b0db6404c81382b311fe003406a82fea04f0bec34d8ca882af2e1c01580c901522f5c174906118d21d7473f86e5188e01340aac16900d502a65c380a306d210f403f84330152055414b806106bd055605480a306d210f4219836301460da421e8433038e39f41af40a98152055c8bd40a9a3021eb48138075018a01246238c0700561eb436e86db20d2)) (q (ReplayFast.packedGroup 6 0xb04894c47106b9447611a81a6a1d343a46aa4cf988e233e2885c0652215002e1e4800a96bb11dc5bb8b5d0d49401e2338269178e03ec8034f7d84ca44a208bc47919fe045a6f5c51b2239073e0c181cf0ff2028c2c58f7d22f936de6db8d5d018637aa89bc2cf0a4544a62ca8cad1efb3df439a511d8a8a174288bc465182d3f160ee818304d63f12837c6310c6e1b04837510ba1ee3532883c7f107e9440e37d8e7d07f143de6a482f11a9543a66a0816b1b2d439e13786af1f7140ae815861aa047408c58850e1849219da86fc745041d3f162d98fc4a1bb18b45e550d1848e268280dc58b203537be6df80c31bdd433623887d6a18f14cc18450b98aea06aa48cc0a10b462462851c2c3060542860c58c4299f333e41fa5097814a37ba842cbc10e4e44ea836c2c10605419e0868419022141962338f82a0c33e4c7f85041845e06ba7dcc5af1f7140de3558ae6a05f11dc8a250278ae21a32811ca9502a22b7280ec58b0c5a32325f1c47107662f8a80dc0a32289403e1608360a01b3ecc1fc500b85220c9a803cf7d021d3f6e23c85b31fb53fae212843506913f6e05e91449f2f09747cb4fcd8e6a3f348be410d82063dfc396810d0e7532b62348cac9fa709246724fc18aa63ef60bd81929f7311dc3524cff817233fa7d8c2731f5b3e0408741bb8e6e1cb40a881ba9eeb099408840bb817643420ddd021043e06ea7afc29d22a93ce689487449d2b3ec42ae4e57977a047a70ec455193937460a683da9b57096412d8a3899ff02d40134ceb88ee1a8a474c235044e08ec67548e791ce23a426047e18c861f82621c3150a85080622a829d18860f52086c1bb0402043267cc43506b933ce020830a99d73e748668240947b096c12b8a3c99c300fc8774cc184b2330266ac5330d5e17fa668c44d140d330612b8ac6995b02940884ca980820ada304c6090981329605190ba993b0a741a04c8d88f609bc3534c7f8896154c33c4c5188aa314263dc3b507a930ae2ad8c2a98ef1abc5734c73830e43f2636c2571f2d31a6233811098cb096c0884c618716400a62ec38b1bbd1ebe12487a10f5e1fdc10c874e98b3061c2a14c55807e4372628c29d2131311e07d8467021d1f4e2a883750fa630ca621c435068130ce2a8911c985f0a741ed4c2b8106065a612c5a50b561302611c47106c5307e0c181a88b5b0b041fc45a78b4e16b42604c1d84ce406a3bcc2d10ef10d963338364974711b45d147eb85ee1faa60dc4f922ed306612491588fcf0b6c3f3478785d61e1a60bc267220d2ed61878bb48efb13cc3be4c13898e457a3a8c4d50ea1137602784dc981f0eec89b4c07809a3ee2334c03b21d114ee334853a8f2f19a43cb430d85060c3239fc2830e7d2f2e2348bca978f098c5e34bc588da2f125d3c46d174d2dde23b8b7696e311445b846e7807a1b9a601c44b22152ffe2858e9497f70bb484741cd807607325f8cf9720192ef623c8bbc8faf01843eb414d808605325f3cf7b17c711a45e5862d07ed2f6e2228371090d2f5e88b819097a712541d64bd18fee1b5c7f04bcb84d21a4a5e3c4651ebd2f16187838d06c50e9622883a5092d2f061238272977b09ac05e8116977314541f782cc976f11842424bb5a0da0d0a5d8cbb7176a10fa5d3c451071a125a5d1c399173f0d8c2138496801701d4019800a973712145c8cfdf0d252e2e1958486970f16bc0504b778b72190434f4b71861e0e341a34b698732125a5b2c05d20812d862be868c96bb16d426046d98db204425acc38f1bbd2d5613685b10d41255e3209096923309bc23d80a10d4616a484b489584de419a43cc25704e50cee197833b087d1ece01884c90f65203e02690c68fd71324853908e8efb131472b475f88aa0c3c876475183f604fa389c47d0d791b7e14e830a82b336ac0ac46db8efa056234cc38b0b11176e312868a87f70c7c4c14047808e2dc206fc0df194232741728c7e81bf037c64382d91905037e16982d11971016e02d80de8673007481741a586b6073a023c5db008d037e28287ea808f02a406f8047059e38143a8404798ca037c34c8047034a02a462a8c5d09ca3dd20d2c1a5013630cc026833917cd069634c8047034a0d3c62e41a5847608c40d281d51cf9069615c8fc0808f037c34c83fb008e010404d8c5517ce06945e5804906731d7c63041a581a2026c054835b18da13cc2e38e730f6e3ed438a83390db60272023c0df07f6069438986990512301c04d86df00d6012402347138152042406080970db63eb419c4047808e01aa36fc0a90dba3ed419c4047820e0424023804d004e2f1c068880e834b1a641448c0707f6037c04d8109013e40dc0c680c1034a1e8c389906900d6013402480d1178d06960548109013e069460943fb81be0fec054469981be026c054810918b2013c34c83fb00d61b748348fb50e2a1eec36d8339013e43dc82b433986320ce419f8c5d2016315236dc09b015206340d287a318250fee08483fa8d33013c054810901821a64014803101320cfc62a46998182026c05481090d32026444a809706320cfc62e818d034a31548058c130eba1b443d14699818213dc04d803f18261a640208c5521ee13dc8424699813a063436f87a287f700a4018802f18aa304c19f81a5013d037e14b83fb00ba30cc06f8c2518ca1a6427c91650136) (ReplayFast.packedGroup 6 0x1f2850c1f523ad16de2db90a0a52308ec0238545045206b2947c02f00e51cf60b6873c97af092c5eb514d88d2453221ec447087941fe50283ff14052b161318ac49d13118483f848494f311c47444a2f94f229ac8038a2e9593097412c825715914a369298eb305cf35b41738d88a44b4894750528b8f42265a944c403080a237a90cd21922f94a1e2228982a50b10c41af5283813a36927bac0a51ee94a06218843b06c549fe23883f4a42f10b490b527d802e003404b527b8a3213025a0c25b17812cf602082b29497292c59e8b41200e2c2a93ccc23059932a619f8ca8a0fb05bc0b48eac910f21f4202888689bb1df483e84dc988713040c38c42a4ef494c92acd6d24aa362293ac4a5059949ce5c88486a0ff41fc3cd527188c24432937c46104ba091c7fd526d88c249ae12e8ffaa4d3487c244525982564962933cb7302da30da932c43108760d72931c447121549861bc89f4a4bf1114480525d85de3c3a92dc461090d494e9298f1705ae3cc292cc12f0351495e9298d6d24ab0b546bb525385c60bbc784525184924642927cdff0689493612c8bc08dfb1bf407e524b86f20dcc4fa52499cb217ea5c5c20f08c22e2a923c459247a46341a352459f022f02921c25d21f5490612b90faa47f11142218a02a447108c9114b9b88c22e6a91ec4590681232625488c8a4771e9436b820f12c948e60488026a46f111c4c644af894a12ba91ac447088a282a919c00f001a02fa918c373162942be223844314293ace7948f3f05c635fa744d0af06b9396627282ae9953139465447018e02043a0ccc4630332043a69dce891a7605ac0b78d4a9a7734ec0b68e589d133a246c481691d6548be72a8816a45b0b3425883bea457111c8705229876643b41a683f496670de459952279f1e083a912c1b91dd9488e213835ca1f7092487d522188c6096c36c4ad786f20dcc56b521f8f4a1b5c107521d888e11142218b46a437096c08892199efe437a8a7c46304b6453a90bc43506cd45860329160a42b156c60c521388be0fb25f1cf7b17c546ce212860c8c3f187c8d94fe5861e024c1c88fe4a4230d8c21f83b50b75470622b84771fe61a1c7db9001044616e43524a5588ae470218bcb7708ee0c5c2b28ff284fb09f460b468d84ba096c52a43178d1a0c5c11186a2a41f154c88d51f7829a44640a283448e5f115c800868a8d2f1654234810303da098c33391ed02f61ff4381872f0d2e47dc0de520d89b63e8a905c2491f05482625481f6803f007c00c80be8c133e4c304843ea40f0d6c1a98300a40b15e4901c6230d111c160f6826184c21c12900c10312dd47fe22b83d4a3fb109482e516f84fa2f1a782c24918063b667c787ee83ff03ec0ff40638182047c5de8989018207a46b3806500c63bcc8b78ea50df639f478285011db147ee0b58d809fb3098c7ec4cad84ce32b28fcc4f909fe172a8fbc207021d47d61228278a3e7092433c51f18c7e0ee41f951ef8c7e19148874239877603a411c843ea3db05ec12586c88cf7093433d51ab88e246ac61151eb8c8a0b1c1fc51e98e4a1b240fc8192a3cf181c3154b6184a22d823a4c1ed04ae21e43a4820aa3cb094430e868aa3c73e0443c51e184a209028efc3531bbd4776273857ea3b7190c83c51d984be3d32731c4231cc5467612e919ca3af0ef4306420983da08228abc26b017a455a8eac01f002202627e6cf7f1ef63f327ecc4651fb1474e1608308a3a3189473b4f9583da3e528e7c24d186547361a990ba8bb7115c2ed51cb8ae21a1a589c25704ba2c4a8e4cf7f1ef645f439a80a323910c5e8e3895684430c5c11051c788b2471a8e4c58b03b1471e2bb90d58c461a1a346c4590d1a1a2c2b2857721a9471628584c08387183c0e151c388b215c45ac51c18c4a1a1a8dfc6ab170d46f67c08c46a3771d145e051b9988e28628dbc1ed160540f60e581e683ff098c31c903d178d070e09981fe837f070c10c81bea36b11e483c4fcd84d23f32623c261188d1c1607d8467041a1c140874f9584e63e540ff516fa2de27728d9c627098143ce01f90f2a36300840098098a35f0a3414383d4a35b091c0c951ab86ce0b041d651a9848e065a6facdf51b8a030c6bf4fab88b20c3c62e82b51f55469e2348269021d45f6134917ca34b16cc8a251a38582441a8d0c51d06f61742883c471220d467e2c580a303a5448689081d29f7f0a747df519d84fa1a5203ec18900f9466e18a90eca2bb139c2c04fd98c721a5a2ddc5b70b761302102c26308d22f2c102810e9b6b11547ec4da5a2ba369406180c71b6946662d783628f031e041f65197877610fa13dc27b17810ff631683fca32b020c2ad8194a32711642b8868ea1d70e3c875519184ba09e28c7c17b032146360209052a317411c00690528dcf0c74373518984ce16540e0518788aa0d028c2c47922893fbe7f7806ca3070e54863517b8b521a82751c43708520f5a72ace551cce3a8c6af4e55a2f605b40b78e54a303359c75281691ce145ee69b816b1a8545de15b8e810082069a289c5130b7d45d62c587349887443c62184c0a2e70c3c89d516f82a226da8b6c5bd03b1459e050865519191f562a287d4839f09a40e7516586b60fe28b0c1511a8537be6f78d669b4b346c6d280c91bd1457668d8d0d018a356a8acc30f06cd455621d8366a277)))) (q (q (ReplayFast.packedGroup 6 0xf145c744dd8536322c0808b1905724aec7518bef078e10261838a7c820319bc33584dd053604046458b8516324aec67483c517f61d643c584091809040627b8b19257604045ba816d1872315c2f1915d1922323c3be84fd8f6a404c8678c00820319bc335810109bb13ac1a4cea30c55040658c84f7020215148ae8a490cd619b463a8be90fd617043c3871318f9040658c843708520f5414d82b9060e13dc14092bb020231d4635866b078a231459d8b7309921fac5fd8c7d0a8e1d4c32a86c10c0631e2080cb1909ee0d2467b810117110d2658c843708520f5414d82b9060e13dc26e83490a022e3a1a4d2bb087610a433583c5167613f42a98551155e0d2459644fd878a1fac27e44dd963210dc21483d505360ae418392bb0bc613745c68b8f25820f1427ed2d31671137627b92bb09fa137467e44fd89ee1fac2e085c3038e340c32a84fc8bc7178c0e3469ba02619c433788810982145c34d8c388ec31d847da88c091bf237c2904a67950629f430a8a6696332c6463185f519bd2c6666f8a4b8cd619b4289c4950d790d260ce8348838f19c433681c70a25292659b8b8891bf2e640b68c529183341464d92cb17f11536671915d18cd14060b68c4c820304045fd44fda576324466b8cf51a02133c7dd87611f6a19a45fa429b85361384338866f025614b4260801522090af664d8cdf211e341214dc29b09c20ae495d843b0862366c46f8501170245742f98ce10cae0d9c05181e9017a19b427e804f057a1d8415c8281086210dc1f98a010a9a292490c8b188a9b1634335866d17a6292c2a6855111822cbc58a875b0c5e44aa5e9cbd319f52e0632f8c7c8a0313846cd8c7111be13846cd829b009e4aec2f98ce10cae0eb4680847d0a02335a46fc0d711bd0a6e14d8b37a2ba2dca14dc29b1711237e21882b909c2366c8aa429b96ea133c14d88df258a2e4a46fcb8f16ea138415c92bb0ce219bc2188429086e04ac31683d517020fcc1e283e3166e237c967c52d09810a6e5ba92bb16c62e043278b9307c60a6a6cdc5071b35338695e843b085245746708348a57b10ec214834301b20d0295dd2bd21ca4aea644cc89259e328c1688cbaa59f0b941698c9e9913320464282d919114af696792d525a24af48728c8aa5ab4af417b92d48abb14e42e1855ca5ab439464452cfa57a43945ba52bda59e4af2969c5f517314af695e92d1825613848e252bda57a2e12967c2ef05d62e025efc35117bd4b3601890a4a4f719c4337828924f5497e223925ea5970b540e652c996fa0bc45c0507389f2013462b84c920e6148a844d08918b54b1e24a8cbaa58b194c5cc51c58ce219bc14491c4a08b00fc0ce80d381a641128aec5ed22b9016e338866d0b7e06cc02d50738f7641a483952c38646405295bc5e118a54576338866b22b94ad628892b5256d4b06338866b0b82170c5c4915d833e457295fc34f171941ce1779072a57b0bb466752bba5762e0465182d719114aee95d8b7505c2320295dc2d305da2de295cc2f118c54ade1a78c84a56b19c4337812b050e13b42604295899a0f1418e8294a56713dc27c8c3aa56313242638c92887b0dc42a8843ca0af132416a905689a70f14269861aa1eb13e4291415989f20562109c25d088e43d20e0c27904260702957c59506c94ab612d84631ff54aa6127855308791f7618787dc828300e426a8140a54f4a9c9548d7ca557100c7a252a5a54a3cbc78682e51e694aa678682ed1e694a9e9538d8f05ae3c6a953c2d305c235ca952d2a51e360b447a252a585720b649524155805e0552816c19d029910261f2840899c3067467045058a0a40b2952cf1505a63cba951cae703d14a8601e8140a53f10147a2529d8896185487d512b84ba119489592509fbf118c2438fdf17954a6e21a842707a925462168496929b4a6c4a6836b12a14a6e1bc8373166142068408408a533098c94bc46124e54a5622a83d4a4fb0ddc1be894aa4d7038406d834494bf155452f4bf1848a154c5f85263889e3e22864d15b0afe19c4864525f88c2092493550f584923fe45db480d8492154c87a8bc086af498c92f84431206189493e866b08820d5c48283b307aa0ccc7fa82290ebd0d5e47e926324be110c48186251cee23d4123880d121a097493e835704ea1d343b9838b11fe100c244480d90122034931925f062f1aa418b527da4c6497c221890306ae189473b927ca52709b4350527d91f223d447991f7a3ee04d40395191848a23e22d2c32b23210d5e1ab83690886240c931925f0882169447f8377121249e62b891938d6a29521abc35706d2110c481926324be464c2b8890906ee23fc14e92478a5a0c028c9c35706d2110c481926324be11041879099053a23fc1bb89090b560d8492386218d6a2d821abc36924c6497c1ab86210a160b0c47f8377121215c435a85f68c430d5c1b4844312062024406926324be11042d288ff06ee24242b88b5921320aa48c98e770c42310a8c9c30f248e49f490245a5901220348c94357a4be0da4221890324c6202440684410a220d5c2d2890906ee23fc8c9c29d213215dc2b284c120020ed41ec45a5861e19ac2b885a5213240041549193184a089411486091f3143f62b290fc8c5315dc314868ea40b49e41b051d784ce2e6a668c25124091d462238cd0816f00e43a8407d816e) (q (ReplayFast.packedGroup 6 0x457462d4037a5a215341a7803722ba33d42798055191e334c3de8bf280df41ec7d2900880ab45745c4816d1f66312201bc23d046600dc02a8c3702da292201bcc57006e132495d8c7109e6148a01bd2bb0f6e3ed463580d9175600dc14c8319069217a463e405b847a08cc02acfc31cf900ee00a8c9f00763ecc61f403b802a327c14d8cc7190a4b4465f84c925762fb40e68fb50f6e016c87a401582024af400a803b1766317c15c843b0862034a01dc101257a00ec0a4801500aa32fc15c81c7039e01bc66184f7257613243d98fb50f6e0c8c66384290cd610dc5f683dd07962acc5a385530a3d073e0cf8c5e80df06340a48101002a015465f84c92576330c0378cc50a72170c0e78bb306463a543d941cf802a04040ce8c5e80df00540808055197e00ec15c843b086201ba0e3c4c9257610ec21884eb18be067c62a8cc317660c8c3d987570f8a389c0c6855d198a01be1fd8c3f00b705b45be405582020ae4932801502020ae402a85d9199501563388507087610c433685bf06be072c62f40158292040495e82b90ce210ec33784310cda04ac115805509c2141c260801521de016c03785bf06be06dc0e580bd18d608cc336831d11ba073c43b406f8bba176463e405b8ce219ac2e9857e80ab052402a831d063e016c67180d91775016e15f822b0292015418e831f00de040495e92bb033e17846718bbf18aa41142758bd90ec2016a037c101257a0ae421d84310692338c5df80d30a010156115814902024af402a840918ce0d2467184cf2576071c62284dd208a01bc5dd440980aa040495e82b9257610241808b30881308ac02a82bf038e040495e834900761724624816d17110afe08084fd045501561158101257a015420480d9033e2eec15f84f11739102611584090bc2319c11584090bc2140608084fd857210ec218835f09e306dc61b84f10075102602a822b0076040495e82b9087610c430083fb08120afc27e9045174a05b45ad44fd979205b45af42bf857210ec21882be88130ae421d84311776034e01f819d01a60d7a02ac5c10456052401d810105724aec21d8431081201541fd84fd19c63114267806f80de1eca27ec43108760ae4080822b07f605246eb8fb50f6e052426484f72576237a02ac5c100aa17846338bcd036e499a278c16d16e5102611585d502024af40cf8c7c80ab01540628778869319c433591dc8293040495e82b90ce219ac1a48c8b09c205243898c8e82930d246458101190a0ae4338843b086219b40a485c10b8a324462b85070b7e072c1af4149829208ae15c810124c905262a28349191613840808c85257a19c411e866f045604ac28384c1002a05242048bad035a0c842ee88d688130d2464584e10811137615c843b25090d260808c85257a4aec27b8349179e016c3b387bb18ae067c84a8c8e833f19c433584e7033e161a1a4c03b02020ae45ba816d187206dc932405b80aa1f9201dc10100764af4338866b00b6323c273857f09ba175464d405b820200ec64292bd257619c4337866b0cda04ac2a2805b191613dc26285c90a421ed42788881150629ec540855b0642295c5d6819d0bf613f434d9029192a0d2461c44fda57610a4335843709d60f745338c9289e3016c27e43fb836e0d7a1a4d0130e2e0a040928fd50a0a18cc31c86c115361524547405b82024aec09584e100b60ae4338866f11021304283926480b71384080803b190a4aec338866f02560fec1a485c51922315c28381c700b630e2204cc5518ad0fee15c8c9b0bb249921a4c53311224b3a01dc101257a4aec338866f02560d2401d84e107f60c744628a7a87f700ec27083490812040495e92bb02561974338866f085219ac21b83dd198e23041e588c5152622242a884c10a562a4201dc349081200ec08092bd257610a4335843707f613ac1ee84f109ee140466383cb15262a1c2a88fa08a0342947d28b1889e332fc674831d07962a1a1fdc349099e102401d8101257a0a0495d86710cde19ac336812b07f6140465f831d151a22144418a8f202a2a2c2a384c10ea61714278871719ce1b04814850f188a33b43188fd48a030fec1a48101257a140418e85c9151514061a484cf02024aec2808c5517661ecc7da87b720ad14060808c5e87f70d2426784090076040495d85c107f613dc2908fa10f6e0f1c7da90a519750fee1a48101257a0ae495d8cbf063a45e21a4c40902024af495d86710cd60d2466184e70afe17043ac8cbf09ee3e841e38cba8693102408092bd05724aec338866f02563a8c1fd84eb0a021f9c1e38a7d11120d223f3c6710cde19ac6698ccf0afe14a429988810981140621d8431085210dc27b87bd0fce334c06c8bb087f71024751810105724aec1fd851b060229f41e383cb19b10fee2048ea302024af415c92bb07f62abc1e58a7d11120c0428086710cde19ac09580d909ce2eec260852b0afd2c6627b85c91ce52abe67b80d91785231644292ce918329f41e28cba8f6700dc96147598bca332a389c57f0ba64992280c4e1177e315463544fd82020ae418044dd85724992204c101257a0ae495d8bed08120c0c53d4409863a0c7c5f980d917410d2692384c08203040414dc4eb0cde19ac1a4410189ba13dc0808b1925764ac414d84fd0a450a6e58c843708520f5426e810105360ae495d87b30812) (ReplayFast.packedGroup 6 0x7414580230b5e0d9c0ac8b87017d137613781d682b30e74144828b08ee0562267c2510ae61a22264c2511fb91316070830283ab16c40ea44bd8ae6307a25cc47507e912ce29986008957099c744448d84ba2e6a14dc29b10691026416886f178e2152200c79d1f0a300a14dc29b060a0a1c42e8855088e117c20087470e9a3e143b990e1090a183c1ff83db10991006124887910590a6e41681cd08020a6c4374401860a217214dc46104920a6a1fdc373090d0a6e43c87451ef64434316829a860b0c141c98289050e0c0a1c0c45308de1ab424b434981c2037414b430581be20f206cc0d91da50afe23583f4839f1f3c37880aa838f11ac24b40df850e0a2406f83fb0203494c17082f705da3c2a06fc10101be0afc2f781cf038d0afe1438289254d0af6239843e839f0a2414381cf04570b4c16f8d6e829318941c04101820205220e3c289050e495206fc289050e037c1829257057a362206fc22b01be12e425984ab051212f41a483e108020b4c20182bf11ce071c1c088d30afe23ac2a88d7a88030a2414392571b120fee32f92a687030a1c14691fe8693215418282870512495c6c48289051a11c432b83f2860b12ac25982cf051208ac16982eb0a6a35e215fd28911ca100447042bd8cb24a9a14dc289051a1c42115c2cf095612cc1438d6d051235a416f85351add073623b81cc839f35a40cfc2eb1af105261448287029235b46bb82d11afd0526144828702920b741748f0882930a241438f0f05ae3ca206fc14905120a1c0e7819f01be0da424a822b05a632d20e7c14905120a1c6448369092a073c1698cb6833f0a241458287051a067c9528491091a10fa0a4c28905160a1c146814906d24a94249848f1912037c21f410182020a2414382991ad20b646b5429985ca0b4c6ba410185da0402094c12702521b2214ac0a51be508ae65c849519b9073e9638cde839b0a241469168838b0a2414381c4838f11548d74149838e12542488148838f0a1c78a8c851906067a0e2c3970605067e24784931f2505662d7835c82930a1c64b8c9b091a3e4a080c289050e0bcc1708f0681b33bc41f58e3281a713d417584c9216d019e061806680d7012406382f500d5016e265852080ab093c2a984470cf100ee32283f2806f010c2768fd6802b439400a8fb300aa315c01b805b257600ec00a92d100aa319c2e492cd1f6a1edc080405580b60054968803b006e4aec02a8c8b0062133c18e90150eae1dec069866b0cda0e041c1847d0b821af467840d3802a4b4401d803706d24af406380c917aa41145dd405580b600ec01b8369257a4aec338866d0b9213140698c3902da306c02a87b503661c5c06c8321175a315482284a5179e301c64885bf0bc2326a06cc01525a200dc1b492bd25760522069c03700b6172401d8369257a4aec18e92cd1f6a1edc60d829b189a03640698c4081b313cc0ac8c4a80b700549688289007600dc1b492bd257619c4337812b00b603646478ce300620c7c5df819f19ea144426084eb19ee0714624816d009a31ac8228bd9018e01ac36e8fb5039a2fca0e2c0d9002a067c67a80610fd231aa0cfc0d918d6036401b8015033e312473e858b06d2071a0cfc0d9006e016c647831f177e00549688ce3007600c41b492bd257605b438f8bd9208a31aa06cc05b006e0da495e80d9033e071418f8baa838b00dc1b492bd039d016e00a92d1006e0da4185801525a200ec01b8369257a4aec21d8a7b00b6067c671816d189239f428c80610fd20714902405b802a4b4401d812b18ce31ac0b684e724f630da00ac03706d24af400a805b045632aa02dc0151902016c653803706d200ec18292bd257610ec218831d259a29ec7da816d0f6e30ec1fd877d195d016e01d8015190200c401b8369257a4aec338866f0256138402d8cab099e0c7480a87570f8a34ac0c68295195e141c260830311850a562e290a880b70054968803706d24af41a485e5196d00ee02d80150075016e00a805b16f108ae0cf8c5a80b700dc1b492bd00b62e240cf8b72839f067c62b41c7838a4a02069c0d3052905666268429086e0f5462083c5256e2d1202dc05b051200dc95d86710cde04ac5c28b8d16ea144426084eb171e056484a87b71f6a073a0accb8509f23ecc5b74149861629ea02dc03725762e145ba84f316e6016c5ad8dd701a73ed43db909480b700dc2c58369257a4114940403ba5a22de201bc037002a00ec653865f196d00ee02d803b25a200dc678806f8bea292a02dd2d118ce00de00a803700b6320495a8c9080b700dc01d805b257e00545bc405b806e00ec00a805b195e00c400a8c5b0bc630ec959816d002a4aec14d8cb100de328a02dc03700760a6c1a78cfd00b617045258d0280b73ecc62584f90fd6335a02ac16d009a056201bc03b01a613cc01b85c30a724aec0a487b70f6a3ed438b87c700b60a6c0e3805516ea2e3c0e7c1cd16c5071e8568e7c80ab0a6c7da92bb00aa301c61c8c4d039a2f9202ac03705364aec5ef8055024a05b47da84f30b8614e430781c70caa0af20e3c60f098a146c0e386030eb6223c2fa8660838f0d445f0405ba5762dcc02d8c3702da41ca0a4c037098a4aec28f4101983630da069c4f3006e170c26280152576320485392bb0f662ebc8798cb1039a2faa02ac351179100de00a80371956))) (q (q (ReplayFast.packedGroup 6 0x1b0e22184848d3711a41348f7f1ef645f434a80a30b162f12334c4630e02120a331c477062a16d41b1401d803a310a32cc01d0e5d0c5e00e83168c670074908461f803a47022ddc01d0c3d169e00e91ee8ac300742dd4523803a3092289c01d16b9045e00e81168177007405d44f7803a33fa27ac01d11d113b600e8918898f00744ab44c1803a443a21dc01d0b4d10c600e9152881300742b043dd803a44021e0c01d20650dfe00e9000867300747f8415b803a1302013c01d004d01ae02580e50dfa01aa0aac4730c861a7a037c44708c213b2035c02f213d01862fa851280b701841e0833900b601bc633406180b60ce40aa815b186e2dcc32a806b00c205bc63c8431086e318c17b915f0f6a404c7dd8c5b07ee1f5a0adc06b0246018433684f902d62dcc32d865518ea31e4631860305ee21fc54285230f6e1ed43ad871702b6203c2cb8c7082b70d3c8444155867201bc02d406b802a01bc60a405b867210ec02d80618cb6102202dc4c7067201841e0815507ba10ec269805b009a005403590f50f7641a432a87cd185901ae21d833900c20f040aa83dd098e134c02d806b0f6e43d2035c37f02b610ec19c8061078205541ee84c700b613e4092871500d61d6a1bfc06107ba10ec26384d310fd056e03083dd0876131c269815b0cda18c45424181a03209d2035c33900c20f040aa83dd0876131c269805b0cda2a1427c80150cc6148c3da87bb0e2e41a44078597030233146138b57005e04fc3d1806b04961cf202dc4d3002a19ac3368c11187e312c61b8123099600bc2e384f709e6016c00287b70f721c543bd86550f46313c0c684f50eb614e462485eb094e1af418c847d06fd13d6301865b1899134e00a816d02de30420adc4c708760f7419c83c100c2055400a84d3184e312c265804d02b5134e263843b07ba0ce400a8633009a13d42698655185918ce21d84c707ba018461f84f700962ff227bc015182200bc27985c720d6016a27ac4f3002a013486b87170f6a304c269865b1851134e265815a898f10ec1ee8339078201840aa8b7d16de2e342e3801516d605ac27c805b0f6a1c5c32a8b9320e22d9a21dc3c1170a0f040308015184231140b4898107bb0f041ee41cba3da1d1a0aac15518ce317c95c815518ce005460a84cb186e05ac27c865b0a4631d43db8715016e2fa20aac5e10cb619540aa81cb0ea9102600a84cb098e30a20aac43b08620d7c00a86710cda14442df81b307ba05542048b9316d62d7c5b784f50996014c0b586da88131024265802f02de13dc3da84d30e2e203c61f44f7a1ea148c27a8c4e89a71ed43dd871720d2203c0358bc8881300546088c29185a05b4407901f1825055600a8c21197e31146768bd50a06014c5c28169018e05521eec3dd197e333c1798b8487bb4b2417a82f7197501861ee81b7087610c4030835e87bb4994030c0610fae10c421b86c307ed0f0632f833882ab0f040aa4339867232dc1ee8cf119be2fe400a8c310812326c26b82d30cd21d4c8098b991f76195c6834409803a0ce465b83dd19e2102426f86571a0e005461886710cde10c421b8cdf07e60f8c26988c7098214343198c5288131024269c339196e337c1708b9888130f746788339196e102432b8d0707c6337a204c33909a629fa1eec3dd067232dc66f8d0707c60b7c21b843107e627e21eec0151862102419c8cb707ba337a269c431086e0fd21eec2df09ee005461884cb0ca2148c68287b70e2a02dc5fc4339802a30c419c83dd19e210260b78b9887bb2fe42048d07002a30c4214866b086e142c32e8d0503f6196464d83dd07962be445391c509b633ec66f860309aa134c3ef852f0da22bdc2a992a08cb300745fc8015186234140fd86710cde10a421b84df0982337c1ec83c9114d0ce619c8cde8a33037404e43398812341c21884370672326c60583f707ce1f5c6298207160e0bb45cc433988120ce428c850b1a0e33c46298c0b07ce081c38d8bf8867310246838015186210c421b833919e2132c32c915f0f6a1c5c60583f720e21f5c6294659867233c417b8b9886731024338866f086210dc26f833907ee0b32204c4090cae33c2319c169173110265cc8cdf18160054618802f05ee05bc025806d20d21eec26590f518a6018436143239fc23e04656430586fa3fea14dc2c722950a3609a819481170074045923885130a241468dc5063a3702146c32106463c3a144cf411b920c7c78c41d5872e0c2a0e2c9a10aaa288206fc3e72009007606f801d107905261229004803b0c1400e81c5023d00f609184d7007a444200ec01d05360524434401d82362174144801d109a0ffc42a401d82360074144886f10ba07545db879b1ef61022144c289051a12e200ec11b003917be1be92688bc71ad4813455d88de1a7a2a6c461182d151e1be852b84ce4aba290c46107f51416874816902de3afa280c0b303a513f629985fe89e3361c0b48eb089db1b4c33c42d59ae60b546be429781aa034414b42d585aa365a275c0a322f9139e1348e88898b450489f401d803a2172143c2491865073612291e3188d00762738149109a037c41e81cd10aa0ffc275801d1de64a8c1448287098913ae14d86a910d1139e14d88688517111c1248dba83ab110c4264159929a0dc493e401d8d5e11dc00e402384da075200ed12d0512) (ReplayFast.packedGroup 6 0x3082444c24b23d1043612f810c910f19ac830487d84ae3e52430c25921090076291801c90bb093c61544f5849e3f0211ec23d09e913b635784ec8fbf21743a28f7f0fbe261c623897c90bb096c8fa897a8fbf096c2078111246e19ac40b87df06ae028c42cc3910ebe430c08481070592022c01382ab202121061878391184520b623891a490431aa42ed47e78d56409a3efc0c102163fa2342c2510afa3dda2e6c093217112f633591e0868707b40ff4115825e04ac420411384a212f200dc7df018219ac00d8251022645c47ce411384aa0d0c00d8251097612d4097812b10b209ac08a81130b9a1a142df882d0fce06bc2a2886110d6208441cc46118391f9e00d80c10fce46c43f4c65b1ced1f9e06087e68d0b006c12880c1025e04ac2b981af24b21f9c2f085f5018242ac8d845cd80360944060812f025617342b986b50fce06ba2e6c7df11620d0c47688ab117e091445282730e8a3dec5e388e30036094406084bb096a16fc03185cd084e11648d544bf814a48821b3c24506090d0e00d825110ba216200dc0c10026008404b801a804b04b409591808037030425a84ad025a04ac3f4845910b20c3c8e1801b06860e2c5de81e710f9006e3f4845910b211e406087df22e219ac187843f06ce12b4009801b06663f5c1e8868680371fa422c836701821f7c8b888591bbe1a143458223238611e4335830f087e12d4256812d0036009425f812b10720efc80182cd0b121b8c81e887d8a6a48ba41cc30f097612d4256801303ae1d7c5de82b50b7e44ea342c45908f219ac187843f095a004c0978025097e04c434283d304820efc15a81130d310d9e41886a906ce097412b88b486cf2224060885906ce07ac8ab43678182222433587df22e20d9c7ce824304f21d343b9867f10721fa422c84b5095a04b4009812b03ce3eac62e8ddf0ebe14d41b48e55091221f4201888a86cf20e444488590fd211643ef866b04d60454089826f0182079c25d84b50b7e45c4256812d003604ac187836306ce10fc1c58bb9059a14d46db91b51caa221a444d1c30fd121ce45e8405117121663ef8fce8fd31fa43ef80c1023e03045de81e290731f7c42c47e98fd220e440b471385821c4a428c46f0d4920a641488511026401c4354849915e236c4399007119d173625d84b5036616fc25684bf0d6e22fc47388ed0b2a22ac12282790e8a1d2c7bd86d5222e238c42485cd0a8a219632d868e90930da41bd8375119645cc46848418afa06ba416c36921560dcc1be88d4904b487c5ed481d814a486a34ec223025e04ac86280e1097612d40e480d50232076c34e480788d21e9c60b469d897612b4138869d06c60c3c354857e8c6f09bc3218e8522ca323227ec46f111108363598b86841305ac5b741218d760e9206fc8651052037c3168257049213f4412885903da111c13a87451ef61cdc938820d10d6190c428845f01f6204c08c8ffb1012439c1be886081bf20a4424886509fa2164447824904ae209413a87451122111c3a38f8523e63dec3098611100e048440b881d1012037c4108e8310d6118493886950c6e0c143d440df84ae09d43a287371efe07b481081510ec2082440991b510a2117c06f481d902e15147c281ed10ca1994096812b105a20840a8884103c2207409a8c0d23d9210643081e518663f94420482d83b6077c4164891902e04b40958e550cbe4602447c4fd111e2162424c8651092224430a882491232194424844b10524904432488f849231b491548898d660e923fbc7f7110b1b5c928485d820a2172441d17d233e1cd2440c69b0e8921c612d825710e121fe223848490ef06e474f486f88c21a52434c44721f52176336826f1f3921561d08c9c907b20f444f889d0aa2225a416c82d10c1213634a85c5090d20f641e88ef0aaa236241ec55b0aa6235241cc12d025636c468681691b5120b6432855310391fc623687f089fb13f4418882d104a11b4124825b04e61d147bf8829188e214441a929d109120d622783b31f1219441fb482d8fbe219227ec11b10250ea61d484fc901f11b45b447f18d762da23f5c44f092d1fa640e808310811f9e0098021012e2d848d847e5897612b42ed8a5504a2160a3efc11d0d6e114c25a84ad025a04ac236871f092e0e6429a8809102e20e403290e88f9f11cc8ed44bd83ba12f23e6c745081e3e1a320c6410c7a10c48c9472f8abe1cbc3528423085e3edc11385428e5f088c1178fb7084e150a324c6490e5d0a661598101251a0a6404cc22b1ad1005e00b800d01311a6623882c10d311ef6332844b0e811ee612d8ce51ee9062e0c590fc8f6f0e446ef47b588060de424447b3888a096c2ad87588efb117c361477987760fda323c6490c8e056a3b3c46d07f20fdc1a78425092d1d862318f748eb3092487c475788b218a4335810508f21f741da830f06c616243ab86fd07a21a3a3abc30f06c6162437e91868da7118422186d318051d4e321861d0e361cba0e7c1cf0b351cf614883248e5f11cc34f471f8726430238dc5b90b6a056a0abc02f02d201340ab90d68e2f222c44d813511511c4e3f8905c8e2309448f28cd11f6e159c0ad47018a0e40d237ec53d0a22056a033c60707a618aa015c0490056019a378c345029a01ca36dc5330cc116a62ed9193044a088c7f686a10b5210c2368c2491131)) (q (ReplayFast.packedGroup 6 0x91c0c047578eae3c7c16b8f368eaf0bbc1718f0c8ea72ccc5a5471b9162258238bc44d0a411c4614182850e811c3e1c687e287ab1154312929b07aa461c1da856502591bf629983a106151be602f87c08d3b114c34090d5055d1a061998e588cb3111429046478306076231dc74d0ee61d147bd825d08c2111c4268c188abb1ac42ae46338aa2238a0b2c46d071a059230fc1fb0c111866301863a8c1340ac09f40138026230a2d4c0130b5116ee00988aa8b4f004c42c458380261d5a2c0c0130df91586009871a8a4f004c323452580261c42291c0130ea5022e009808a8a27004c8e2401d8026007227bc0130c1113b60098658862f004c18b44c7802618ca262c0130c3d130600985ba897b004c2d344bb8026158225ac0130a4512b60098512822f004c08b40bb802602ea21dc01309ed10c600984ec8813004c44343dd8026131a1e3c01309810dfe009843a86b3004c218433980261022135c01307b9094e00987aa8393004c1bf415b80260ce2096c01302b5009e009802680af015c846412b84da0582012c5330569004e012812b025a004c40b865f1ca906d642a84351f7d06be22c91ca804b205c009802482630f2401c81b4825f1c3c05b4115848a49b206fc2671001036e72d80db1d7205a46c840db82de05ac6a7409f82f64622010c23108661a9200dd13f098a3d2c1778d868027205c00d80e10036035401080db003612ec25a84ad01be079446a8013044609ac0e48e63023a1af432d868f0b06210441440138042036c00d809f01be079446a8115095a004c08c811d0d7a19ac7ce82430d0219fc3db882908e2195483c8713056a21cc096812f10e209e43a28813239221aa06fc0db0036008408a812f02621a7425e80de822b04b4095865f16d9036e00d81af01b604520d7c021003612d4256812d02560e5c29a8504822b06bc129811501bd06be01084bb095a06bc2bf86730036008425a84ad00260d6429a87e5056e149406a865d025a04ac16788e9107a149c1e38d411cea3a74712804d2115149e6aa8ea71d923b1c3018618878f05a46b98d211b4634d4029908a86b304b40958504835f094c097812b035e088c1ac801b04a6076c01084bb096a04b409585050a4a2ffc06a836119d616fa1acc3590042094c095812f035e088c292801b03b6030408c84b5095a04ac09685050a6a23a483683c71cba236c74e8e25040e22ba1e3c12d078e13c2292c12b025a195c28243c799d612ec25a812d0b7e212446f83210a4a3452129c0210036030425a84ad025a04ac2828535059e160433983c704a6397432b865d1d3a3a6c47486030a06186406d80d503ca39d46d78de303662ffc03a87631cf1094e1e38581096a0084256812b025a141425d82530df219cc29a801b02d2195c32e8ec91d8e23a4301861901aa3a9c34c8bff0e2e0f8c75443c78b0212d401084ad025604b428284bb04a61be422c801b0a6a0e5c6a086571b4623a406d80d50a4e1a645ff871707c635f2129c581003612b401084b5025604b42828535072e0d6452a80db106220f447483c709e2094c68a88dd0642266a1e3c013095a0adc09588db1cea0f1c466425382d2094a41ec12d025634a470481691c0d160600d84ad004212d4095812d0a0a14d425d858106b220f4418c0d501b60e5c9358c5d17fe1efa1acc12d02563b0c74b81691b39094e09688968043008404fc0db003500860108253102e238400d839d025a04ac46c85050f6e177473140218042006c0f08013013e094c40b88e100360e740ef812d002604ac46c85050bba0d8446f8359112620c44744873917e22ec439828884a7006c1ce88e10bc217c40958817025a2db494088e503c2077c35a86af04e2094c7ce4893825a04ac6f18e5d11b606e44514831803604ac09685050bba237c46c80db03c2077c06084f10a4a20c446e88928a4b05a41798ec30a4a3a9a474c12d0256239e75b8e8d02d2363a472c1190035238e226875891c3035400d48979d863ac46d9818f0642225a46fc12d02563b1474c81691b3d1fce12787a10ab61fca46ecd15031e367246dc0731b5e0c8474b48d9825a04ac2f585e70a0b14148748e5d02da3a4a46bc46b02412356096812f04da45b2469c461119d20c6096812b21d2355469085dd0372367a06fc0df1061006e418801b01bd23462d7902e919f0df49544851888e3ea4601480984da214200dc01b1011231e46781df118d233e2d98471119e02cc46348cf83a6232e7d9904880770ecc23882c70075231e5de811f118b113c3f846e788b21a3a35fc0e500a21afa363c05100ea1b1a292c31d0dce171429247d98f8a1f620dac0e50369230e22b86250d6a464c2b5855f0d16198411285291f32056a460c3b50fb922f60ee8f9a9173012c835915e916b093c91386788f9b096c5e087cd101922c64b98c0312d522ae08383dd252122a60d590e50689229e0519106914b11cc32186a904da1a8a320c74524a116a635486410c4a16a23efd28708861f7c4c2489f8b1621023a4c2450e9121f6122887c8377097c0dd485588aa21521d4c6bb07511b6e35d86da84570b8411545cd83c2173208ac2510229071e22781c6913b113c38f472f8d561cba44dc5d324191de623a87788c531164314414183f6050211ec22f047922462b48c72911f00545b5488b802a) (ReplayFast.packedGroup 6 0x1608187811029000e140885300061abc43683251055000e1fd880b0a6602c4140885307fe117c16785c1000a000c1428283001201a45cb874102321c0c40a8c471055002600480030942127436e90690dee1eec077851f1c350fee140885301620ffc435884308be212c41e83fa85030e5414082c1226a21b4415866708c2098c3d588010ffa205438882a7196521c61d9927e90d702c41ff884b053a1bf241ec79d0f360a141418741107a199443685a910cd21563f088530d5202849498827102a18b4382882a909b0da440fd15118452006230866702061c443fe90dd07f11eae16086950d26162c31687aa8c530a74314838b21460f523c1c5531169043e142828302063db408745ef85860ce2087c269021d13b68f88301053e12d213fced90f4102c613f8853052a216c05884450886111c421884b10ce19ac40f43f38166169a10dc58b01662102058c833052a216c05884610cce0a14141825d20b2085480240b190660a5442d886d01622054231827f10a60fcc43185ef10ce1aac7dc85af04461cbc32487e709da48fc10d45ef88c621521f9c86d0162205412d829510b6118c1f984890f361e947bf86d70222028c3c185ef10151e0e0588815052a216c12d84630cda09fc4298279042e213422284431086169c42543f390da02c440a827f10a611cc14a885b06e20ddc421883b0d32028c8a7844108860fcc42540b184fe214c239829510b61e0c1b4913510c60df41b883771016210c41d80b1100216223c1c833052a49a442d427f84fe20ca3c0c119101509fe13f829510b6117c10d427f90e6202c14a885b050a0a0413f92130f061b5c43a886b106509fe14a885b088e219c221884b088218b4438827f10da1e04415427f8c4a09fc14088210d52088c34386610d423c6c79a850705f645aa43ac119102921ce419829510b621c42f7886290e30a5442d844710ce110c425844524f2210a435c849113121663558e868f03119414282810c721e045e3485582060a0c1428665088e1d043ce887e909b0a14141810320b12126122882684370a14141848504361e6c10b82150ed9087642487dc84370a1414190050436087482c4849876e10ea422c6bd00c520f614282830cce11943b64295852a20ca418c2f71171207e40f875e87af0c3c87683b30212041c1eb82c920910f5e01382ab07ad207e083810904fe0a046508c8705920aac01347e38d363ffa14bc75f0b4e02bc14b43ed8bfa18741bf4295852a1aec5d383ec821f043c3b7c3e717950fb61f688428e17114c3f844c580b610fa14ac11b10c60a54228838d174e1dfc35b84c510da494443344c588a20e343bf874510da1a6c40a429587da0a5443a44498d622e9a1f6c4c510c6112489a844907da1906359846f0b5e3a1c1cc8b9f092e488c28a913088931c2c35b86410e1611242278497085a2112320c3990c811c2e08d82850506219c332844d10da205408184690fc5112608d84c510c6212c4368449050a199c1418815020611a43a087030d761c2c8be80a308d23dd441185b31745190626288628bb30ac4157800d24e9131626283190529131608d8814864b199c142828308ca3db45e342958bb20fb4421829510ce1adc3b7886d0c82209c122883b06da096c13f82831016131457382790a8a208c3a387b90ee2103c192476f8d6e209c122844f04b6170423684970736202c7be86250bb609e441190d30446089c3a2869d83d63f32320c39b07010a56320846907da09fc140886710da0e04356839b15ce1a744058823052a3c32320c10307da09fc14282830ede219c42583810d5a112434e8c990e821c0c08e86408edf219c08183ed04fe0a1414184531076212c436836d0892199c3b6876f064a15142aa881f04a244ba14ac35105291f962b385268bb31f9412483ed04fe0a0c41d8843186615441b68f2087db046c1f68814854f0b0493f8cf9220e0ee41dd85d9240e12d4153843a89730b0425c48298c1e19e42a28200902f0a7470e81c90aee31ec2c048098d36437a385c11d10150fb61f684530d6e1c7a087c103050a0a0c210870b021d1ef68d180a302223dcc384862d100645d41c982c10f5742d489d476b8aa21d621f6c8671066092408e876b07da202c3dc8f830f7a208c051844d0f56210a320c80b1eea208c2de880887db219c3b5883307da1ef4220871e87db219c3b588330926205c43683ed10ce20cc429912b07ce469c7bf8640902f1ef4226844b10863d7c425476b88d221b423386b1113a1daa409c64320b920461f3912a8f7b09243328103050a0a0c3b6845d8e8a22621f6c86707da11743b5c83304b611b41c9884b10a620043b5846910da1ac432191fd092d1dae081828505061ef438188a702211176227876b08ba11a41f9c27f050221b442988010cda0ecc6508f0907e610fc15183150a4d200616088528ed7113c419876b089a210c7af88528ed71994081828505061dac3fa90e10c1e498c42947e5889a210a3f1c88508411dfe23786b1092d0fb6233810307da1dfc433844d1066210c3f1888124a11dfe14282830e82199443343ed823a119c14282810e061d1c3bf8c4707da18b44598811115a3dd44508e8324a222da3f1c86d1086092408e880b0f72482c41180a30f5716f45e2476388ea41220abc20702ad060612e866702f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc8d387470e66081430b813910f90ca650d86a5041a24141be89eb0eea267c1948a1f04ba49bc5e084430e461d143a58a0f1ef61b54938862d041a18945de896d0c521b9c11182270d3918a600485450cfe174431489f90f5314744c3477586fa09443ba857d1fea287c3ca926d0886283a3cac24513911dd61be87231716287a395d21f090d08167bd873509f618c40798205094603b4367454f8a9e04e40ca420584963dec39a84fb1efe18c410280f303fa1b2e09b81390d951a9672b86a503ce0834354831710b512fe39189b5097e25b2352c20d08ee1e04137811e882f1aa431d4329848e287c35289b4832f091c1be8445010615543ca8bdb082e0ca43ba86d70e56065a3cac2470f3a1e9439286d7032f065c10c8bc0832f020c2aa81968e47111450247178af2159c09646a588c209f2106ca1d0e2e083441589eb0d4a092408d8855143e1f8c4b646a58366046c427896d143e155c50244fd84b618ca106c9eb0d4a1c5c48287950e2e092448289b509fa28144ed86b30cca08343d4896d133e0294391479399e640e2352c9050d4a1e4c38b879582361ec44da47938d4a1c5c4828b2516462b447be811b14811a9638b89eb0d622e9c48286b108de1a9238bc11f177a1c5a086c17b014a096408691ba8e2f28644f58793023e241438b87dd088e092443482790e8e3e14424899f21ce287c1c789c924de18541bc8843141d1c5e48287dd031a09244348c190e2e09e23c6c78d0f291c5e3a687730e8a3dec26685c1136a213c8738a1f08c21c5c34986950c0616642cb87c521511f7612c89b48f27047c4f59171120a111c3c989b51436096443486330c1e28144e48615141e08561ed866d08f61f741db826f042921767cf8c0290b7241404e87cb1b7d1b2e36587948f43111c2438faf0f41210e40a89f88f27286c3c98a1e8fb7158464647cb940a020c4cf47939432151c4da4723908605ec08687228aaf11a412d8633089a09243ac90fb04f2155c2a487451ef6443439a84fb0c06166e2cd87cb0f21186e30d87db0f25215612e825b14a11a9650286a514351f163e287908d7f1a8c15a400380061afa363c0030d8d00f6001803c90a7000c7f7400b8006002a425c00320dd1b3e00186ce8f23000c3c8479580061e523adc0030eb5128e00184a28f27000c3c946c180061b02365c0030d951b1600186c4909328143d7899e8f6325b41918a1e8d4b092422685510f621d642c582550d4919ee22586150cf520f65b8883d1f91210e0bd885c849f093c63f483da46643fa41dd0cb076e02ea419c4951e3520ae3588ae6904f3e1433291f3104e405a414c24904b209cc3a38665101a154c0bd8bf1104f10544444823888a49ba40cc24d08791f6685487d90c35205641486769017028c46845cf8d5e173a400cf7b21b91ea61cc85ce895b11dc25647818d52334425646a380220efa256c6a30c7a12b213ec25d04f91db65b081b11ced1d8612c8ffa8e2315cc23c866b020a39dc22c91c3061e0e3c91e860709d20f4c04a84b5003a0ad416186e28def14cc3e0463b96ee14922e7ce870b5e18f45bb83c7003a14bc2fb45a384d2199c0818f7f1ef6081439d456b9006028c384917c8abf000c2348269048a09e43a28f7b0d2a1a4c27d8869183218ec30886130f51147e31d925089730ecc25c44a189be158224ec4e9055d11fe29191b30ac110c6009856b0abe0fee322863f02590d0603f85450f6d0c961c890aa84f7097413d8c16852b19ac082830f071e470c22c8571204e10fc1a082230776010408b428580fe470a141c30f18c10a0633686a50042088c204843f043714fc7db42178b461cba10ac2ab022d043e22a83d680070a54001885a81630b04187838b22510016232919c800702c400184450886111c421884b10ce19ac312830f000a1b9c114875f10a6100c41d80bd87163872002c0b1000611fc221884b088e219c222884324f2218c4198849000a21b412e82790e961b543a28f7b24e218b400485450cfe1744314883b0a3a2062004c62514aa37ac33040058006111c4338445062e210a001c10f10a6117c00488150006218c002837d090e1e6c3cf87a51ef61b5436b80bd10da15345de8822817b085441180bd11290856058840310760df410a80a10d5220cc7f08866842b162c2e7851b112a0d4c1ad8308821f002440a800310c600141be8bbd104620cc12c92af0c6e21b2004c00310c600141be82850506040c23184870f363dfc3b687610cce1994411886d10ce16f442a4005901620cc002886d0232205423181030006218c087885300121c44332821710ce4ab418b83711085043e415880b1066046440a81cd104d002612d84630006218c381879d02222f6c24380a310860ddc34c883a800b202c43a80b1000a214c2308667021d001623086670006218c14282830232205408182690e821ff43ce8695182e208c10d8bdb1085000e05880031076016c201840510a6212c2389135076621b423080051016046440a8be7052e1e6c421836b090d001605880031076100c429913510da101442588c71046099c230866707660de40028711042a3fec419400584ce11843fe87030d261d84316905b1029000e1ca828110a6000c0028103102a02c41ff884b0a6621ac185884305460dcc2188cc910da1ad4433925f1065) (q (ReplayFast.packedGroup 6 0x44c03080b505920ab4316815711fe2434131819d880a240a0abc01b00c202d416482ad0c5a044c7e286b5215e055c230819d13ca0de419bc4870f2a2e42156c575181e1ec43ea809516b1067600d806102ae118435a90af033a0de4395419d816a0e3c08986b51f220b248f58655233a416c607858b0772432c3b287d482af44d44f99135022628041bc8a17080a49a205ac38f0aea11c42c486e324fe02e405a85e107760674013406180360cdc089805b23d63f1435a913508fa116c0e4815706d217d42f485df075a0b241a88e8502ce196c111822f091a01841568eff041e18a44f2849b080a3bbc9128dd3079637c224dca7522c22c02246ca01142e101424487a50dae0ebe10789f2875b47ac089810508e247c41fc927f003a193490b8775028606ac77f84ee839323fc48681c91262250c34e89468393118447f90af039212143d286d724a2242a0e4c48d080a0dac92f895482af006c35a847d08b60cdc089805b23d63f1408290af0b8206341f081c908c20cf43568629090e099c3cd879d0f3e0d947bd86f30b16165c2cc869319f218b482d881f075e0ee40518775078e00740a184c300e603340658e7d1baa0eb472081571d550eb60918667075a055c61e8eaf1d5a1d0417b831b16290eb67218e2905ee212c0b6849a867b0ab41074337a3d6194c297905b07720072183c47d06e61d4c7f08ad6855b1184857874d0ee6121c29092608393006c089913514021d5c50b840509121e9436b81c907f2194c75941c99c823f1489a8655041e39f45828f43040e3aaa0cec0951151045e8be901b0e6903f622b831503920f6200dc01b08fa214c07e84b9023d03f623e811f00b600ec1d9847d020a13743af8159075a03f482d8bbd0c5a045c0ce84410a4a48d20cec159109d045e32b8f4b05ee361a085c25923e903f623e880880b31b5c7c88278803703f402c847d0036047c23883f5077610e421b842507f2190c8f891eb16c242bc5de810b0eea045c34c9159220e09542c5904f06d23f5c1b292a71401042e2128569012a0c1c7f591df0559006e23e811f08fa016407e810b0582016c16491eb061e11c41f087d50ef20aec31f87e9066e0cf43f1856906320d6c448812d0cae194426184ef033a006c7798ed11e060f1484047e387761f8a3f4d1eb05921f543bc863f0ad20eec5de82c10fd20d141a887e38fc63a123f4cdff03d206aa3f1c22d01d11f5621d8312821747ac04a810b0c7e15a43b2811f060f2ef41838e848ecb15a404a835106b60d14156c891055a04b2183c223045e07a40d6410b812a11c43d883f702160ee41568569025a377c1a7889081fb016423e80fc8577041c8cb40fd81fa047a085c7b107ee450c1dc856881fb18dc3f486bc80b311f408f8bbd10921f5423e805880d70dcc1be8a0880b347ac02c85ad0c860b0418340598216451c21c8437084a16b416082cf242e2d943ba865700b200a41f087e31d02141442a806b05761d943b4905f0dca03f403680e51a5101ae7098e7900d635f242ace491c7e38b47608d34860f413c2df818703d2195c1848307239a088c8bb48498faa11f42d688490c861af23eac85308fa0eb40ac811f177a1f52429c47d023e11f431b86bd0caa09441fc87b120b60b1c1dc871710c9213e5008461159649ca424c251058211c48f8914707f2109432686450e2e1a3a421c461090e1e6c7bd8693221a1e52189c313011a009a40ec2450ec11286160913b20da12841844809875a05647a246d988c61b623f3c0730246012494788528fc733e418383ac8fbb0b0467c47d583d23b9a3e5c37125591f161228dba891b253c202894a84c72e6c246826312751ec621290f08af7150c09645698af615a409643138626009a030c0610bd206b23d4c25d0f2b099c562477588760eec1aa927e8eaf0de41b98b348a5b14b4298812c8e9f0ee41fb472f880a122216ac75705a91b9e1d984c107f60aa494a431387820c4a356c37924611a9616091828d3b1014369456ba34615ac3d54629a43a2b545608acf0c522b3233fcb1f1636300c57141a7830607740d3462998063ebc290461786d63fda264c3950f550a9e26784c90ca2448a089c395054d043610681130e1604321c0c453101d0436089810d13d6185c1068381143e20244b64381871a0e02086ca1b140a2414106811313d6043422986b70e3e1e54314825d04f21d143a5811b0daa25b433f8fb70446089c128869c8cff27e41ba85450f521742314c82b143d043650d8a05120a083408989eb0c520dd42298795021a097433f827904a226d43a58fb70b2a1f52086c617143e27ac1068113120a18a4229863b03ce02743e58ba912da26d43ca899f021a276a33fc1e710b518a635689b5143e3df408d896c8033006416646178236044e0898a18897f16bc7dc8e8716ee1cbc111863d07ba0d64901432999a20f72089c11f02260ca425f89eb0c2e118412e820d0ae211641c78b5908f242640209053228a162c34a88050f2a1d3a30bc3290c2e0832089c329041a12fc4f58905022618a43888461136a20744b6462984a21f9c50f41139cee044c128857121e622f225fc9eb097e24143918629171512fe4f58329041a12fc81b8a1e897f24141068617097e18a61b98a048c2f46fc50f432986522862102c24504ba09e43a28f7b1796) (ReplayFast.packedGroup 6 0x158429383b9046e08d2192c47701660c9239ed1b913b91ce60458dde864b16f419246c982f6493439391ac8acf0db439e4085810a159a291c6b519a2133c30e878083871ccc3648179038500864e589a10502008401e8523206e2c4c0d980c113ba215c4008739086228440f686670206091413987450e8e3dfc39d8733234e45f40be81fd01f203cc3f4473993ba286431c80fb1f1a1ce43ff87431fb1148e81b8a2482b7085c5aa912d0846056a010c9b71396268401e8021144a199c2914801826a2622291c119240220021ebc103024e2772140c11912dd00864db89a11982008210dc6ab073a11dc74390cb1cc60d8428a82808043272c08c896f02f6091c35589dd039a286492684730e8a148c051839d0b5e3ee474383d7184600847318223043520060c089dc8fab09244138e4e807b00f4503476b815e009a108c1ff04220eb612e916e807b27b41d6876b023225bc01e81db13ba401c1078a190e8a20043ea403d823206cc059825d12de43440e289a113ba21dc5e084710e8a1d1c5f38f7b0b460c9c392877107de1cd40bf803d0b1621323b5ca21023225bc40389b6835b1aa40d641c384a2070a3b2c3f90f6216047db4683872e1f722b3c36d2015148e7bf9066875b27b408c83ad12de2884511825b0ea21daa0c2c18522250eb61948a25075a1aa420bc1d70c86055429182230cc242f4344432993da046444141ad99a209445bb8765082e08b41948ff3035a1a22194c4250ace1c5c34183290c19220e4b78a1913ba07344e5487792de21d650c89a113ba46f45a048738e4e49322fcc5290bf121b637c836290d7113c1ec41bb83761d143f741cb873a173a0c0c25903da072c926412783da060201ecf7b17961cd427d8f7f234e45f4028863101e6168c093817d007a020c0424869872641b2433c34d07e121967888f3f05da360204cd27702020262431c5a30e891d9e35886430ece216e321855c8c3f135430f48559f3e0152429c1351f791a3e12387ca838706a40e1868e90a3197c69d484f81aa2252425c245026a46b410f81fc81e3151407848498c722e6a41cc25d04ae2c3241ac3770911202612e825b14991ff6123899a8983095c7fd403b807613023f4c0ed0d8a41d23f1c3b922c51e861b987a08e87162c3a147d59ef63dfc80688828e87077c0598742810b021436347bf9682264a3cfc24712b91d0e1ce91208e5302cc2d99120890315541b884810e524452240c4450ee61d0c2404795880a21423c0c39d096a17f23bec2c1064d0ff61cb91a2878321dc6f441ad8c3a04b20c3c26b0e2e06b40d581870782050c09643279ef611c48a68bcb086a0ff201ec195007a0c9a3bcca0906ee27d2277c25109dd0e2e187838a8473041c11c477588d620d2300d0830c010ca635483288ecb11dc3c0475787fe1df23a9c66f118111fe122847e855b096c15644bf8d5612fa274c01b0219019e27480668e9311c4914474184b63ec2291c6a90a4519162d58645058e29e2397c25904ba096c51d46e78492282a180c7fd0e062f2c39a917d0c5a162c051881e85470ecc23882c1072a14cc82e91f106020a8c1fd84b51ef1148e31185228dc711144d846ad84b2485234ec551183119261cb900e8c771aa40aa43ad8d520eb2314d28b13e110c6218919284ff092413f435f85820e5c1af4601a09e16022f4caa708fe2a7a2f0c65507f1177e23888ca867b111419e44ab8b2a12aa2dfc671233514b60b090870a1a17e2290c53d0a0e174c2df44579bda357c0618db8857b19ac22b90ec846b19b415e40e9846a03a41e0410f88e2043a284c2c10f7d0d7e238836106be42d418a850f206113be31f86450ca213ba1c5c38b0ad23872277c7170d1113b633c824d1399137625290be898747ac2b444b98cae180224dcfe7208d1236296830888ff09344f8440985ee0bac6b543ad83ae08b40aa864307590f5e2dc8648875b334423f863a867b0dc4295433788fa395a183c5150a120c22156c25d04ae28fa0dfd01d037d09de1be88388437086c20441c9888a275a0cec44713e1059e22189e8812b46d432286e680c30aac04a834480b31aa426e401b803611c402c80b900c2055e22a80b500b60f5a05cc5732325018602c801b118e0ecc89a8fe90972416c316815680b311f408f8061003644d40e48167016a016447f890d0172162c47e90af04ba06747444059803601840e48167016a0e3c8578fc5226a02e42c5805913e627941bc83651e8a099c2028ace80b342bc13b846104ba0d9434a837900b2201205cc38f0aea11c485588910bee02e429783fb055909de50b8a0106f24a7a0e4c471054d059e91f801b1f8a018489a81c904ee27cc4f4862923d61a9413386ad13ca0d942028b9b1e8a18b41fc82c906a237ec0b381b91d6d072600d86a5003644d40e44277803609dc352833c84ef44d44e88a1704ee1e743528a010eae1cba13bcf85180628aa030c0611fd1098e13286d880c301841d9865520b5055e0ab826312622524494893b122e11843ca903a84c72b241318461221a201436b919104ed098e49c892d1282044c48e4157a46a055c35689f308c20cda0abd23502ae11848868803100a1dcc36b8307090d055e4de89d1131e278c089c1510e91018623e8061023d02d61c78471058214cc27680b080c3006c35a90af226a))) (q (q (ReplayFast.packedGroup 6 0x57e1b9926e80b304ac02c810d139a264c0af924d0b521d344e387730ead057e4c989d1249a1d147bd8bc7137d01664e68059086209644c989d1138e091c926846108861d147fd8f7b06f213244e1415580d63fea095c12b02aa13a447c89a906fa09647fe89ce82ab04ac0aa891f126e249c02a8f8f2499055609589a906fa2a7c12c87ef0e8a3dec2a689cf088e3ff4406810d0c6e2aa20a9c9bb0a3e26f2095c9a9025613a40aa8937126a054c274912b0c7224ba0aac45f04b2055457f844704923ff487d8c19200a0da41bc83730c1e15141ff8aeb15e2080457b4155a1ce117c0c68259139e111c1248ffd21f63064802836906f20dcc307854507fe055457d8af304022bb20aac24908be09e487d8c190e8a3dec266912b0d2a18bc3ec412b825623e20a9d0e7127104ae4e68a9f0fde1d147bd825921ce273c4e88c1924be118434a854506d20de42c589c30a66078c2fd40efa00a0dcc1ff8b4881c30df42308547183a09f422185450486091c7fa8aa081ab0eac185405d82da3772019c03313d900f67f287530ad100ce4e580211446046402e803303b600f41228a21046e25ba019c03d00ba2884346896f1342091433282790e8e040c0948f8518061ccc39287451efe1e0c3e68553081e2624413884b051a04440be80330006039437a80ee80bb28f412282750e8a4a747bf896f0e7a1f3c508403d939604644f6898900420784553805d03be00f429387450e8e3dfc7bd872501aa2d4c55e8add14a604d40bd83410846045a06ac1e113420174346929d0cca077c01081e1154e149c3a587210e8e1c943a2872d007a0e9c2e08319018204d4070817b231e209c03f85450a96156437880d5025643ac527412b820604a48f681f1070a1dec3c840d582a606f4279817280bb00f402e81df1586202c0f08aa302f62b9412c8a6915c249340a88f3880bb26240ef81e10042213c02e8aad15a62c9c521813502f61994081826501aa092c2a291b7223503860ef89b680bb017406ac03d074e04aa02ec02103c22a9c0ef8545198209d43a3872500ba2af44298adc80bb07842a2805d01aa268202ec5eb03be017451c40d5849a04d40bd8873032501760ef8ac703be175c0aa81cd15b500f601e811903be078406a802100ba17cc2f880e10f02057c3468aa704ea1d2c3908d2b0a3614cc294822f02c2058c2788135153a2aac0a8817505e63ada0b1c0731a820bcc746415f955a04d40b1405d83be017473e81e1004205840af84a5001a07fc1d585f5045e0acc16a41ff86120a641174163955a10bc58e414588120b9a02ec05d03be078406a802102c60e747138145029a0384185822f1ba210241448b4b163a20e494e8b4282c700840f081df0f02017406a87f30bea00843f9865b01c221442be8163004203841568aa704ea1d147bd8211045e0a8c09184d10df604d425381f9157a2ad45558abf0e6a2f2c0ff929d0a92184427d878d080d0a8e03982f31001084615685c100420b3c25787890ef60e2455e8a3715562afc94e821115720a8c55d43898042030409a807307120c842c344af881a102c94e8b53178e2c420b1caad0d3e2c7202ec1df03c200842eb85ed095e201c73e816300ba0d82403c02103c244642f581df0fe520061788d3c8fe714143c0ca9514b629dc544827f14c1035642780d48df71bec0b5816f1aa11bee75d81691b251a86357866307ba3a1a2c3c24b026a156c593858715b91a7e2ad8b268b0f4934393918e8afb396c09a84a7157a2ad4556844d049a096c87c44098afa1024432457d85ca0bc41798d6e81ab035401e457b9b023acc16f8d7485cf0b9c6bf45019b163d540b68eb4894f1e0451b442f95a62c9c0bd87f281c32bf45518aef158609fc57240d581aa0382117ca47020615f2070c0e1025716bc095417780ce1982095c6af0bee197432b85290a5e1a8434f822d045e10b4217860d0af503562808021094e12bc2eb81df0bd6035409586fb0d41035601084a70bd6179c2f681df01aa480488c84a7131234ec7dc866304aa161c272830b0afa272c4c485e913da268413981350e9601cc39082f102ed15f659f8ab115d22c2456c8b170cca0602280c1e10079008601085010a4707842b985228a03008411a803c87af024c3db4235812615f422c87b682b7056c28b81d2843716bc10d422183be16cc2804021934208d41108021004b15c435a84590d0e187493c91c7074e470c84c84b5012200942fb402180422b92110c119049608d435a88010cce201c22c857107da4804343860f0f520f5c5818ad314ee07b40bd813504410f5e4b783d7136d201e01089ec900308d44008a25042f116435a85710d0e18748138223238e085c1ee917b0259200611a84bf00422ca20bbc2f302ed0fb635a81df08b215c41d391c707da1a1a3ffc3a3040108d611a89ec8fd3218c9264235846a26823c0c13514650d068d683410321149e13a87ef04ba2b7a140c30f0a4d08d611a82808e731aa48e388210c4a295411282231fda15941ee812d0d42141c3304235846a1ce42348a248e7321d412d803d0e722f043a28f7f1ef6044434a87438146227a39cc2351449149e15d8471072221042c4860105921ce211bca2508d2289413e89b6846b0c5c01e408b88e61164335830f072242ac2c482bb0cc60b240458347176a) (ReplayFast.packedGroup 6 0x2840da8149039248d410987a1141a49bc4f3421393e249bc51541c98496117c009862d042607244f389d3088a4a620e4c543039249ba109ca0d13e6278c22284c0836b27144e0882313a1065e0cb82130196028408289a7036a0da41bc825f133106d6050899724f2497c4d241978426032c1178197052a0de41b480a1036a041412f89e4836b028493c824b06f20da422f825d0a862f043a287471ef63e1434a858b036a111c40a89d4836b0da408289ff08f20c3c3a981b4852b032c109822f06f20da405081051402097e23c830f0ea6058c0dac35d0bde06d2117c0a1019608bc22f825f088e49bc24382858f360a067bd855884bf028493c89f10a862782117c9f308be49e451584470e55084e095811911fa08462a188fa832f3f6c02c41498232117c1ab8211090d04ae08c890c81970524065812b00d6065c50489a3104627ba0cbc0cb029204ac22f819717b608463cd87a51ef61b5c1d74197933627144f3824b04fa2ef44d84149819604641ab890d11f2242448088fd06e20452095c9f3134e28a40cb8a0c81970284065845f023211f42f486bd0256052410889ef144e2ef4109881103ce38e2108c211132e233c4f84211829209f45de82a28293269c51488cf145504ae1178bbd11ed032e08284790cd618943cc821d2176088c1ed8ff50666160a05ac6250ffe0a741d190a30aee0f52050c0a113d202d431b8bbd014202d408c810d133a117c4818059048a26cc12c924d0e9a1dcc8738a130502065c182907f062e42ba050c0a10c6e02d2050c0cb132e2ef402c80cb016a046408689ad0eae1e6c3ce872d1f0a300c4f8826f0d52274c050825f0b16329482a40cb82320e1408640b5816a04644e3899d142e240c1258461029211d44f4812b04ba2f043a2874b1ef61bcc437858b177a26cc13e8a13071e42ac05880a313ee0de493780cb050a42ba0a4c0b513d202d45078a170a86276205ac0b5177a01642218119029226b447e89f3132e274c3d4854702f6092c4f78211080a17ca108c1ed08c2199c22184850da61e6c4f8873b0d6a336a0a4c0b5177a04644f9844313a604343d483ff109102d65de8059016a106420d8461134e278c0c089bc816b2ef402c8ac9048a04642c882790e8e3e14601874d0ee61d147bd858d021a11e42218149060a3fec108836906e602d43d5924b13fe128435a8294816b280451480b514191646564858d021a0914221890d11ee118413e820f029224243a284051ef6132447f458d8886117c1ff81488ab327cc2a4cbc713a5150e3d38bc686fb289c1be890a847b08f42a1427b92ca25d413d897080f327c402a89ee80df01bc2ac807889b31e9436b924d12c9057e926872702bd10864e98c4713d50f0e4f0805513bd0a4e357912c82b715244ba413b8b621aac0ad92928253110c12d824708c6040c5e083051b764ab43a287470dae0ffc20283711efe3dec2458111014618bc3338735179604a42c685910b8a171c316813b13b616b44ea413b9ef62f2c33380510206168c079863102fa02ac375873f0d8a1d6c210829302760f0c26c462f921a287c1fe8a00810b1554042460f92ca25cc4b8880d04ae258a2a4c46104ba1522305c9eb0be71a944f24281891212141be82808a73111c4d243e981f61d020cfcfb3033e1b321d7c3af178e083c4e9430d9c8e3d4c1f38f4480f3040c242879b1efe1e741348e89173645f48d381290a7213ec31783e90f22416403c830c8603118c02a8301255117c650b900713b117b61a781d28baf1f7c4bf422b943a311c4f0419f8a2e0fe2080c0b30d3102f618780bc813349dc04c81010456067a25cc6550971173616e8f308b57096492688111f5916a68f5853486030da47c28300845f08bc4864483890625c214bc66d052d15f62be89728b2b27cc1808f850c51161e4cd8a0d13ae05ec3f4457d8d5a257219cc6af074e0c3c46885af08ee3a1c5bb80af06ba18f437b83390bed01ee03d802682af11c40ab454b888e25ca2a4c79f2009149e221896a89e7111c50e44f1933e203450e44d1943e09ec4cf44a1942610144fe448392ba01544b940ad872202b221ac813072e10d42504459812606aa11fc201047e0a5a056c2c10d320c0c05780ad09050a062218a12811711c4335845901160a02087c201047e043a266cfe512d512be107874d0ee612241b88968894f1d6c3e485a08423101410844838542009a217c25b1ff1108e4de900713550e2e223805506ee3ea21c4c44313650e1690f875686570cac5a04307848e4ab2173c4e70e8615b216ac247088636ea151c9bd1372264446989ba83ef182c0fb405980b2270214cc55300dd0a263a9838a82eb099c4f7899702ea279a13bc63914dd08de183864a845f242448588f510aa1532108c379090508063af914900b5016608c805883ff27241ff89c682eb11842ca85550fa105b60498575249e17320b1c5ab061e1d4c25a83390552461a0b0c4051069057e123918e825748fc5018a1702be2672070c64d0fb5016647c8059025626a40708161035a27420b0c2510a8e09dc22185451fea271a070c4e9139a09442b980b90d6a188434489c7247e33444e2860f0c3a1d5c1ff83b1096a00743ce8529034217dc1e683950522270a02cc8f900b204ac4d480e113a2264c0cb83171389016647c80591351)) (q (ReplayFast.packedGroup 6 0x27c44f9835f082d02060428069000e059c05089650206118c242879d0e4a27044cb89ef13ce26b4125855506e212040bd8265032619a436c808103ea04cc09a89e507fa0e5c4f58d7f01ea1f9a042c069000e02844f48085080a0ffc075c9e50d3227aa042c16712ca118c242879d1f0a265c4f789ad00f212ac18b89f280d3001c03489e907fe10144f283fd13d501a600389e9000e059c050806912ca118c242879d1f0a06cc4cb89e700f20214065c6a915cd021600389ef132e059c23184850f3a20bc4e081a10ee21e6c7bd8f7f018227cc273917d234e162c04289e50c92019a042c5550522159c042841d01d60f3a034c00700d227a203bcf7f1ef61dbc8d3406980d2001c1ff840513ca04044f54069800e059c05089e912ca118c361879b1ef60c944f9826905ce019e2ac89ea8047265c0e489c0800f05640658007247e008c4ce8067080a0ffc4cc86a5133d019e3e289928047001c91f80231406019c2f88a0f0656118c243836906d6468c4fb4067848e019c5078473052626cc13f821b1429019e23183e913b1008e0338247000e48fc12d84630206030403b924d02f61d146dd8f7f1ef610141ff848b02220144034862f0cce049c34a869300461cec2cc80fe80d3118c12d924d0e8a3dfc08880a709160144123923f1b76101495680c10d5e01a44eb80ed026a25f2076c15f06421b22034c103030203cc5fb8b9701da0f24034887d0dba048c362407784b6491486f848b08c6096c0888067048e001c2e080c1022e26c419587570c2e26d403b91350c5d045e245846304b604440338247000e48fc2e080c1065612143ab840500ee31dc31740779ef6014408186670d2a1a4c27d80770e76008c2d180ff83e21bfa03bc17d02fe073a033c007138e2714231832b0c2e1d5c4e183fd1391001e0038993048a11744ce844313263dfc7bd88d10f8a269c1ff811708e2267a003c25b0252001c2208413088642bc033874523e9019e423824704b6118c0818f7f1ef6122c088805107da26cc926817b014e1d1c39d872503e207bc4688341142e04e409b86950d9e16642cb84a2800f0cac2318485000e437c12d84631efe3dec24588d1142e1a4c08b83e708e2283a003d0df08c60cac242840506321704060848707061ddc85887570252091c12d8f7f09160444028800702f6008c468862e8047040c33385a30e7607bc07f400780a20c642e080c107061ddc3e386e9048e001c055802300ee168c24f402384b6040c7bd8735004626f44da89af0cda085c357864308e614cc37e81d70cc245443d8823100cd008e12381df04f21d1c7c28c030256008c2d881b502f231bc7a6412b87da28aa094c25b138e46ec7bf8f7b11a204ac4e883ff022e11c44e440cb82b2032c91f8129048a05844cd87cb1345058691f81290f8a118c195848706d2058450984a107fe468c50d4161a47e118c2438bdb20fe0ff43bc4129939a27143478992800f01441c187770dd242c400340cb82b2032c094899d07fe10144cf8699133104a60ac812902c2284c5a087471f0a015418b8a1482c3032c0b0824504b6110c1ff840504f21d1c7c28c03062e289c4ff869909e104a60ac80cb04b6118c0948a1716821d141c88f7f1ef6122c938869507ce18b42c5881f141d04a60ac80cb02c20cac122825b08c6030422183ff080a121c1b4812904f21d147bd862f24e21a54316858b103e286c26889b4825310141ff825b08c603040d98b410e8a3dec31792710d2a18b42c5881f0252286a0b0c9c707fe10144e486991385032e12d84630142032c3e281970886285c4ce8b410e8a3dec1c892710d2a18b42c5881f0be2283a0acc215014225ac0ac83ff080a25b4352896682b30584050896912d608542938159247612243ab836b12da259c2d78648842b058410a80a10a4e25744b5897112d20ffc202837112da259c937839712ea190c389421582c2084e05084af12e1058605081610426234407e421392d60ffc202821282c302844b58971243e05843ab821392ce1a644b641f58aaa06843b885670522107420f8889079904ee0118227027507268fb897e836b085c4f0419782061f142098443133a0c941c4818113b100964f486d3004a27c20acc0a102b504ae4e382d5132503f6050852702b5032e4e3899305aa2582050c0cb21ce03f408c809d0142065c0ac80cb06d22254095843b209607d48b385b506b612320cbc0a10232032c5de81e70f9e04340cb8ee71db638c41f386551dc9065e065889506a6459a095c2a507b6389c02240fd8142032c070c10508f61d4c13780fd0c4e038425640fd820a0852065c1970256032c08c80a1020a043423a83b307ea41e428a8bbd229203f40da924b246a18b442141b58142032c08c810d08ea41e45de862d025611843d48693100a1b5c10788fc8257269c0cb81050142032c08c810d076611d41fa90790a2a03f45de812b145626f48938a0c81fb0ecc07e82bc832f032c08c80a1020a0804086409588aa041423a83b307ea41e404a867106220fc2065c119032e032c0da81c904260dcc4cd42138232248c2a18920839324941b98ab6836b04640cb80cb029206d41b989e70a86275a0dac119032e032c0a488f9049623f41d688fa829324341b98a0c8197032c0cb899b134e11144c98115132d032e0cb80cb08be) (ReplayFast.packedGroup 6 0x8c0038025010a055c23180a10e5e115418c92790bd2022c03780a7012226644ff8fcb0b5636ea053c66702062874279899f13922f440bd924d0cee1d143a3873b0e4a07e41a040918806401c6dd844713c101be3338463132226bc4da89bb0806111c037408b9402287c515840305150216012800700cf1154050896112ba257c122817b249a1d1c3928341026a256a012c023000e0e9c8d282210b6620b421683611f7e1f5a011c02513de0094045802300ce118c4e08997135a279c125817b0aaa2f6c3ce8725032604d44bf4067804a27bc0128997010a008c0458025000e27041c8806708ee198c14b8589215627ac2dc840301222792033c9ad00ce27ca042c0230116009400389c1132e27bc4d6839100ce27cc3318477215616242dc808501230c3c1c88455053a02f40ea88171135021623189e507160c5c4f840678d2e274a011c08b08c6009400389c1132e27bc125802300ce0c944f3843d17b627c43cd8f7f0109019e4f789f30122279c03389f100f20c043f6828113d50246231844506e22f6c7ef879b1efe2f8c8d383e713d5019e33583f313d6100c05a89e4804700944e08997049627bc04584630046279c21e8bdb13e21e6c7bf8067010b22942104067804a27bc04584630046279c5ed879b000e27cc7bd8be300cd008e19280251382265c12589ef13e6008c14c89f08047001c22a802513de008c1b4837713ca0c3c14e8283017a428c0428302804700941c88022811700940404085812215947df8817107500960038085014e00944dc89a3139a05ec92682470e8e1c940458a09088a4ab41b589fd2292286c0e689de8117091c22a8341026a262a02acf7f09163dec5f1927107ce286a012c0a7010a0094003825b08c601544c98991048a03fc13e827917b6269c3a2899b052e3dfc4cf8c4713290156231824716821d143a68f7f0ee62f6c02a89b104fa283404587cf1409022e62389d680ab2d043a287471f0a015412384630202022c3e787391439022e08784d104fa022c515410f937a2f8c4da410196821d1c7c287451efe100c62383c3016a2752079cbe30e89029e08080f3010a118c012800713462734504832b088a121c1b589fd2292286c0538a291d0618b438289de814f091c12d846317821d147bd80a70e81040619280f3010a27340128007145204040878a1a8203217c0d9840313fa02d42af8a2681e7021400380f308c604044cd899301fe2f6a080c46316821d143a6877317b627140808a0517c644cc5064101839a275a079c1b3010a009400380f30202264c40d89a5064a157c4d3410196821d143a38f7f1ef63e142458055064a28ac5f1927107ce2872079c025000e19ac07983f3133e100c08040f38cd602140128007048e2d043a2874b1efe3dec390848b022e0c941c883f3024e287c079873524e24ab42c590cb1f7e27e44ed85d7040e04d428e8172824f100c1f39271016a280208bc66b064a0fcc4e889c9014f0f9c9384085800e02840428971014e02844b0824500d225744b4895f06e203d63b084190836032e0c08962814f02844ae895f249a1d143a38f7b1f0a1534241873912e902160508971010a0284034896112ba25a41b8811512ea032c3074085804a001c050808504ba029a042c0a112c2091413c87450e8e3dec7c284830cd60214053c32512e9021623086950b160e441f990cb12da3efc201896680a306044eb4025804a001c1098051088a27144cd80ff168212243a287791efe122c8a48a0501f6275a028c051042501a62228968804b001c01280850206029c03484131372268c4e6818113bd01a60038025010a029c23180690909029e12d810308aa01442238117048a03fc13c84890e8a0da41bb8f7b024e029c094853901ea2662094c37706d2115418784770cc642ac2c485b902520a7405e830b102e4832094c413135e06044ea4127a23e26ec05a89ae822f0144223846308aa1efc4c989a9139e1d34123827d0ee627442448391061e11dc33190ab0b120ddc2dc8817138502160508971014200940038455010a103c2a5895d12be09ec90f848906d20ddc4b380f5853a0c3c23b8663215616248518816810b02840ad866d243e169c242845f12d90096003802500a202142238a270cd60c941f98a291436150c4ef408580a2111c04280f50a7203fc2448377020302d44cc40ff848a10ba07ac051088e0214195848906ee03cc19280a681e7096c5e0874506ee0da47bd87350b1621048658fbf13f207344ea40a7818218bc0e689e2810b1efc4e7874d0ee612241bb80b5138501a63e2832b1549014623184850f4a1b5c3e287be804b001c0508051004a152c05a896680a30284934837712e10096050832502b5001e00389e9004a0ffc20280070c1601a2012c00713d2001c034808108c6059c242879d1f0a1c943cd8f7b1efe040c01289c1132e20bc4f38629049602144d6817b04ca06640888051014e0e7410d89f30cce1cd48eb85990b2e47b42c5862d03e207bc40f86cb13d6064c0c883b106364162042c007004a01a4040846302ce12143ce89e71f0a18a43cd8f7b03be04ec4f982690e6a2e6c2c5862d073a207c0334025800e01a44e088d1004a27ca040c0a112c901a600389e901020ffc20280a1000e01a4042896508c627044f789e7135a27944f5881902ea)))) (q (q (q (ReplayFast.packedGroup 6 0x19a059ca130026300c50d87f501021dcc250887e80ab01a408c8971025201dc5138447048a28a405989b91b762f446018a1300aa1d147f040b3888e118c12285a5090e0da408b8a0906d602cc4fe91a3025704ac50d411786d2001c0ed8093011702cc071407780d204644b88129000e01dc2228235141101de00381ad04b6118c1228a29255a08d41b48a0906d627f403b856b143501de1228dbb04b601da034c129048a01a4231825b0116111c08b90af246a04cc4dd827d04f228ac3a282971efe08aa099c15b000e04a4034808b022e48d404981db252242bc223847d0d7a0e44141820113fe056495584f2822f04a4034808b048a001c1288117026604ec410923e827708d40034133888a118c11a813a822f001c22284130882096c2318103048a076c0c18685247e045c50689d723ea07b41f487470e46070c23990790af21f9208bc00703b6060c342923f088a118c12289d707d2083c07987228117118c1228007022e054c0af808b02221d841b883770ef202040998a04822326ec40c89b08117045c12d8463048a001c18c809302ae0da41bb82791b761d143a38f7f1f0a0444051808b1832300c2a28fe50f6e27dc2848133141d022e4ff828307fa022a0afc11702a6056e884800682a7096c231824502b6054c13e876104f228ac0ac874721f63e1430a8a170d3a28341b4881482b7001c0ed815706d20dc405980e30126282c28f8a0c82b30ddc500851f13fd055e12292ac822f001c0d6800708c6091408b82350f9604ee4d8827d1419045e003824503b6060c34287cb022d04e660780df030d045e2318245141a275c1f4820f0b4a28143a284870efa1de2034c11700d204642a54069822e001c08c823500d1045e0948117000e04e408c895f12e6096434e8c1921f625a42a28615099904e600381ad0252045c122813906e204ec230811912e904ee3b0811912bd04e60038235023225a208bc007023204e44b9851f022d04e608b818303b61a144b48461104904a609489cc82570fa44ef41298252118c095813917b61e747c28287139d04e6095812904b6118c00389cf138a111c1248fd30222028c09c89a90ec23064145836906ee15144e18fe5234607fa09cc51f027104ce12d81331fa630641458c470a8a0ffc4eb8fe513b104ce50589ff13c2024c14180fb01160662095c129026604aa09cd10913a104ce23188248257001c11a89c4825304644b04117a21225d2087c3770f2904061c7816281fb09640de40f583be1ca2053c479014d03b61d3816c81cf195427740df8c7e1f8a06ac18d000d032e07381f6811302240c240b18d6a0a9a053c1050439027e26a8608807300e430f40918aaa020c146408b942a0ffc50e40858a66035203bc0771ffd020623982c123e210d203ccfb31ca9019e3fa877310fd00960f18cd480473e5c601401388021d5a003c00701423fa2003c0a10046259400380a30026009403389e708c61abc25f86290fda3dfc7dc82550221019e01280230026279c22280a112ca118c00380a313e609a436c917d0ada02041b5870913d2279440183ff099227aa012c0230026279c4f78371014225942228007014602cc13189ac8027008c0128067002627ca033c0250142008c4b289c1132e001c051917d0e061c947c280b3135a25fc0bd824b026a463c0c9807f0a8a470c87589f1180627a2012c0a1004625942318997000e028c4f7802513e602cc4d6826502221c0c7c2831700f10096051917d0e0e1cc4059809f1359008e050847d023e00940428067004602844b480070166257c25f857c810b0284011806712d2001c059809123060b04080406781422574123802312d201a44b0800712e20dc405980f512bd008e0508fe90046009623180070146096c0888f7f0e8a47d43df4023800e02844ae89610046009400980a112ba028c4ba80b312be019c0bd896b01fa037c1ff84050b1625b40588966804702844b0895d000e008c012c419083602cc065895e804702844ae8007004602cc4af924d0e8e3e1418b84828047257413d80b312bd004e89a8338800f028423e811f000e008c009839d0049004e0098023000e0214040c081073a279c4f9805113d610c42ca40858142001c011801312ca27cc0ab806f93d6014680389d2804b16bc73190cb0d5e1a84297915b0bed004e0378013010a00940118051043617a404580a7132644d44cf81cd1329029e222827f255a273c07681351319022e4c887b313750146081899b1362271410d8a0b0cca0142037c013010a009401180a112d2257c10d857c802702140128023000e022c08780a72292045c00989a7133e150c4ca4013888a091c926827f255a36ec3a280ed1efe3dec245806f24e218b41f38013143901be03789d0822f108c4da40a7814e043e8a480a1020325744ba896d048e03fe1d6896281170214012808b014e03fc080810f022d049e5f189f8822f04041228445016a2662087c245088a4ab41b580ed026a2602080c4451386264c1b5830681ff11144d489af048a02d61b592ac814f1ff42c389b081170214050802501160246034896712ba257c4ba836b09b2496a045c0a112d1021601181df010a0eac39440858046001c1ce82210b660d8446387d6804b008c4688023074e001c012829d017a07542e990cb1f7d01be09a898e804b) (ReplayFast.packedGroup 6 0x125a080c66f0ce204b207fc5310d621c7c21286b1095a08b432b865d0aba18342b0405988a6016207ac22321c503c60038a2481df001c4db40eb800e0ca2070c00713f5037e0038a0681ab001c4e540bd8ba204dc418403b8b7e00ea05cc5d30fb902d619a8efe8167051420480b310ca0ba478b40b385ea4972056c00721a1029e42e8bca8143001c499892b128a25647828952811731640964077848a06ea036c67f1806473c590406b88da10fa030c0830aaa065202cc6b70a490156167806c8037119c3dc400780aa0cdc0034013861e426a003c077011602b423c810500d6001c00d80a100c2004c4d689b1021e26ea003c0ad0116004c00387110dc6016400d407780ee001c00980f10036004c1c480598116004c0568059016a26b2045c01b00d6029c04580ad0026028405e8059017226ec4dc8447016502e600989ac8117004c371808a814f029c0098389015a01644d680b388c209741b340a7802626e2045c461002602b402c89ad04ba0d9c4dc407780aa022a035c01300aa23da00dc06b137a004e03b80c10036099c23080ad00b2035400384e9014e111c00985470166042c40e92430eb244ac3a2836906f20dcc30886130a8a18d47bd86950b2e42a43e186c1107e20dc6288846816701dc0538007015a11e400d81050172037c03084470165037e03b80a7015a0164060800709d2004c4f440b98182001c27480a70036111c13389e706e64a5c31c89d2814f030400384e9015a006c2308059014e0c3c05c824504fa042c2a1874d0ee61ed43ab80df071e1c442ba8b0f1c3a2c2a06fc0eb142502e60538007015a006c05c871113e102e600380b9017a06742a38b2a817b01ac23e876c8173059c059c54713dd029e060800709d2006c0568059014e042c2a1874d0ee619644eb40a7800e006c05389ef016602e44f840b38036030400384e908c2059c059879b1ef61522053c33d13cd01861c78575020202f4030918500b6029a03bc055000e13a400d821100ed02d635a857319a2133c30e84b5003a14a42fb8369022901de02a88fc8037015400384e908be006c0568059016a111c03580ff04b2045c40e875906f2151403b8055000e13a400980de803702b402c80b5088e19cc03580550036083422f80ff0292207205ac0ef015a0164035800700aa03fc05a8a2b015a01ac23e8110816b091412c84e908be01ac07a80b506ce40140708621145504465b08e770e2206c2077c0ad00b201ac02a8111000e13a422f80ff04b203bc08b881d06ce0dcc5a780b91699045e02a80b481df091412c845f022201ac02a80b501de2072088c06b088a2832087c37324bd03fe03589f281eb01ac2218a1681e326a44dd8013136503ae00391d1144d03860358b51000e0ffc27440df80d6285a05ac90d00d701ac5de80ac80d7015403580591fd101ae05690e7015a037c02a800709d203c400980eb177a091422f806b121226e4509825901c20552035c055000e13a4078801301d62ef40d6824508be206405a80e1022224040358760816b240c05a89b281e303ac0038bbd035a091402a84e908be0df43b089ba81d7001c0d690af01c248d206fc0ad00aa001c27480df0026117c4f789e9103203844f340df800e06b44f840b584b20c12059c01b021a1d5c243894306e62c6a056c0551fd1006e00d8006811713a4003408583ba1fe2040c1d7045a037c11186430c761d943d886230d1501de05e8a0080df019c056405580de001c0e5805480df046402a839d00ee27cc4b28081218e0b04037408180ee27cc08c896504d22914003805501160e740f089e50166279c1b584870db20d943cd80a30b160d84865808104420f044d64081a19a2f9c3eb4077800e01541ce81e1010202d403b80850a66431c4c78e7d01d902d61ce80f48117110407580b480ef020402a839d00ee431c1608533010a39f404540eda1ca3952045c00700aa07848728e55130e401c4be4077810201541ce811900ee431c4b982c1049203fc4b6408180aa046400380b3011601dc040408b800e015405980b5073a03d404540b5a46a02e491f408b81da096c00380550166046403b808b016a03c412489ce81e34ab41b589c2816b091405a8463255a0dac4d78dbb17a2042c60187410e8a27dc4088126816b02d44ff40ed800e0154059811912ea01dc4b9811912ce25a41b5925e81d715d41eb40b38aea3f94076408ba46a1b9c4fa89691b7609e420184050e8a28145f18a02810348d44f98a2b140225d45068249016901de02a8523000d01a6044876a80cf0eec8a34055800e01544f7811912ca118c03b8067011606744f8847f1032279c03489eb0f9e02044f4810f13c901a6049801300d227a424280f11fc9022e03381ad000d019e03b80550232259423189ef000e27cc045819d13e220644f383910126019c4d6854d095614ac401806906ee1c2427580ea80cf019c003408b93e6001c04589ad067a08d44f3408b800e09444f9826908c6076c0c1868513ce11141b88bdb1fbe0d9436c879b0c5a162c0518fcd050a08b44f5832705360b2409c407780aa2702034c40307fe279414189e880cf076c045405582520914034811912e2118c03b8a2700aa019c50480b306d627f4040812a8167111c0ab4067888e118c003809301660a5c7f28283143615144fe84ed0806)) (q (ReplayFast.packedGroup 6 0x1d143168f7f10b203c46568639022a05d203bc12701d606f405680770107002404180de815b049c07581bd1f9e15c406081450d6a18842f191c7042e06bc1118227028e075c30e80f101ea0dfc0c5812d0a5217dc1b483a10266030405682730e961c8437987450e6e06640708065019a033c0518e8503b204340a785170c7205c4043820b031e07b40b140f58266078c296865d1ca902b6056814481d706f4010813681d303a407a80eb028635da0acce6b1ccd029e51a8a991522029c54b41499dea171477b406b88a20c3c035412b8256052452f8a8c8293154c2a88a588257282452e855b152d045600e810c810703540998135022a465404181bc822b1c943a38145049621e40cc408381820514099813504960c640c6809d01060a340c88545038a086410f91f50e8e1ccc0fe8bd7022a464c09c411587960f246d6814d1b8102660c6809913e90416285913c81cf376492440d38d762e8a058c4ff21b1026604c88fe8143113c87640998106002203bc6b50291011608c8136803b046c099811b023204dc022811b177a16b40cc80e101de0194022905b077210dc8a887b1177a440c8f5811908ea04140a891611a46352c6a981e303d2007405885c10a5e353406990f71a8a17d40bb4045977a440c08c862d0caa195c08d80a1026601148e98077025206540b38151221501de8e9910301ce045405990e50a0901165de81190c5a046c05086570caa18fc23a8105008a0fbc03b834d1d0a08cc04c843e81cf474c0cc81510226442c0ef40a1836a05840e181c9022604aa04cc42524fe18b431f86550cae01dc8a386512206018c1c7809901ce116c0ac83da8133078c04e8dee80ef028c8f5835106b601dc03185f70bfe0f1c0f14077836a05840e181c900ee04aa022c65524fe109408d87630ca2195c31f8bbd220647ac08c809901ce1a1c0f183592232395402240998142018c1c7839501c202640acce7b03e105262b98cd1099e187400e84b50bf1017602e8d1f1bce05a46f0405d80ba34640b58d1680bb05bc02e414381ea0b6c6c4411180e641f48fd8d4881eb03a407582f105b235e2075c2f505e61732074c57b1d660bdc1708f2a81bb088c82040d783aa04a4132817281a30474003408f8d6e176a044c0410dd90026004895d02360522004c1490012265c12d86bb13461adc55389a50d62269c31982791102266a004c149132e096c00489a30112231440789a5133a110487d8615132500264cb8149023a23d45d3899b08da096c2e08633134a042c4c98009134e2b9c4ca899103ce073484b899f06a6216a004c149023a23d44cb825b174e266c31989a51326091413c874b0daa1d147bd84530e3e26641ba8f7d0e6a2f2c4c8862d00122674148808f0a8a170c7db86870b6e088c11386230c3a4724157812d0a1a3c7a047d1a112ed02261c0814880df0e4c0884069939a0564127815e80cf0c3c1c6846d0e1e18041b1404580c604aa021c23b0452011c2a281a905fd00f6083843308720424013805f07e9001e00380ea802704a40a88194800f00cc2388007073a00f40098043059201141ad80e304d60eec25c83f6808b17ec32f85fc80870e74238910707ea33e41dd83b900d2050c25a40138ade158c00983fb07f1004e23882c7002500f6003839d08e247ac00984b90356303c1fc82c904d5004e25e874f078d001e238801301120084003804301c2011403780dd035600f4892808f01a215fc7108315227203a4033907881a3022427184e507b6026416480e8811f136c2d4406f88e202240719107011e0b2401383bb00de0fdc7028657016501160108013000e010c23880d1035600f48928069008a396483c865700cf190c2ef81f480870b041cb91a30d060c24068810f0355001e003804300ce0e5c03491a28087001c00a8471002602240108e7b01c2010c04c80b305920d341a48027047207dc3d8404389c216a2003c015001a00fc0a18043000e41b42d480b301c1001e2dd811908e2004c01080d7072e07bc163834d069e14d40fb90790f62479c0fc80f50a8a067c0e981bd0ea2001c0a241f980421a9c35e866083ef0fc422d865107b507be1fc865701320382074c26b004e06ac340804481270d3421f406f877644940748225035100f6112911c802701bc01980eb08e2004c8f5809325220e4401e8569012607bc1a24013812600cc075866f25220ee4009863f0f6101be03780ea800f001c3ac41f580421af40f8c505026507be6ff845882830f240a08fd10361001e0038daa8067001c0194021800e00820f0c0071089077e0038ae8838b001c0e24063800e018a0edc0072401075e0038b1283ab001c51e41cf800e408a0e5c0070f0d0726003893e8387001c49541bd800e288a0dac007128906c60038406835b001c20541a1800e0e1a0cec0070819066600389dc832f001c5704195800e2c0a0c3c007162106160038a1882eb001c4b74173800e290a0b6c007164d059e0038b1682c7001c5514161800e24ca0afc00715e9056e0038ae482b3001c57e4157800e2ab20aac00714d1054e0038a768293001c4d04145800e27b209dc00710ad04e60038a10826f001c4834133800e2622095c007123504a60038ad2824f001c5104117800e294a08ac00715b100ee01d8f88822311a43de410f89b63882085c4530d6e) (ReplayFast.packedGroup 6 0x20e00682cc80ff388c69881691c5501a67d982be80c7018c78c81171e39018e0b380591ea9013e0ad81571e3100261238008808b3d640878f44806b00d478d8f4502b6363a01ac0351e2a055c6b94035819a01646c340239c6a38c40588e328043013c7668edb02b63572003c0230042001c0044023806a011409b81e1037a03c404180d5028a056410781850e8a00747bf8175195a008c46380ee808b00d40788083028a41340ba801d030a119403b812704fa2ef40774035833203540a2803501de004c0c281cd01e900d60a2820f0e8a1cb40228133006a047a022c1370146029444a8174806b05140d98083037602b40df402183320514123813b04ae00d40de802101aa04dc0f6820f0e8a3dfc7bd806301e2199c2a18185003a11c40ed81750e762f2c8d3817f02fa18b407c820520f204e201ac0d5028a00d4009804502ea091c078820f01e6008a01ac04502ea076c01a81270cca05140c280690d5e03540f68261030218b45aa80ee80d301140ba8185200e03c2022c045028a0354107874703da00d4093866504ae4a7409c806903b605d48f681cd01de231c0c2406981aa051412b929d02721ebc06f8035024e439c0348095030901a60a2854301e100d62a981450ce6199412b824702762f043ac87450e8e103c20a875100d2112c39687251f0a19d401a807f01de20a40bd84f50e7603f426a81f30b1e164c30d407f828a095c5e087451ef601fc0a2825717821d147bf8247013e1f840c28c4701eb2ef40ba409f8b8205440a24035828a091c2a9825717821d1c7c286750e961b543a28f7b0eb201a43a8840f0b8219cc0c6813b029e47e409f80ef006a05e40bf80d50c2618443ad87c900fe027c07a815183c203c409b83ad039103d634885a0813f170434a80f104da074401981ea80ff162c34a85bd01e100d609d8145027e03bc2a9825717821d2c36a91f9048e1d1c7c286750e4a1d147bd875908961d4420a840f0882104433291a901ea1cec0c9807f006a07cc10184d5221a03c40a8809f02d617441b484a70a6e3a0c5da83dc82a347e43cb85cb0d8205ac86d413f8aa6095c5e0874b0daa47e412387471f0a19d43928759082a10443a2866510c220a40bd84f502a200d439d84d503e604fc38686c10b1e14ea0e4c23f03090716048849502e607140a981551eb107166be8f37022e3cd20e1c223216506d684e805481170f1c04540e9817601ac0748164832f34440588d128313371468781171b8d061e6cb81631ae505c61a8817082e7363c6cb81491af905c67d985ec8047008c09c40978312060c04b41598a86066203cc65f174d013e0278157019a355a027cd5b00b23b2a016cd371cca00b408b804f1ccd00b6016804f8cbe39c2016cd371c0600b40278e611c3e012c7328e670396397c17c8073030e41dc03c80550dc241a43c587bb02e605c41e485c902b239b40cb8e68830f34dc701802d009e398470f804b1cca061c3c786e500f20152027cd371cca013c0a941af81020afa027ce710caa013c15c8e651cde0f8c7dd87690dca06bc060917f005a380a0d7c3f9021906b61e28bfb1f4e05ca0cbc53d032d015e02b820707bd06868c5883c833f02f40b685d0833b3ecc28241978a1e094a0cac6570f61064647e84fd1215062e319898c830f0b3c0d64177859e06820b9c2cf033905c6167849880b30bb402c416d8a3a01620b3c2ef00b1058e175805880cb019402c416186de01620afc37b00b1056e174805882af0bcc02c415585c601620a9c2e100b1052616f8058828f0b7402c414385b2016209ac2d700b104a6169805882330b4402c411785ee0162087c2f500b102c617880588133142c04c405380a602c2081c5d3021d03d612b87d481af040427b40cd85ca0162009c767003a004c08f406380ee1aa40314013a266001c0094069889604e2009c0ef0042004c553811901ae440c01984730c8609d43a38f85001203340cb815502a241e475286af00d103360bd811901ae09d43a29103004200cc0668117039e061c0818c3523b103364149135024d004e08c80d722060084019816d032a054c0b9812902ae056c009810303da3a9407a80cc81a3079406881e8822b18fc3a740d981b20f941f18e36822738bc06c83e71dad03a61de84ba819f410c067814881c3356c6af85c71ac5033e82185c70b923bf2059c0b30616016205ec36d00b1005600a8e7b1bfe0cb46da409985fa2232048c30901d20162040c42512a101de33985c10e1601da030c3230aad0166070811313fe1adc4e1813512ce279402c8a0113aa073404089f880b3038408989ff138604d44b38061133201648f589d5068627e2030c0e1022627fc4e189e5048a047447f811513fa11b40858369026a259c12d82790e8a3dec5e58f7f234e1adc5d389f50e961b5437987470e4a063404c85550122018404e854f019e02f46e5411581c2044c38589fe82272794089825713a9044e08a8a0101c2044c4fe8633089227d209ac11b01c104560708115026a23fc191883701c249442ab87450d3627d209ac11d01c1045608d89668227044c89a89f882270f8432040f5849a19940bd8135241d03ae05d8312819b1abc09340ad83320544077407780ee020e06a8245028901de06a812701d606f40568083026601dc0ee80ef028a066406088790226))) (q (q (ReplayFast.packedGroup 6 0x38647478dfd1ed6392c0728123009207ec005404f807606f4791403b805600ec0278f12807700ac00a80a90076021c0508dd91e8e055c06a403b8056005401d808782be018a029ce8f1bfa3da475c8f6b1c32014c7c580b68077109c0158015015200ec031c1831e8d00ee01d8dd8805700540548d711b22137c03c82af0566075c006803b0f81005605480151ae22e246c580b11b0600ac6cc81cb007312740ec834d07a500ae6c580b11b062e2428d80a90056021c69981cb1cf634fc07387d701b604c4693402b9b1602c46c18603039639ec69f8d8b0162360c69383c903f600e4089816d13990056031810f022e146c08e8f41002a1f5c2808eb506a2072c1a78df91cf63d6c7458c070e321c7438a802f20d21e8c015818d013a372200ac117021e3d0466980a903b60054745816f025e075c1d98092825f076c05480151d1602d46e48351039637e424e8e17005604bc7ae401983d201ac02082b50952129400c83be80c7146c031414982923d2408b8d84829302c40ab8d94826f04dc0a48d7d0286361a0a4c15702a63cba09bcf451b1e051c79a4135820e0edc198413381423762094c1d7030e3bfa08ccf1901be3d02071c0e30232054c0a841199ab205246af40f3826a04dc7ac81671e3503c60798f1b01e2363a082c1d9037d038e7748d5d02aa3b4a042c1631d9e3ba402c8d5e801f003c0de817509b617940cc81c91a7215fa007c0850fae003c33e8119033206ec0de805b015a02cc73d8e591c0a0f4486483550bd6038c6d280bf9caa23ca042c1bd00d9003e08e81330bd617540948119037606f40598e7b1cb21fec70283d903e6003c00690cb0fae0b340828085023602fa042c1a704460212099c119037a02cc72c87fb03e6003416681c909b9049e0938f42823306640de84db0bca07242bf81030a7e01b443640ef81de04cc07781a11ada04646bb41a181de051c0ad8f08830b04b41bf823c82d724545368a73145a29ac0308a7081cf069443340b98bba0082036c06d01ce02e48e980e681f7044402e80c5018e344c684816b1a15039e03681db01ce02cc09081f71cb1039e03681db0bca179c2e981c703de039c01a406d83b601b40c381bf0cbe02cc272809100da076c08e80fb0342016c056833b077216044848185098607aa0d0d1d303b601b40c3865f037d05166fb81171a3903ee0ed806d030e06fc08d811d03ee045432a865b0cbe178405984e5067e43942c081f123d60b042b4812d01f607ac0d08537005a08740c2813b028a06cc09184d50c063c042cd406d823604742a281db0216004c0fb8221033e01b44bf82ad0316260a0cfc9cd13de0ab4509929d144d01b60cf81df13ce27044f989f108fe01b43e987ed0efa05b20cfc20f055a1d1c7c2871b041e1d1c7c2819f138a282c6018a02833f083c3a586d50e8a18cc0cf877d145508864808909121a23f412e86331215067632b865511e60674048421f9db6382c0988e30843b36f477180c91ac9086e01981ea828b3b8477b80b11dd9001e0a2800680d301a400341af835e001a03cc079000d06860d0800681d303a4003421991ae001a10bc86b000d02060408006842b409400340a18142001a035c06b000d034e069800684271fac003408f811e001a033c067000d03fe07f80068217042c003406f80de001a108c869000d082e4078006841320ac00342058efe001a0b2c165000d080e38780068403231400341218242001a0ffc3a9000d071e0e3800683fb227400341f98fe2001a0fbc775000d07d636d800683e7498c00341f1978a001a0f7c3a5000d07b65d3800683d32dc400341e5a1a6001a0f0d03f000d077e7e3800683b711ac00341d988da001a0ebc44f000d0756359800683a711bc00341d18d76001a08dc11b000d073e1cf8006839b0e6c00341cb871a001a0e4c6b7000d07163588006837f125c00341bd892a001a0ddc493000d069624880068333123c003419388a6001a0c3c451000d058e0b18ecd02ce357207ec0fd000d058e08b81631aad061609d80e1021e045c76d418382ae3d520c0c007061e11b422882a9098d05fe09d817f0b923b6c08b8d5a82ff358476f81571dd5049e7228e15024e3d3a07dc007071a03ec6c28d950162363207dc007071a03ec7a481571ead03ee003838d022e043c7a1400988ce0024002874101f6278a09cc393000d03f624a8138817b03f405e890082fb06940e8409f800e027c330417b8e3e001a0bcc88f04122e120bbcfc9000d052e0c1814b1f3505d60e2800682bf1f0400686ec800305dc2ce800082b30e542594151822e3b520a7c4e51c41051612890931f6e1c5c302874e817b02f407e8908827f045c0588d5a8277357c76e81571dd1047608e8006827304d409b883302ce3d6209bc11700b23c7a09ac1871b1d04ce0ab8143019a35a2094c6b9000d049e0988072815b02b40938cbd022e2dea093c15701622e0a056c0ad16fd047e71f83e71e79044e1cc800681b3036408940fd82be058450440f99da2359c02c8ef281eb368402c8f2481e703cc0a980591e1903ce6be81291ae503c609a8f3480af140c02b40ef81de3c3c6b581531e0d03be0778059026a3ca2077cd75025235fa06fc0cd02b6362a06ac10f009e37647aa40ad9972043c666409f892a02ca04acd8b028e3cca019c11d0065) (ReplayFast.packedGroup 6 0x94004800d00be0b140f88033010a047401e801e810b13942c0403d80f207b400a80090596022402f81f1058a0b240ec8025010a072c0c38ddf205a2db400c8181212100ce0e581d909520ad405687528013076400a8079061e061c00482c3053e0a84001803d006603440f5806b096e414406b860700ff4284075406b825a15a42db403d83b201e400a8025010a03b2012c12117fd007e043813a8013016c00a80790396061c001811d17fe02b40358bb9003e377c5da806d059a38f408684b103e21afc155883b0eaa00940048148804b021c774401f83b201e400a800317fe016c0428041003e39540a68dff011a04d4013401f80f2010400a805b0396000c5ff80ad00d62ee408e8085205a07ac69d8111011a02c40138077181e043200ac01502ca080c0f681cb030e007c6ef8bb502ee02443808507040a0a8408080e90a41007e0e5807f0396024408e82030396463402081870236000c0b281d909be141c329853502020a24102806b01d2420c00f849b077d005610181ed03960c3c0c38109020e026c2a28ddf002a010401380bb004a000c01e80d10122043432980d88113040414f805a810b3ecc0424079839601e40594085840606dc0b2407f860603ba039cd470355008e28d811d00fe010c01180850166022c872802d1caa132c01788f301123a7c06380c91bca1e4c6d840238086146c001802300fe024c039851b05f2356c07085c91ace35840e4814e8127000c28d80850166022c872851b1caa262a045c04300460b0c16286cc810b04e4021c07f0046146c043834f0086358c04285c31ace003c6b04085810a39ec1a78d6306a2346c0018fb302e239546a181b914c5010e001811d00fe02f408b8042810f04fc6ae810f1db501fe04380230a363ecc872802d1caa132c03f8ef31ace3a9408b802f011313e402681b5226d021e28d8163039e02ca03fc65b0caa008c7d9851b037a027c872802d1caa01fc09f8c2f054200144bf407f9d423bc47778e0d1c66081c0fd8a6480e704e405940439db606f477940238a36038c09c809080130f9c0114005800a02cc00491d305690026002806d0166002487280911f66000c14f8e5502fe262a004c0b323a60ac2002c1bb0332046c0e481c5016643940488fb3023a000c086807f0b160d6c0438005209e070c02181ab1b4a002447840438086025c0be81a90466027414f8018800b000c7d9835b010e14442c5811d021a439415b82b50202377c021833101960b14002812d077a0c4c0048e5512b500162c5811d021a16dc2a082710482090c002890d14563954039408789ca32a43008fa30386052a03fc11d021a02cc87280911f6601fc043811d017d021e2a280470166139415b832f23ce32a487280911f66000c10e8e55005a262c2c280e10192087a03fc003019e273472a80a704ee2a6203bcd3b00fe0f9c6ca8ebd02d23a42030c00313de289c514897110be0182034c19111e1018e001898a80a721ec0b5402b823e3cd2012c1cd015e0852001c053072a018c01580c102360744299806902f607b401290c701663ecc87280030b660d6c1388077010e022407d8072811310ac21491d519e6066c90481e0810f014c1ca90c700060d6c29980b304020744031802b02b232a46d240778182078c941400380a614cc1ca80b3004a07440f6817b040201dc08d8063005603040ff85f71cc613945ee923300060774464402580c600ac0608053072a31dc2d785cf0049000e0298077072a000c315823703e901ce4ad8979131e0c8c4bf406980e6018c03b89f100d2096c06980a318d23dfc3a291f5139d01ce031802b00ee27c403484670b1601cc2d989ba80e7096c0528f750e0e3dfc3988745038101a608d807712e5018e001805d823a0432015c11d00ee242c47e805d0056240422680530fee14cc0e88249072a19e42a285f70b16001202ec05d03aa243202ec05d11fa018c486846718ca028c029839503a606fc213919880c7046c478405d823623f41248f7f0e8a01744888c770fde243a02ecf7f0e8a1b4447e40538226014c001806900c603bc100805d1bb1018e0e886f900c602e4069406983a2000c04880b300c707b410581d70bb101760c38b5902ca17540f6405380a607440f680ef01120242029c003005200ae0c381f88053047400b82cd0f82129459e80b280430b24013400384021a9408e80030432008424e8e7b1bb2074433081130339008608981d103b606fc0ca80b280071a9410c811300da002c0fc8425040207440348021012202cc2fb8e7b1dfe0ac41ad802900060584015805d130500ae06280c7032d000e0398df502220624091813d028a030c03a870d1a4a000c697402183f21a940898645084e0864036820103b604742978dd900420454015404f83d6191c068400b801600ec027814702a63d02005c00b0076013c79681570129013e005803b1af6360c0a180948077002c01d81bd1e76054c7b0404989be072c157402b8bba061404581e2801700ac005803b837a3672005c00b037a00aa005c00b00b23d82015c00b051e037c08c80591b0500560c381cb2131002e00a802b0016072c03c8062801700540058ce3191e137c289400b8056005401d804f001602a401c8e7b06a20d3c3eb815f01b6014a005c0a9007239ec1a8834d014202d46ec8f551b9a)) (q (ReplayFast.packedGroup 6 0x1740078657000100361ba801a8007002c0018009837a0032001c1d9023a007408580090026082408680030036289c00a89b880130764001810b003e28240048062803f018400d401d800625c2005c003001627ba006c139000d002e00e89650016279c004897e801704744f88319001a15444f9801f021a009c005401f93e2003402889f28037006c00ec193039205ec003401b8236000c08e8909003601a4480401b823a00244794019835a0162007c2fb02bd00360ef811d13a619cc009820d038a270400189ef0aa2311c3818f850cf627a40fe800c8017001c007800a8003000401583e500663d9a00bc1d902150056124801a800b076408e80910166005c086800d00060b0c162801d002a07b400486df05420a7c08d86550cb628bc00281eb01a201fc035401582360474001801d0216005c0868015003100760e2820901a2008c77d4015823a02cc87280911f66005c08685050caa01dc00181c5002a2db4088801d021608840dd819f0b92036c65484e51a5a03ec15b86a306a9007608e810b01223ecc05990e5002e0434006800303ae084c15282050236195432d8217003201dc00e890900c2282200ec111076a172472a80db01a2021441d4019823a014c517820f237a256a00bc00d058200462f081ae801b00bc0ba811d003a003401781cb0022005c16684a50b3e03f2008c00d003a00bc07e811d069e0d340e581d906a2044c3eb90e50bb2004400c823104522db4027808f00e604ac023401983ae1312008c11d03961764872834f06a2044c3eb83d1002205c410d804f03ca03743d684dd0105004606880110086115a008c11d01a2395401680431226383c0fd8ef8801b007401780b3015a000c0ec8019004a061c1878021098a0d6c00680111076007a012c11d005e00740ec810b0166439408680030fae176405e81d70426046c08882050caa196c4c780530c72049a010c1d9030e0c3c6ef8bb5040a1314033805b098e004200cc1d9000602b4059812900520c3c262805b002204d4154801900be131c00fc0d1003d00660ec8e3d004242aa008c00d086e43fc00c400d80220034155922c803b001c0de801c8043010403d401d83b600740c3802f0166001c02d81d10caa41e4036915100120d1c15d897f0082001410d808d0041007600381d10caa072416382c90d9a0474009802f003a02f40598e7b0222014c0fb80251dfe25fc1108189055a067c4c780c303164864518402f8cbe001a013c26900dd001e0038137006a009c01780311e96055c6cb4031822e02c46c3402f826e00d401380451b1d009e01381db038e06fc0c38dd8804f07b40af40078002001c07980271b1e3d6401781cb1eb2055479a8cdd00b600e4330402f9b1e055479a8cdd023a016c1a885150396039c6fd8e7b0fae0b341a78e8d1d6e3d8c01784f90372012a013c0070002009c0188173022e054c79b4031806203cc02d81cb01ce00e473d87d70a0a00dc08b8d411b4204c469440379ede3a4c0988e1a80632e5408b8cee804f001c079811d000200c41f3810d03b641e401b8681016a00ec01381cb0939009e01883e7004d00c66d181171ee1009e01381171b42350469488dd0281009e7b78e931b9e386c0c78140800f001c15c80f1023a009c018810d00660152018c8710091009e00382b9023a00041f280270219001e08e8007004e043432b802a804f195c1fc4007800e00341a681cb1fc60d44013811d00b600040d28031007a013464b8df301420fc4793803f0a16197483180f51d4e38441e48207127900fe00080650186370c01f8e751c22197409880f4809b07dc6ec403d80b62e540998d728063009c147803c804f001c006805b0002337479a8fe303960d340508dd90099001e08e8001000e363c79a83511bf6009c78d803100ae1f5c3e08eb703960d3c7b181b909fe012e092804b021a005c6e580c300ea02ac36386ef01ee057202bc001004e013632e83e1009a015632b8f66809b3d94285860320c63adc02b88e7013203e2003c027000e00f632e8059007a03c41f0805b01ea0f140d8878500e22e542858001069a0d3c1648d9f034a0fc46d184fb0d9a18641038d54807b000402e83e70cae368a013c1cb0dd9001e08e8001000e04341f386571e4d001e08e81cb01e2044c1a681d900b60b240d282bb004e001c28c807d03ce03e2003c0f1000235cc009811d0a16001c708865d0442441407a8065026239d2000c0011c8e072c0008e470272392401e8e4d022e34d201ec0011c8e04e469a8c091816392402c81531c7638fc6ec815f03ae1d22000c04d1c7607b401e8e4d009a38ec02a81ed1a6a000c0fe817b1d02064c712816f00f2394465484e51b4e38840648e530b8e000203cc1ed00aa393408e80031a6a0da42e48a0912120c840638da70f26376a02ac0551c9a02c4724405583da013401e8e3a809b07b408e8d350062056c147836900f2369c04380c71c72376c8228e251c02135c72480b3069639fc3ae8e2d0dca01340b48054810f34d4480831d1ca201e46d3809d034638e203cc0c9063e240201ece4906d207640df81d7007a064c26f82fb03c234d491180410206369c72880c906420474480403d816203347268dd91c7500ce1f583e31c9100966c28d2f040e352200ac17909a6222c0b48c44801307640e5801500f2) (ReplayFast.packedGroup 2 0x11b0002197c00480048003002400380010616002c00180090002001c0828081002e03fc0068f15001e084402e400f9e8a0c346c3864f00323d42006c187001a2024373914704f201743a28f7b12d2119c83280a31cc6162c34a8a0c8003001c0828187000a000417d80108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27709 : (runProg 6 (evenMask 217) (s27709,get4 s27709 0) p27709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h92 h103 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1374,(R (R Z5156 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2244,(R Z6256 u75 75),Z2244,Z2244⟩,⟨Z2892,(R (R (R Z7187 u64 64) u74 74) u75 75),Z2892,Z2892⟩⟩,⟨⟨Z257,(R Z4276 u84 84),Z257,Z257⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5378 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3200,Z7542,Z3200,Z3200⟩⟩,⟨⟨Z618,(R (R Z4759 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1865 u108 108),(R (R Z5656 u91 91) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3460,(R Z7683 u24 24),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2052 u39 39),(R (R Z6004 u68 68) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2782,(R Z6857 u68 68),Z2782,Z2782⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4134 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1483 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6380,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2978,(R Z7312 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R Z299 u78 78),(R Z4375 u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1751,(R Z5436 u90 90),Z1751,Z1751⟩,⟨(R u49 Z2497 49),(R Z6574 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,(R (R Z7571 u24 24) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z830,(R Z4801 u91 91),Z830,Z830⟩,⟨Z1940,(R Z5734 u96 96),Z1940,Z1940⟩,⟨Z2651,(R (R Z6747 u64 64) u68 68),Z2651,Z2651⟩,⟨Z3512,Z7761,Z3512,Z3512⟩⟩,⟨⟨Z1135,(R (R Z5097 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2068,(R Z6036 u74 74),Z2068,Z2068⟩,⟨(R Z2813 u39 39),(R (R Z6882 u64 64) u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1499 93),(R Z5262 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R Z6424 u108 108),Z2329,Z2329⟩,⟨(R u124 Z3030 124),(R (R Z7370 u75 75) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z353,Z4553,Z353,Z353⟩,⟨(R u103 Z1796 103),(R (R Z5510 u90 90) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),Z6610,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,Z7625,Z3318,Z3318⟩⟩,⟨⟨Z908,(R Z4848 u91 91),Z908,Z908⟩,⟨Z1971,Z5788,Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3594,(R Z7798 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z1172 u24 24),(R (R (R (R Z5116 u14 14) u78 78) u90 90) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,Z6086,Z2136,Z2136⟩,⟨Z2840,(R Z6994 u108 108),Z2840,Z2840⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4174 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1565 29),(R Z5335 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),(R (R Z6466 u24 24) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7503 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u80 Z399 80),Z4656,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1827,(R (R Z5593 u90 90) u91 91),Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3355,(R Z7663 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R (R Z5060 u14 14) u78 78) u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u103 Z2026 103),(R (R Z5962 u68 68) u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2763,(R (R Z6824 u24 24) u68 68),Z2763,Z2763⟩,⟨Z3644,(R (R Z7826 u64 64) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z1243,(R (R (R Z5136 u14 14) u78 78) u91 91),Z1243,Z1243⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨Z2875,Z7089,Z2875,Z2875⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1381 u28 28),(R (R Z5161 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6290 u64 64) u75 75),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2933 113),(R (R Z7226 u64 64) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,(R Z4288 u84 84),Z276,Z276⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6544 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3206,(R Z7546 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4764 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5667 u91 91),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2603 113),(R Z6717 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R Z7734 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2056,(R Z6012 u68 68),Z2056,Z2056⟩,⟨Z2786,(R (R Z6863 u68 68) u108 108),Z2786,Z2786⟩,Z3727⟩⟩,⟨⟨⟨Z35,(R (R (R Z4142 u14 14) u78 78) u91 91),Z35,Z35⟩,⟨(R u93 Z1487 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6392,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,(R Z7324 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z321,(R Z4446 u90 90),Z321,Z321⟩,⟨Z1755,(R Z5442 u90 90),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3291 124),(R Z7604 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4815 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1948,(R Z5746 u96 96),Z1948,Z1948⟩,⟨(R u124 Z2659 124),(R (R (R Z6763 u64 64) u68 68) u74 74),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3533,(R Z7769 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z1143,(R (R (R Z5102 u14 14) u78 78) u90 90),Z1143,Z1143⟩,⟨Z2073,(R Z6055 u24 24),Z2073,Z2073⟩,⟨Z2818,(R Z6947 u24 24),Z2818,Z2818⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4162 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1504 29),Z5273,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3042,(R (R (R Z7382 u64 64) u75 75) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z366,Z4568,Z366,Z366⟩,⟨(R u103 Z1809 103),(R Z5531 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),(R Z6625 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z7632 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z932 u84 84),(R Z4858 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1975,Z5801,Z1975,Z1975⟩,⟨Z2742,(R Z6810 u68 68),Z2742,Z2742⟩,⟨Z3616,Z7806,Z3616,Z3616⟩⟩,⟨⟨Z1183,(R (R (R Z5121 u14 14) u78 78) u90 90),Z1183,Z1183⟩,⟨Z2152,Z6120,Z2152,Z2152⟩,⟨Z2852,(R Z7017 u108 108),Z2852,Z2852⟩,Z3820⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4184 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1569 29),(R (R Z5347 u84 84) u90 90),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R Z6474 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7507 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4696,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1831,(R Z5612 u90 90),Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6664,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3382,(R (R Z7667 u24 24) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z992,(R (R Z5064 u14 14) u78 78),Z992,Z992⟩,⟨Z2030,(R Z5974 u68 68),Z2030,Z2030⟩,⟨Z2770,(R Z6839 u68 68),Z2770,Z2770⟩,⟨Z3651,Z7833,Z3651,Z3651⟩⟩,⟨⟨(R (R Z1252 u84 84) u96 96),(R (R (R Z5141 u14 14) u78 78) u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2205,(R (R Z6188 u24 24) u74 74),Z2205,Z2205⟩,⟨Z2880,(R Z7110 u24 24),Z2880,Z2880⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4003 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1469 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6352,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2953,(R (R Z7256 u64 64) u74 74),Z2953,Z2953⟩⟩,⟨⟨Z286,(R Z4300 u84 84),Z286,Z286⟩,⟨Z1723,(R Z5399 u84 84),Z1723,Z1723⟩,⟨(R u80 Z2476 80),Z6556,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3211,Z7555,Z3211,Z3211⟩⟩,⟨⟨(R Z748 u16 16),Z4783,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1905 109),(R Z5700 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R (R Z6724 u68 68) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3493,Z7742,Z3493,Z3493⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5088 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2060 103),(R Z6022 u68 68),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2792,(R Z6869 u68 68),Z2792,Z2792⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4146 u14 14) u78 78) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1491 93),(R Z5199 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z6400 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3012,(R (R Z7335 u24 24) u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u103 Z335 103),(R Z4494 u91 91),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z6592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3296 124),(R Z7611 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4827 u90 90) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,Z5757,Z1957,Z1957⟩,⟨(R u124 Z2668 124),(R (R Z6773 u68 68) u75 75),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3540,(R Z7776 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z1147,(R (R Z5106 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u45 Z2084 45),Z6070,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R Z6959 u24 24),Z2822,Z2822⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4166 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1535 93),Z5302,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R Z6446 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7391 u64 64) u75 75),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u80 Z381 80),Z4602,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1819,(R Z5536 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6634 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R (R Z7651 u24 24) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z941,Z4872,Z941,Z941⟩,⟨(R u103 Z2010 103),Z5849,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2748,(R Z6815 u68 68),Z2748,Z2748⟩,⟨Z3620,(R Z7816 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1196,(R (R (R Z5126 u14 14) u78 78) u90 90),Z1196,Z1196⟩,⟨Z2170,Z6138,Z2170,Z2170⟩,⟨(R (R Z2866 u24 24) u64 64),Z7029,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4206 u91 91),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5361 u84 84) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6480 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7511 u24 24) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4751 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1835,(R Z5621 u90 90),Z1835,Z1835⟩,⟨Z2575,(R Z6672 u64 64),Z2575,Z2575⟩,⟨Z3390,(R (R Z7671 u24 24) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z5069 u14 14) u78 78),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z2044,(R (R Z5982 u24 24) u68 68),Z2044,Z2044⟩,⟨Z2774,(R Z6843 u68 68),Z2774,Z2774⟩,⟨Z3672,(R Z7842 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u29 Z1261 29),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2232,(R Z6214 u74 74),Z2232,Z2232⟩,⟨Z2884,(R Z7130 u108 108),Z2884,Z2884⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1474 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6366,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2967 u60 60),(R Z7278 u74 74),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4336,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1735,(R Z5414 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R Z6567 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3242,(R Z7563 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4790 u84 84),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1924,(R Z5713 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2617 113),(R Z6735 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R Z7749 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z5092 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2064 103),(R (R Z6028 u64 64) u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2805,(R Z6875 u68 68),Z2805,Z2805⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4150 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1495 93),Z5230,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z344 103),(R Z4514 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z6602 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3304,Z7618,Z3304,Z3304⟩⟩,⟨⟨Z901,(R Z4837 u90 90),Z901,Z901⟩,⟨Z1966,Z5770,Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6798 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩,⟨⟨Z1167,(R (R Z5111 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),(R Z6976 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4170 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1555 29),(R Z5318 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z6458 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3089 124),(R Z7494 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z389,Z4614,Z389,Z389⟩,⟨Z1823,Z5546,Z1823,Z1823⟩,⟨Z2548,(R Z6644 u108 108),Z2548,Z2548⟩,⟨Z3341,(R (R Z7659 u24 24) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z959,Z4896,Z959,Z959⟩,⟨(R u103 Z2021 103),(R Z5954 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2752,(R (R Z6820 u24 24) u68 68),Z2752,Z2752⟩,⟨Z3637,(R (R Z7822 u64 64) u108 108),Z3637,Z3637⟩⟩,⟨⟨Z1200,(R (R (R Z5131 u14 14) u78 78) u91 91),Z1200,Z1200⟩,⟨(R (R Z2185 u74 74) u108 108),Z6152,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2871,(R Z7060 u75 75),Z2871,Z2871⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4254 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5372 u84 84) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6488 u24 24),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3182 u64 64),(R Z7538 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z529,(R (R (R Z4755 u14 14) u78 78) u90 90),Z529,Z529⟩,⟨Z1845,(R Z5636 u90 90),Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R Z6686 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3417,(R Z7675 u24 24),Z3417,Z3417⟩⟩,⟨⟨Z1042,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z2048,(R Z5996 u68 68),Z2048,Z2048⟩,⟨Z2778,(R Z6850 u68 68),Z2778,Z2778⟩,Z3690⟩,⟨⟨Z1316,(R (R Z5151 u14 14) u78 78),Z1316,Z1316⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6232 u64 64) u74 74),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2888,(R Z7153 u108 108),Z2888,Z2888⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1375,(R (R Z5158 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2247,(R Z6270 u75 75),Z2247,Z2247⟩,⟨(R u49 Z2895 49),(R (R Z7203 u24 24) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z263,(R Z4277 u84 84),Z263,Z263⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5380 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u16 16),Z6538,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3201,Z7543,Z3201,Z3201⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4761 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5658 u91 91) u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2590 49),(R Z6700 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,(R (R Z7686 u24 24) u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2053 u39 39),(R Z6006 u68 68),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2783,(R Z6858 u68 68),Z2783,Z2783⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4135 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1484 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2983 124),(R Z7314 u75 75),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1752,(R Z5438 u90 90),Z1752,Z1752⟩,⟨(R u49 Z2505 49),(R Z6576 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3260,(R Z7572 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R Z5739 u96 96),Z1943,Z1943⟩,⟨(R Z2652 u60 60),(R (R Z6751 u68 68) u74 74),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3527,(R Z7762 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z1137,(R (R Z5098 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2069,Z6046,Z2069,Z2069⟩,⟨Z2815,(R (R Z6883 u64 64) u68 68),Z2815,Z2815⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4155 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1500,(R Z5263 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3031 124),(R Z7371 u75 75),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z354,Z4556,Z354,Z354⟩,⟨(R u103 Z1797 103),(R Z5516 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,Z6612,Z2522,Z2522⟩,⟨Z3319,(R Z7626 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z928,(R Z4852 u96 96),Z928,Z928⟩,⟨Z1972,Z5797,Z1972,Z1972⟩,⟨Z2731,(R (R Z6806 u24 24) u68 68),Z2731,Z2731⟩,⟨Z3613,(R Z7801 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z5117 u14 14) u78 78) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2139,Z6092,Z2139,Z2139⟩,⟨Z2841,(R Z7000 u64 64),Z2841,Z2841⟩,Z3810⟩⟩,⟨⟨⟨Z147,(R (R Z4175 u14 14) u78 78),Z147,Z147⟩,⟨(R u29 Z1566 29),(R Z5336 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),(R (R Z6468 u24 24) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3105,(R Z7504 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R Z402 u68 68),Z4674,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1828,(R (R Z5599 u90 90) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z7664 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5061 u14 14) u78 78) u91 91),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z2027 103),(R (R Z5964 u68 68) u74 74),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2764,(R (R Z6825 u24 24) u68 68),Z2764,Z2764⟩,⟨Z3645,(R (R Z7829 u64 64) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1248 u84 84) u96 96),(R (R (R Z5137 u14 14) u78 78) u91 91),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2197,(R Z6178 u74 74),Z2197,Z2197⟩,⟨Z2876,(R Z7094 u64 64),Z2876,Z2876⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3979 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1382 u28 28),(R (R Z5163 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6292 u64 64) u75 75),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),(R (R Z7230 u24 24) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z277,(R Z4290 u84 84),Z277,Z277⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6548,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3207,(R Z7547 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z4766 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5670 u91 91),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2604 113),(R Z6718 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2057 103),(R Z6014 u68 68),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2787,(R (R Z6864 u68 68) u108 108),Z2787,Z2787⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4143 u14 14) u78 78) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1488 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6394,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2997 u90 90),(R Z7326 u75 75),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4450 u90 90),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1756,(R Z5449 u91 91),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6584,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3292,(R Z7605 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4821,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,(R Z5748 u96 96),Z1950,Z1950⟩,⟨Z2660,(R (R Z6766 u68 68) u75 75),Z2660,Z2660⟩,⟨Z3534,Z7770,Z3534,Z3534⟩⟩,⟨⟨Z1144,(R (R (R Z5103 u14 14) u78 78) u91 91),Z1144,Z1144⟩,⟨Z2075,(R Z6056 u24 24),Z2075,Z2075⟩,⟨(R u103 Z2819 103),Z6951,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4163 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1505 29),Z5275,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6436,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3051 u91 91),(R Z7383 u75 75),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4570,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u103 Z1810 103),(R Z5532 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),(R Z6628 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7644 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4859,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨Z2743,(R (R Z6811 u68 68) u108 108),Z2743,Z2743⟩,⟨Z3617,(R Z7807 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z1184,(R (R (R Z5122 u14 14) u78 78) u90 90),Z1184,Z1184⟩,⟨Z2156,(R Z6122 u24 24),Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7021 u64 64) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3821⟩⟩,⟨⟨⟨Z164,(R (R Z4186 u14 14) u78 78),Z164,Z164⟩,⟨(R u93 Z1593 93),(R (R (R Z5352 u84 84) u91 91) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z6476 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7508 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z469,Z4704,Z469,Z469⟩,⟨Z1832,(R Z5613 u90 90),Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6666,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,(R (R Z7668 u24 24) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z993,(R (R Z5066 u14 14) u78 78),Z993,Z993⟩,⟨Z2041,(R Z5976 u68 68),Z2041,Z2041⟩,⟨Z2771,(R Z6840 u68 68),Z2771,Z2771⟩,⟨Z3663,Z7834,Z3663,Z3663⟩⟩,⟨⟨(R (R Z1253 u84 84) u96 96),(R (R (R Z5142 u14 14) u78 78) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2209,(R Z6200 u74 74),Z2209,Z2209⟩,⟨Z2881,(R (R Z7111 u24 24) u108 108),Z2881,Z2881⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4122 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1470 29),(R (R Z5174 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),(R Z6354 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2964,(R (R Z7264 u64 64) u74 74),Z2964,Z2964⟩⟩,⟨⟨Z289,Z4314,Z289,Z289⟩,⟨Z1732,(R Z5401 u84 84),Z1732,Z1732⟩,⟨(R u80 Z2477 80),Z6560,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4786 u84 84) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1906 109),(R Z5701 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z6725 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,Z7743,Z3495,Z3495⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z5089 u14 14) u78 78) u90 90),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2061 103),(R Z6024 u68 68),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2794,(R Z6871 u68 68),Z2794,Z2794⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4147 u14 14) u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1492 93),(R Z5203 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6402 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3015,(R (R (R Z7336 u24 24) u75 75) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u103 Z336 103),(R Z4507 u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z6597 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3298,(R Z7612 u108 108),Z3298,Z3298⟩⟩,⟨⟨Z883,(R Z4833 u90 90),Z883,Z883⟩,⟨Z1962,Z5759,Z1962,Z1962⟩,⟨(R u124 Z2671 124),(R (R Z6774 u68 68) u75 75),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3564,(R Z7777 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1148,(R (R Z5108 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z6072,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),(R Z6970 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4167 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5305,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2358 109),(R Z6448 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3083 124),(R (R Z7394 u64 64) u75 75),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z382,Z4604,Z382,Z382⟩,⟨Z1820,(R Z5537 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R Z6636 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3331,(R (R Z7653 u24 24) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z943,Z4884,Z943,Z943⟩,⟨(R u103 Z2013 103),Z5868,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2749,(R Z6816 u68 68),Z2749,Z2749⟩,⟨Z3632,(R Z7817 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z1197,(R (R (R (R Z5127 u14 14) u78 78) u91 91) u96 96),Z1197,Z1197⟩,⟨Z2179,Z6146,Z2179,Z2179⟩,⟨Z2867,(R (R Z7046 u74 74) u108 108),Z2867,Z2867⟩,Z3827⟩⟩,⟨⟨⟨Z194,Z4218,Z194,Z194⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5362 u84 84) u91 91),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2420 109),(R Z6482 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,Z7523,Z3158,Z3158⟩⟩,⟨⟨Z524,(R (R (R Z4752 u14 14) u78 78) u84 84),Z524,Z524⟩,⟨Z1836,(R Z5624 u90 90),Z1836,Z1836⟩,⟨(R u49 Z2576 49),Z6674,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z5071 u14 14) u78 78),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z2045,(R (R Z5984 u24 24) u68 68),Z2045,Z2045⟩,⟨Z2775,(R (R Z6847 u64 64) u68 68),Z2775,Z2775⟩,⟨Z3677,Z7844,Z3677,Z3677⟩⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2236 u108 108),(R Z6216 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2885,(R Z7136 u64 64),Z2885,Z2885⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4129 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1475 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2305 45),Z6368,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2970 u60 60),(R (R Z7282 u64 64) u74 74),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z296,Z4346,Z296,Z296⟩,⟨Z1736,(R Z5417 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R Z6568 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3246,(R Z7565 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4794 u84 84),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1934,(R Z5718 u96 96),Z1934,Z1934⟩,⟨Z2628,(R (R Z6736 u24 24) u68 68),Z2628,Z2628⟩,⟨Z3503,(R (R Z7753 u64 64) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z1124,(R (R Z5093 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u103 Z2065 103),Z6030,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2810 u39 39),(R Z6876 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4151 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1496 93),Z5234,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3023 u60 60),(R (R Z7361 u64 64) u75 75),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4518 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1787 u39 39),Z5494,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R Z6604 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3307 124),Z7620,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z902,(R (R Z4838 u91 91) u96 96),Z902,Z902⟩,⟨Z1967,Z5772,Z1967,Z1967⟩,⟨Z2705,(R (R Z6799 u68 68) u108 108),Z2705,Z2705⟩,⟨Z3589,(R Z7790 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z5113 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),Z6080,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z6978 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4171 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1556 29),(R Z5322 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2381 u78 78),(R Z6460 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7496,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u80 Z393 80),Z4618,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1824,Z5572,Z1824,Z1824⟩,⟨(R u113 Z2549 113),(R (R Z6649 u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R (R Z7660 u24 24) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z960,(R (R (R Z5057 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨(R u103 Z2022 103),(R Z5956 u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2754,(R (R Z6821 u24 24) u68 68),Z2754,Z2754⟩,⟨Z3639,(R Z7823 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z1230,(R (R (R Z5132 u14 14) u78 78) u91 91),Z1230,Z1230⟩,⟨(R (R Z2186 u74 74) u108 108),Z6154,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2872,(R (R Z7067 u64 64) u75 75),Z2872,Z2872⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4265 u84 84) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5373 u84 84),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2424 109),(R (R Z6490 u24 24) u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3183,(R Z7539 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z531,(R (R (R Z4756 u14 14) u78 78) u91 91),Z531,Z531⟩,⟨Z1847,(R Z5637 u90 90),Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R Z6688 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3422,(R (R Z7677 u24 24) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z5075 u14 14) u78 78) u84 84) u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2049,(R Z5998 u68 68),Z2049,Z2049⟩,⟨Z2779,(R Z6851 u68 68),Z2779,Z2779⟩,Z3691⟩,⟨⟨Z1327,(R (R Z5152 u14 14) u78 78),Z1327,Z1327⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6238 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2889,(R (R Z7157 u64 64) u108 108),Z2889,Z2889⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1376,(R (R Z5159 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2253,(R Z6272 u75 75),Z2253,Z2253⟩,⟨(R u113 Z2921 113),(R Z7207 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z266,(R Z4280 u84 84),Z266,Z266⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5381 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6540,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3202,Z7544,Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4762 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1867 u68 68),(R (R Z5662 u91 91) u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3463,(R (R Z7687 u24 24) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2054 u39 39),(R Z6008 u68 68),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2784,(R Z6861 u68 68),Z2784,Z2784⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4138 u14 14) u78 78) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1485 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2984 124),(R (R Z7319 u64 64) u75 75),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z308,Z4402,Z308,Z308⟩,⟨Z1753,(R Z5439 u90 90),Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3261,(R (R Z7577 u24 24) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4812,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1945,(R Z5742 u96 96),Z1945,Z1945⟩,⟨(R Z2653 u60 60),(R (R Z6756 u68 68) u74 74),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3528,(R Z7767 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1140,(R (R Z5100 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2070,Z6052,Z2070,Z2070⟩,⟨(R u103 Z2816 103),(R Z6889 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4156 u14 14) u78 78),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 Z1501 29),(R Z5267 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6428,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3033 124),(R Z7375 u75 75),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z357,Z4561,Z357,Z357⟩,⟨(R u103 Z1798 103),(R (R Z5521 u91 91) u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),Z6616,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R Z7629 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z4854 u96 96),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1973,Z5798,Z1973,Z1973⟩,⟨Z2734,(R Z6808 u68 68),Z2734,Z2734⟩,⟨Z3614,(R (R Z7802 u64 64) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z1180,(R (R (R Z5118 u14 14) u78 78) u90 90),Z1180,Z1180⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨Z2843,(R Z7009 u108 108),Z2843,Z2843⟩,Z3813⟩⟩,⟨⟨⟨Z160,(R (R Z4182 u14 14) u78 78),Z160,Z160⟩,⟨(R u29 Z1567 29),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R Z6470 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7505 u24 24) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4676,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1829,(R (R Z5603 u90 90) u96 96),Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6658,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,(R Z7665 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5062 u14 14) u78 78) u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u103 Z2028 103),(R (R Z5966 u68 68) u75 75),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2768,(R (R Z6826 u24 24) u68 68),Z2768,Z2768⟩,⟨Z3647,(R (R Z7831 u64 64) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1249 u84 84) u96 96),(R (R (R Z5138 u14 14) u78 78) u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2198,(R Z6184 u74 74),Z2198,Z2198⟩,⟨Z2877,(R Z7095 u24 24),Z2877,Z2877⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1383 u28 28),(R (R Z5164 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6349,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2942,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z283,(R Z4298 u84 84),Z283,Z283⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2470 80),Z6550,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3208,(R (R Z7551 u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4767 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1894 u39 39),(R Z5679 u91 91),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R Z7740 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1095,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1095,Z1095⟩,⟨(R u103 Z2058 103),(R Z6016 u68 68),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2789,(R (R Z6867 u68 68) u108 108),Z2789,Z2789⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4144 u14 14) u78 78) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1489 93),(R (R Z5196 u84 84) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6396,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R (R Z7331 u64 64) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4471 u91 91) u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1757,(R Z5459 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2510 113),Z6586,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3293,Z7606,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4825,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R u124 Z2662 124),(R (R Z6770 u68 68) u75 75),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3536,Z7771,Z3536,Z3536⟩⟩,⟨⟨Z1145,(R (R (R Z5104 u14 14) u78 78) u96 96),Z1145,Z1145⟩,⟨Z2082,Z6064,Z2082,Z2082⟩,⟨Z2820,(R Z6952 u108 108),Z2820,Z2820⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4164 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1507 29),Z5284,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3079 124),(R (R Z7387 u64 64) u75 75),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4594,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1815,(R Z5533 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2527 49),(R Z6630 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3326,(R (R Z7645 u24 24) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z934 u90 90),Z4864,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u103 Z2004 103),Z5813,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2745,(R Z6812 u68 68),Z2745,Z2745⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩,⟨⟨Z1193,(R (R (R Z5123 u14 14) u78 78) u90 90),Z1193,Z1193⟩,⟨Z2157,(R Z6124 u24 24),Z2157,Z2157⟩,⟨(R (R Z2864 u24 24) u64 64),Z7022,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4187 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z5354 u84 84) u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6478 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7509 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z479,Z4706,Z479,Z479⟩,⟨Z1833,(R Z5616 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6668,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,(R (R Z7669 u24 24) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z999,(R (R Z5067 u14 14) u78 78),Z999,Z999⟩,⟨Z2042,(R Z5978 u68 68),Z2042,Z2042⟩,⟨Z2772,(R (R Z6841 u68 68) u108 108),Z2772,Z2772⟩,⟨Z3665,Z7835,Z3665,Z3665⟩⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5143 u14 14) u78 78) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,(R Z6204 u74 74),Z2210,Z2210⟩,⟨Z2882,(R Z7112 u24 24),Z2882,Z2882⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4123 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1471 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R Z6356 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,(R Z7270 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z292,Z4316,Z292,Z292⟩,⟨Z1733,(R Z5410 u84 84),Z1733,Z1733⟩,⟨(R u80 Z2481 80),Z6564,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3235 u64 64),Z7559,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4787 u84 84) u91 91),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5708 u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3496,(R Z7747 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5090 u14 14) u78 78) u91 91),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2062 103),(R (R Z6026 u64 64) u68 68),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2796,(R Z6872 u68 68),Z2796,Z2796⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4148 u14 14) u78 78) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1493 93),(R Z5204 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6403 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,(R (R Z7337 u24 24) u75 75),Z3016,Z3016⟩⟩,⟨⟨(R u103 Z341 103),(R Z4510 u91 91),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1762,Z5476,Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R Z6598 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3301 124),(R Z7613 u108 108),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z894,(R Z4834 u90 90),Z894,Z894⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨(R Z2677 u84 84),(R (R (R Z6778 u64 64) u68 68) u75 75),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3566,(R (R Z7781 u64 64) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z1160,(R (R Z5109 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z2115 109),(R Z6074 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2827 103),(R Z6974 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4168 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z6454 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7489 u24 24),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u80 Z387 80),Z4606,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1821,(R Z5540 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z6638 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R Z7654 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z954,Z4887,Z954,Z954⟩,⟨(R u103 Z2016 103),Z5935,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2750,(R (R Z6817 u64 64) u68 68),Z2750,Z2750⟩,⟨Z3633,(R Z7818 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1198,(R (R (R Z5128 u14 14) u78 78) u91 91),Z1198,Z1198⟩,⟨(R Z2183 u108 108),Z6148,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2868,(R Z7055 u75 75),Z2868,Z2868⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4219,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5366 u84 84) u96 96),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2421 109),(R Z6484 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3180 u64 64),(R Z7530 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4753 u14 14) u78 78),Z525,Z525⟩,⟨Z1837,(R Z5633 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6676,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3412,(R Z7673 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5072 u14 14) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z2046,(R Z5992 u68 68),Z2046,Z2046⟩,⟨Z2776,(R Z6848 u68 68),Z2776,Z2776⟩,⟨Z3679,Z7846,Z3679,Z3679⟩⟩,⟨⟨(R u93 Z1299 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6220 u74 74),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2886,(R Z7145 u108 108),Z2886,Z2886⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4130 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1476 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R Z6374 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2973 124),(R Z7285 u74 74),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4354,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1749,Z5426,Z1749,Z1749⟩,⟨(R u49 Z2493 49),Z6570,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3247,(R Z7566 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4798 u84 84),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1936,(R Z5720 u96 96),Z1936,Z1936⟩,⟨Z2647,(R Z6740 u68 68),Z2647,Z2647⟩,⟨Z3505,Z7754,Z3505,Z3505⟩⟩,⟨⟨Z1133,(R (R Z5095 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u103 Z2066 103),Z6032,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2811 u39 39),(R (R Z6877 u64 64) u68 68),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4152 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1497 93),(R Z5253 u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6417,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3026 124),(R Z7362 u75 75),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4526 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1788 u39 39),Z5501,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6606,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u96 96),Z7621,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z906,(R Z4842 u91 91),Z906,Z906⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R u113 Z2708 113),(R Z6800 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3591,(R Z7796 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z5114 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2128 109),Z6082,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R Z6979 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4172 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1557 29),(R Z5323 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R Z6462 u24 24),Z2382,Z2382⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7500 u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u80 Z394 80),Z4620,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R Z7661 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z962,(R (R Z5058 u14 14) u78 78),Z962,Z962⟩,⟨(R u103 Z2024 103),(R Z5958 u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2757,(R (R (R Z6822 u24 24) u68 68) u108 108),Z2757,Z2757⟩,⟨Z3641,(R Z7824 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z1231,(R (R (R Z5133 u14 14) u78 78) u91 91),Z1231,Z1231⟩,⟨(R Z2187 u74 74),Z6156,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2873,Z7082,Z2873,Z2873⟩,Z3848⟩⟩,⟨⟨⟨Z244,(R Z4274 u84 84),Z244,Z244⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5375 u84 84),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2435,(R (R Z6492 u24 24) u64 64),Z2435,Z2435⟩,⟨Z3195,Z7540,Z3195,Z3195⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4757 u14 14) u78 78) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1850,(R Z5645 u90 90),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6692,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3427,(R Z7678 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u29 Z1050 29),(R (R (R (R Z5076 u14 14) u78 78) u84 84) u91 91),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2050,(R Z6000 u68 68),Z2050,Z2050⟩,⟨Z2780,(R (R Z6855 u64 64) u68 68),Z2780,Z2780⟩,Z3708⟩,⟨⟨(R Z1328 u28 28),(R (R Z5153 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2241 u75 75),(R Z6244 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2890,Z7158,Z2890,Z2890⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3903 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1380,(R (R Z5160 u14 14) u78 78),Z1380,Z1380⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6274 u75 75),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2927 113),(R (R Z7214 u64 64) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z270,(R Z4286 u84 84),Z270,Z270⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5383 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6542 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3205,(R Z7545 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4763 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5666 u91 91),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2602 113),(R Z6712 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z7733,Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2055 u39 39),(R Z6010 u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2785,(R (R Z6862 u64 64) u68 68),Z2785,Z2785⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4139 u14 14) u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1486 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6388,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2986 124),(R Z7323 u75 75),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z314,(R Z4442 u90 90),Z314,Z314⟩,⟨Z1754,(R Z5441 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z7596 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1947,(R Z5745 u96 96),Z1947,Z1947⟩,⟨(R Z2654 u60 60),(R (R Z6759 u68 68) u74 74),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3531,(R Z7768 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1142,(R (R Z5101 u14 14) u78 78),Z1142,Z1142⟩,⟨Z2072,(R Z6054 u24 24),Z2072,Z2072⟩,⟨Z2817,(R (R Z6931 u64 64) u75 75),Z2817,Z2817⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R (R Z4161 u14 14) u78 78),Z88,Z88⟩,⟨(R u29 Z1502 29),Z5272,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6430,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3037,(R (R Z7376 u64 64) u75 75),Z3037,Z3037⟩⟩,⟨⟨Z360,Z4566,Z360,Z360⟩,⟨(R u103 Z1808 103),(R Z5527 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7631 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4857 u96 96),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1974,Z5800,Z1974,Z1974⟩,⟨Z2736,(R Z6809 u68 68),Z2736,Z2736⟩,⟨Z3615,Z7803,Z3615,Z3615⟩⟩,⟨⟨Z1181,(R (R (R Z5120 u14 14) u78 78) u90 90),Z1181,Z1181⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z2846,Z7010,Z2846,Z2846⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4183 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z5342 u84 84) u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z6472 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7506 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z452 65),Z4694,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1830,(R (R Z5606 u90 90) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,(R (R Z7666 u24 24) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z5063 u14 14) u78 78),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z2029 103),(R (R Z5968 u68 68) u75 75),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2769,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2769,Z2769⟩,⟨Z3649,(R (R Z7832 u64 64) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z1251 u96 96),(R (R (R Z5139 u14 14) u78 78) u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2199,(R (R Z6186 u24 24) u74 74),Z2199,Z2199⟩,⟨Z2879,Z7101,Z2879,Z2879⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3986 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1468 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,(R (R Z7232 u24 24) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z285,(R Z4299 u84 84),Z285,Z285⟩,⟨Z1712,(R Z5389 u84 84),Z1712,Z1712⟩,⟨(R u80 Z2471 80),Z6552,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3209,Z7552,Z3209,Z3209⟩⟩,⟨⟨(R Z747 u16 16),Z4770,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5691 u91 91),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),(R Z6723 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,(R Z7741 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1114,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1114,Z1114⟩,⟨(R u103 Z2059 103),(R Z6020 u68 68),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2791,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2791,Z2791⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4145 u14 14) u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1490 93),(R (R Z5197 u84 84) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z6398 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,(R (R Z7334 u24 24) u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u103 Z333 103),(R Z4478 u91 91),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3295 124),Z7607,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4826 u90 90) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨(R u124 Z2665 124),(R (R Z6771 u68 68) u75 75),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3538,(R Z7775 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1146,(R (R Z5105 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u103 Z2821 103),(R Z6958 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4165 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1509 29),Z5293,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3080 124),(R Z7390 u75 75),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4598,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1818,(R Z5535 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z6632 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R Z7646 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z936,Z4869,Z936,Z936⟩,⟨(R u103 Z2009 103),Z5816,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2747,(R Z6813 u68 68),Z2747,Z2747⟩,⟨Z3619,Z7815,Z3619,Z3619⟩⟩,⟨⟨Z1195,(R (R (R Z5125 u14 14) u78 78) u90 90),Z1195,Z1195⟩,⟨Z2158,Z6132,Z2158,Z2158⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7026 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3825⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4188 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z5359 u84 84) u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),(R Z6479 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7510 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4714,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1834,(R Z5620 u90 90),Z1834,Z1834⟩,⟨Z2574,(R Z6670 u64 64),Z2574,Z2574⟩,⟨Z3388,(R (R Z7670 u24 24) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z1005,(R (R Z5068 u14 14) u78 78),Z1005,Z1005⟩,⟨Z2043,(R Z5980 u68 68),Z2043,Z2043⟩,⟨Z2773,(R Z6842 u68 68),Z2773,Z2773⟩,⟨Z3671,(R Z7841 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u29 Z1260 29),(R (R (R Z5144 u14 14) u78 78) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2229,(R Z6212 u74 74),Z2229,Z2229⟩,⟨Z2883,(R (R Z7117 u24 24) u64 64),Z2883,Z2883⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1472 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6362,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2966,(R (R Z7273 u74 74) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R Z294 u78 78),Z4334,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1734,(R Z5413 u84 84),Z1734,Z1734⟩,⟨(R Z2482 u108 108),(R Z6566 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3237,(R Z7560 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4788 u84 84) u96 96),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5712 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2616 113),(R Z6734 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R Z7748 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5091 u14 14) u78 78) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2063 103),(R (R Z6027 u64 64) u68 68),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2802,(R (R Z6873 u64 64) u68 68),Z2802,Z2802⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4149 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1494 93),Z5217,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6404 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,(R (R Z7341 u24 24) u75 75),Z3017,Z3017⟩⟩,⟨⟨(R u103 Z342 103),(R Z4511 u91 91),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1763,Z5480,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z6600 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3302 124),(R (R Z7617 u64 64) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z900,(R Z4836 u90 90),Z900,Z900⟩,⟨Z1965,Z5768,Z1965,Z1965⟩,⟨Z2681,(R (R Z6794 u24 24) u68 68),Z2681,Z2681⟩,⟨Z3572,(R Z7786 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1165,(R (R Z5110 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z2116 109),(R Z6076 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),(R (R Z6975 u24 24) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4169 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1554 29),(R Z5317 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),(R Z6456 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7493,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u80 Z388 80),Z4608,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z6640 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z7658 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z957,Z4890,Z957,Z957⟩,⟨(R u103 Z2020 103),Z5938,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2751,(R (R Z6819 u24 24) u68 68),Z2751,Z2751⟩,⟨Z3635,(R Z7821 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z1199,(R (R (R Z5129 u14 14) u78 78) u91 91),Z1199,Z1199⟩,⟨(R (R Z2184 u74 74) u108 108),Z6150,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2870,(R Z7059 u75 75),Z2870,Z2870⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5368 u84 84) u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6486 u24 24),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3181 u64 64),Z7531,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z528,(R (R Z4754 u14 14) u78 78),Z528,Z528⟩,⟨Z1838,(R Z5634 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3413,(R Z7674 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2047,(R Z5994 u68 68),Z2047,Z2047⟩,⟨Z2777,(R (R Z6849 u68 68) u108 108),Z2777,Z2777⟩,⟨Z3689,(R Z7848 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R (R Z5150 u14 14) u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z6231 u64 64) u74 74),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2887,Z7146,Z2887,Z2887⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4131 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1477 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),Z6378,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2975 124),(R (R Z7308 u24 24) u75 75),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4362,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1750,(R (R Z5432 u90 90) u96 96),Z1750,Z1750⟩,⟨(R u49 Z2495 49),Z6572,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3258,(R Z7570 u24 24),Z3258,Z3258⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4800 u90 90),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1937,(R Z5723 u96 96),Z1937,Z1937⟩,⟨(R Z2649 u60 60),(R Z6742 u68 68),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3506,(R Z7758 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1134,(R (R Z5096 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2067,(R Z6034 u74 74),Z2067,Z2067⟩,⟨(R Z2812 u39 39),(R (R Z6880 u64 64) u68 68),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4153 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1498 93),(R Z5257 u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3028 124),(R (R Z7369 u64 64) u75 75),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z347,(R Z4534 u96 96),Z347,Z347⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6608,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z907,(R Z4844 u91 91),Z907,Z907⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6801 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3593,(R Z7797 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R Z1171 u24 24),(R (R (R (R Z5115 u14 14) u78 78) u90 90) u91 91),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2133,Z6084,Z2133,Z2133⟩,⟨Z2835,(R (R Z6981 u24 24) u64 64),Z2835,Z2835⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4173 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1564 29),(R Z5325 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R Z6464 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7502 u24 24),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z395,Z4652,Z395,Z395⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3353,(R Z7662 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z5059 u14 14) u78 78),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z2025 103),(R Z5960 u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2762,(R (R Z6823 u24 24) u68 68),Z2762,Z2762⟩,⟨Z3642,(R Z7825 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1237,(R (R (R Z5134 u14 14) u78 78) u91 91),Z1237,Z1237⟩,⟨(R (R Z2188 u74 74) u108 108),Z6160,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2874,Z7087,Z2874,Z2874⟩,Z3849⟩⟩,⟨⟨⟨Z247,(R Z4275 u84 84),Z247,Z247⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2446,Z6534,Z2446,Z2446⟩,⟨Z3199,Z7541,Z3199,Z3199⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4758 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1856,(R Z5648 u90 90),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6694,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3430,(R Z7680 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z2051 u39 39),(R (R Z6002 u68 68) u108 108),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2781,(R (R Z6856 u68 68) u108 108),Z2781,Z2781⟩,Z3718⟩,⟨⟨(R Z1329 u28 28),(R (R Z5155 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2243,(R (R Z6246 u24 24) u75 75),Z2243,Z2243⟩,⟨Z2891,Z7165,Z2891,Z2891⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27709 ok27709)
