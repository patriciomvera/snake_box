import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s25643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 7379472332187444281368) (lf 35736342749201) (lf 35736342749201)) (node (lf 4228243487) (lf 698134917183275016) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1107993268392067104) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 954870333990141982) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751766537) (lf 7527055295275178770462) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 891803996086911014) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007269) (lf 130857454567492) (lf 2007269) (lf 2007269))) (node (node (lf 783705509597364358) (lf 900825483422752832) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3020234769) (lf 6715425585324827770924) (lf 3020234769) (lf 3020234769)) (node (lf 12544200348022960848916) (lf 7305793433487435923464) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3449251)) (node (node (lf 118208171532435) (lf 6715371526736136437776) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 9371765743541136310324) (lf 35737953558569) (lf 35737953558569)) (node (lf 999920077649821850) (lf 1044936278552281108) (lf 999920077649821850) (lf 999920077649821850)) (lf 3195205))) (node (node (node (lf 1597587) (lf 900827137522073616) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 532537) (lf 114359612309516) (lf 532537) (lf 532537)) (node (lf 16577847527) (lf 936839992964333604) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 963862690173468712) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 7379562407478526738462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 127556637646918) (lf 13758980235) (lf 13758980235)) (node (lf 17114783975) (lf 134156392202356) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059469) (lf 954873083104755784) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 7896071249239915102252) (lf 16308953267) (lf 16308953267)) (node (lf 52232641372183) (lf 1107962482066194444) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 31337759301641) (lf 7822230214356251344912) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 9371900851529957670964) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523620447) (lf 1108015260638298132) (lf 8523620447) (lf 8523620447)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 810737553325326360) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 7527172385566955733016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 882790749048438804) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1108015261712039972) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020038157) (lf 1008901984982138926) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 8265105202209998159902) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 5460866824533992112136) (lf 121510062301325) (lf 121510062301325)) (lf 2023609)) (node (node (lf 3556974613) (lf 1008922871206674499) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025317) (lf 7379508373079091216430) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 130857722560526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789)) (node (node (lf 12416393365) (lf 9371846788543219826704) (lf 12416393365) (lf 12416393365)) (node (lf 516157) (lf 7896161326730020814902) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 127557308694550) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 756694358199435294) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 7379454321087469649950) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 108859906113568) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 936857586492817464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 1008905283517022260) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 7527136365566029725736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 747672307484590088) (lf 123709085556881) (lf 123709085556881)) (lf 140204310388927)) (node (node (lf 47830836387863) (lf 7379382255796850196496) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 9371810776238875213870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 129752304451604) (lf 761931) (lf 761931)) (lf 3424565)) (node (node (lf 10551960982613844549654) (lf 7526983234382605828120) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362575925) (lf 9371900858127027437632) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1107975676205760544) (lf 1925351) (lf 1925351)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 878288798419763216) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 8264916047727113371672) (lf 4362346521) (lf 4362346521)) (node (lf 12953575599) (lf 85221278220296) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1098987168514752544) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869319544422404) (lf 1008913529518686238) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 9371729702649489375262) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 130853025046566) (lf 15638012101) (lf 15638012101)) (node (lf 16443547829) (lf 129756332343366) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 954870336271843392) (lf 1187857) (lf 1187857)) (node (lf 368657) (lf 7896017206044386557996) (lf 368657) (lf 368657)) (node (lf 16443416787) (lf 130855843463176) (lf 16443416787) (lf 16443416787)) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 7084324422609508073488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 7896071253637961613364) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 7305793440084505690132) (lf 794717) (lf 794717)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 1008895936393117712) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9371756720948718764056) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 130852286726156) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 936856485638996004) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 1144006675268616232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 1495245658989871172) (lf 15839395995) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16577781943) (lf 134156392398964) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 1008916278633300040) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 7896107278036934131756) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 129757942480908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391773)) (node (node (lf 31338296188937) (lf 7379517363785671557136) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639129) (lf 7527136373262611120182) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 114359275880470) (lf 6376054815) (lf 6376054815)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 7896125281440327368728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 129752775163924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307900154029) (lf 1071957877524463654) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 1144021519413788718) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763674252) (lf 7084324435803647606824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 6051198663690790535176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1908921)) (node (node (lf 83418980840614172431630340) (lf 1008923970718318659) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843415) (lf 7231799298206673846292) (lf 1843415) (lf 1843415)) (lf 3309861)) (node (node (lf 1269907) (lf 8265096187314162008080) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 9371954895824997842998) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1107999867609726998) (lf 843877) (lf 843877)) (lf 3539291))) (node (node (node (lf 13355786375) (lf 878297595452440606) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 6420241643651337650206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 15838961696) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 129756332228664) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080497671) (lf 864791194952532022) (lf 2080497671) (lf 2080497671)) (node (lf 8781505959233624260750) (lf 9371846801737359360040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734800) (lf 127552475889672) (lf 123159329734800) (lf 123159329734800)) (lf 140203706269886)) (node (node (lf 47832447049751) (lf 9371630615761105649680) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 7822338317239982850094) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 6125057704176870785044) (lf 680011) (lf 680011)) (lf 3178809)) (node (node (lf 122606218043535) (lf 9371657641756916432920) (lf 122606218043535) (lf 122606218043535)) (node (lf 499757) (lf 7822338331533634011208) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 1107976775717404704) (lf 1990891) (lf 1990891)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 1138823) (lf 1138823)) (node (lf 6510092321) (lf 7084333434206809341976) (lf 6510092321) (lf 6510092321)) (node (lf 12819292319) (lf 891797947497889800) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 135253889826848) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 774711505823563816) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 7822230222052832739358) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027399305) (lf 114361558589496) (lf 14027399305) (lf 14027399305)) (node (lf 69826975162455) (lf 130857454583878) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 18143082831881) (lf 1008911876090232867) (lf 18143082831881) (lf 18143082831881)) (node (lf 532497) (lf 7379517379178834346028) (lf 532497) (lf 532497)) (node (lf 16443416773) (lf 1108015259832991752) (lf 16443416773) (lf 16443416773)) (lf 3326217)) (node (node (lf 7896026205551489900678) (lf 9371720687753653223440) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11511025036863824265240) (lf 7822320306140008218676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305045) (lf 936857584076898324) (lf 15101305045) (lf 15101305045)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 1144021517400522768) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 8264961083723387158552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953551032) (lf 114359612325902) (lf 12953551032) (lf 12953551032)) (node (lf 15638012073) (lf 127557308809252) (lf 15638012073) (lf 15638012073))) (node (node (lf 9814001136676590682123) (lf 918828892922937388) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15772016811) (lf 7896107270340352737310) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 15973810331) (lf 114912724082885) (lf 114912724082885)) (lf 140204310192311)) (node (node (lf 1204243) (lf 1008918477656555596) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 114358739009550) (lf 16577650899) (lf 16577650899)) (lf 3522845)) (node (node (lf 84122774184073) (lf 7379562399781945344016) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 9371810780636921724982) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321431) (lf 1107967979624333334) (lf 15101321431) (lf 15101321431)) (lf 3539285))) (node (node (node (lf 1543577607) (lf 954846689523949592) (lf 1543577607) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 8265096191712208519192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 828747553654112278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1067481769849749676) (lf 129757942693926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787525) (lf 878307492533633076) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 8264925063722461151272) (lf 3154468903) (lf 3154468903)) (node (lf 5033746447) (lf 1044916486537379848) (lf 5033746447) (lf 5033746447)) (lf 16376496348)) (node (node (lf 954846693886673028) (lf 1144037459110920259) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843413) (lf 1062931985363812372) (lf 1843413) (lf 1843413)) (lf 3227943)) (node (node (lf 1279072873855746060) (lf 9371954874934276915216) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 1564851) (lf 8265042170506912530496) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 1099009161029386262) (lf 843843) (lf 843843)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 878301993499017246) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 180324806475784) (lf 828752501791981604) (lf 180324806475784) (lf 180324806475784)) (node (lf 2007157) (lf 130857454469176) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387275) (lf 954870335600754742) (lf 96216999387275) (lf 96216999387275)) (node (lf 385069) (lf 8265096200508301541416) (lf 385069) (lf 385069)) (node (lf 16309199059) (lf 7305649318299359805448) (lf 16309199059) (lf 16309199059)) (lf 8523620417)) (node (node (lf 87421443301523) (lf 6715326490739862650896) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 8265096203806836424750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1044925283435839508) (lf 1810635) (lf 1810635)) (lf 3359035)) (node (node (lf 999903581552459918) (lf 7379454317788934766616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 7896161338824648720460) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 127555697311776) (lf 1990819) (lf 1990819)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1204363) (lf 1204363)) (node (lf 53330676293649) (lf 7895990173451506008088) (lf 53330676293649) (lf 53330676293649)) (node (lf 17114325151) (lf 1107970729612066824) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 15973842976) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 819747502097350696) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160329) (lf 7084369466302363254814) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 891820486613844036) (lf 1663051) (lf 1663051)) (node (lf 113039213249465437307715638) (lf 15973810384) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1140957193) (lf 1144019869408149568) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 9371765739143089799212) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 7231790286609372577804) (lf 134704470204565) (lf 134704470204565)) (lf 3244303)) (node (node (lf 13745439023113) (lf 7895990169053459496976) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974313) (lf 8265060178308352278580) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810637) (lf 130855843561492) (lf 1810637) (lf 1810637)) (lf 3391821))) (node (node (node (lf 9463472261) (lf 756694357796782104) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 7822284261949826400280) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 130852286742542) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1107999868549251108) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 1008913530458210348) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 7896125284738862252062) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 134156257550452) (lf 130305886871693) (lf 130305886871693)) (lf 2023669)) (node (node (lf 14161191059) (lf 963886879429279828) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 8265105209906579554348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430036119) (lf 1062958373240619022) (lf 14430036119) (lf 14430036119)) (lf 3473695)) (node (node (lf 10268893321) (lf 8265006115321614434320) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 9371846809433940754486) (lf 12953526441) (lf 12953526441)) (node (lf 14967038111) (lf 7305793441184017317910) (lf 14967038111) (lf 14967038111)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 1008889885857701912) (lf 2617368583) (lf 2617368583)) (node (lf 100617059377319) (lf 9371954879332323426328) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 91269867290656) (lf 1630279) (lf 1630279)) (node (lf 1144045712696983726) (lf 936856486981173304) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891648401546) (lf 954870335466537012) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 131404458746023) (lf 7379517376979811090472) (lf 131404458746023) (lf 131404458746023)) (node (lf 183624750678030) (lf 6789077433839769534472) (lf 183624750678030) (lf 183624750678030)) (lf 134156258083004)) (node (node (lf 954862087250813060) (lf 6420151563962208682000) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101141145) (lf 882786895388737556) (lf 15101141145) (lf 15101141145)) (lf 3211569)) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 8265060184905422045248) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 114360215437344) (lf 1925349) (lf 1925349)) (lf 3285391))) (node (node (node (lf 1122313) (lf 900809546275553310) (lf 1122313) (lf 1122313)) (node (lf 3825541159) (lf 9371720695450234617886) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035271) (lf 129753379201060) (lf 128107132035271) (lf 128107132035271)) (node (lf 13724904574675183108148) (lf 1071965576119238724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911371) (lf 1008913531129298998) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 7084333445201925619756) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 1044926382142177288) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 118208171548823) (lf 8264852992934283558928) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1071947980711706644) (lf 1826971) (lf 1826971)) (lf 3522875)) (node (node (lf 4362346527) (lf 6420241640352802766872) (lf 4362346527) (lf 4362346527)) (node (lf 4362592311) (lf 9371909871923351961676) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1107986671322202144) (lf 7852564517) (lf 7852564517)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 734170311808974864) (lf 155659) (lf 155659)) (node (lf 53328528793617) (lf 7527046284777389129752) (lf 53328528793617) (lf 53328528793617)) (node (lf 8523341871) (lf 698136016694919176) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 114362497417248) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 963877533244899358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 7822203200455068467230) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 114360350629926) (lf 14027399365) (lf 14027399365)) (node (lf 2007253) (lf 130857723002948) (lf 2007253) (lf 2007253))) (node (node (lf 783713206245908618) (lf 900827140743299136) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 368681) (lf 7084360466799689891884) (lf 368681) (lf 368681)) (node (lf 12544308438262509879316) (lf 936856483759947784) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3482023)) (node (node (lf 100615985488007) (lf 7084306408210998558736) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 7379562419573154644020) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1071957876316504084) (lf 1810525) (lf 1810525)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 954852740864573456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7527082313574408159256) (lf 1368227) (lf 1368227)) (node (lf 4362543137) (lf 114358605537292) (lf 4362543137) (lf 4362543137)) (node (lf 16040911047) (lf 1044926384021225508) (lf 16040911047) (lf 16040911047))) (node (node (lf 6198790635083801870468) (lf 1008898686447255592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 7527136360068471586846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053954476615417994) (lf 129755660902470) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114783959) (lf 135255903830134) (lf 17114783959) (lf 17114783959))) (node (node (lf 114908697059465) (lf 954873085252239432) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308920467) (lf 8265006130714777223212) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 936838891842076684) (lf 65426780905495) (lf 65426780905495)) (lf 3408153)) (node (node (lf 18143619751945) (lf 7896017190651223769104) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 9371909858729212428340) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 9076897043945958047764) (lf 6510338079) (lf 6510338079)) (lf 3440975))) (node (node (node (lf 11074117765) (lf 819738699561877528) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 7822320290746845429784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 891797948303196180) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 7231952430489609371686) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167521805) (lf 1008901980485607470) (lf 5167521805) (lf 5167521805)) (node (lf 846771849111306380) (lf 9371909846634584522782) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 936825697433911304) (lf 130306155323533) (lf 130306155323533)) (lf 2007273)) (node (node (lf 5704458261) (lf 1008922877850550356) (lf 5704458261) (lf 5704458261)) (node (lf 103915996881045) (lf 7527082325669036064814) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 1108015260235644942) (lf 15101255893) (lf 15101255893)) (lf 3195173)) (node (node (lf 12416393353) (lf 8265060158517142978576) (lf 12416393353) (lf 12416393353)) (node (lf 1007677) (lf 9371900852629469298742) (lf 1007677) (lf 1007677)) (node (lf 15101321425) (lf 129756331950102) (lf 15101321425) (lf 15101321425)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 878294296917508126) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 7822176178857304195102) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 13959913504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986913395) (lf 1044943977549709368) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080514063) (lf 1008905279020490804) (lf 2080514063) (lf 2080514063)) (node (lf 1071952929991475342) (lf 7822284270745919422504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085524113) (lf 828737101985218568) (lf 123709085524113) (lf 123709085524113)) (lf 140204243271902)) (node (node (lf 47832447000599) (lf 7822104113566684741648) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 7527172397661583638574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 130851816079380) (lf 778323) (lf 778323)) (lf 3359031)) (node (node (lf 10551960982613844549646) (lf 7822131139562495524888) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 532541) (lf 8265105220901695832128) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 828753594659684384) (lf 1990887) (lf 1990887)) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 9371720692151699734552) (lf 6509830169) (lf 6509830169)) (node (lf 12953575583) (lf 738675560167014408) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 1107994367903711264) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 1144003926154002462) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 7084360459103108497438) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 1107976778201088038) (lf 13490495625) (lf 13490495625)) (node (lf 16443416757) (lf 130855843971142) (lf 16443416757) (lf 16443416757))) (node (node (lf 9346855575561) (lf 963875884313002048) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362412049) (lf 8264952087519248678956) (lf 4362412049) (lf 4362412049)) (node (lf 14295916693) (lf 129757942448136) (lf 14295916693) (lf 14295916693)) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 7379472327789397770256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638497305) (lf 8265006135112823734324) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820749) (lf 936856484565254164) (lf 6241820749) (lf 6241820749)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 1008913528579162128) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 7084369463003828371480) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 85221680873486) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 936857585150640164) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 864785697394393132) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234443) (lf 9371810767442782191646) (lf 11611234443) (lf 11611234443)) (node (lf 1495237412451287052) (lf 15973613723) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577650871) (lf 135255904026742) (lf 16577650871) (lf 16577650871))) (node (node (lf 114358941237388) (lf 1008916280780783688) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 8265042159511796252716) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248573974) (lf 130857454108684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3440925)) (node (node (lf 84626873552489231146975240) (lf 7527091316375616405520) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288703145) (lf 7822284278442500816950) (lf 106115288703145) (lf 106115288703145)) (node (lf 1040479) (lf 127553415413782) (lf 1040479) (lf 1040479)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8265060162915189489688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 85222217744406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 1044943976341749798) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743115) (lf 878301994975412276) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 6124985639985762959368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135256306679992)) (node (node (lf 99516071190675) (lf 1008923977362178134) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 9371756733043346669614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 7305586274501646270484) (lf 15101255833) (lf 15101255833)) (lf 3326245)) (node (node (lf 1269899) (lf 9371900831738748370960) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7527172407557188288576) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 129757942562838) (lf 942181) (lf 942181)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 6641602572536254922782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 15973179424) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 130855843856440) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154370575) (lf 864791188510081078) (lf 3154370575) (lf 3154370575)) (node (lf 3154485289) (lf 8265060171711282511912) (lf 3154485289) (lf 3154485289)) (node (lf 123159329702032) (lf 129751499145224) (lf 123159329702032) (lf 123159329702032)) (lf 1148553160883421374)) (node (node (lf 84022336846697872777953286) (lf 6198817656675055681552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 8265060175009817395246) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765696389844770111562) (lf 6789140490831622602772) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3211577)) (node (node (lf 855771350710796430) (lf 6346436649659320827928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 9371900862525073948744) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 882806686598234144) (lf 1925315) (lf 1925315)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 878297594512916496) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 7379481339386699038744) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325175) (lf 127553751810056) (lf 17114325175) (lf 17114325175)) (node (lf 7986798663) (lf 15839592480) (lf 7986798663) (lf 7986798663))) (node (node (lf 92919001325703) (lf 878296496611885096) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 7896017198347805163550) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 127555698122808) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826975031351) (lf 130857723019334) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140973577) (lf 1008911880586788928) (lf 1140973577) (lf 1140973577)) (node (lf 11215908652483279650832) (lf 7527091331768779194412) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14295802005) (lf 639588115048153100) (lf 14295802005) (lf 14295802005)) (lf 3457291)) (node (node (lf 7896026205551422750854) (lf 7084333429808762830864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511056563710617518104) (lf 7896107282434980642868) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101305037) (lf 1044943975133790228) (lf 15101305037) (lf 15101305037)) (lf 3375433))) (node (node (node (lf 2483200005) (lf 734173610880778264) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 9371765728147973521432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 114358739755022) (lf 565315) (lf 565315)) (node (lf 1049465172316979368) (lf 129756332064804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 963864889196724268) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 8265042151815214858270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 134155989114996) (lf 130306155323595) (lf 130306155323595)) (lf 135805189939383)) (node (node (lf 1543675923) (lf 1008918479804039244) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134423) (lf 1107963581577822222) (lf 14430134423) (lf 14430134423)) (lf 3359007)) (node (node (lf 101715094462613) (lf 7527136352371890192400) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622761) (lf 7527172402059630149686) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 936838892513165334) (lf 17114603743) (lf 17114603743)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 963859940656201752) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 9371900836136794882072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 127553751924758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773485231) (lf 130857722757158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552868493) (lf 900818892459933748) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154436111) (lf 7822230227550390878248) (lf 3154436111) (lf 3154436111)) (node (lf 183624750678086) (lf 1062930885046861832) (lf 183624750678086) (lf 183624750678086)) (lf 16376496316)) (node (node (lf 954862087250813074) (lf 1144037463741677664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 738671705165398036) (lf 1745097) (lf 1745097)) (lf 3260711)) (node (node (lf 1279072875734892564) (lf 6198817661073102192664) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 1564843) (lf 9371846814931498893376) (lf 1564843) (lf 1564843)) (node (lf 942115) (lf 747687700647411744) (lf 942115) (lf 942115)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 864780749256523806) (lf 13355901063) (lf 13355901063)) (node (lf 2751782949) (lf 7822194193255813709854) (lf 2751782949) (lf 2751782949)) (node (lf 128106595147973) (lf 891802896575283236) (lf 128106595147973) (lf 128106595147973)) (node (lf 1675403390463279188) (lf 130857722904632) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 87420906365063) (lf 963877534855512118) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362461225) (lf 9371900844932887904296) (lf 4362461225) (lf 4362461225)) (node (lf 16309215443) (lf 936838891573641224) (lf 16309215443) (lf 16309215443)) (lf 794689)) (node (node (lf 100615582834835) (lf 7084261372214724771856) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 9371900848231422787630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 9076536755975767752724) (lf 1810587) (lf 1810587)) (lf 3391803)) (node (node (lf 8191210140077751713934) (lf 7895963151853741735960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548469) (lf 8265096220299510841420) (lf 1548469) (lf 1548469)) (node (lf 8929278100447367282850) (lf 129754720567328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 864770297789153296) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 8264925054926368129048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 698136016963354636) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 135255768875040) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 864783498371137576) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 7379517371482252951582) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 630859) (lf 127556503429188) (lf 630859) (lf 630859)) (node (lf 17114783987) (lf 134155989549172) (lf 17114783987) (lf 17114783987))) (node (node (lf 2214731789) (lf 1144019866924638272) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 7379562415175108132908) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 7305577262904345001996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157)) (node (node (lf 31337759301653) (lf 8264925050528321617936) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 9371864822732938641460) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1107999867475509268) (lf 1826911) (lf 1826911)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 878294296514854936) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 7896071238244798824472) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 698140415546802196) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 129757942677540) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 1144008874291871788) (lf 13624500363) (lf 13624500363)) (node (lf 4094009381) (lf 8265060166213724373022) (lf 4094009381) (lf 4094009381)) (node (lf 121510062301381) (lf 135255769178230) (lf 121510062301381) (lf 121510062301381)) (lf 16577896633)) (node (node (lf 12013723795) (lf 963886874261880899) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 9371909854331165917228) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 130855843512334) (lf 16577650839) (lf 16577650839)) (lf 3490079)) (node (node (lf 12416393367) (lf 9371810759746200797200) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 7896125297933001785398) (lf 12953526425) (lf 12953526425)) (node (lf 17114587295) (lf 936856484699471894) (lf 17114587295) (lf 17114587295)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 96218610196615) (lf 6420223629252828135454) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839069255) (lf 101165472088096) (lf 5839069255) (lf 5839069255)) (node (lf 131407344877742) (lf 1044942878038065208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 963869287243235380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 7527091329569755938856) (lf 131403384938639) (lf 131403384938639)) (node (lf 183624750645262) (lf 936831194992132104) (lf 183624750645262) (lf 183624750645262)) (lf 2089087)) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 7822284274044454305838) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843353) (lf 891794094777696276) (lf 1843353) (lf 1843353)) (lf 3244337)) (node (node (lf 18144022421519) (lf 6715326495137909162008) (lf 18144022421519) (lf 18144022421519)) (node (lf 1400987) (lf 9371864829330008408128) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 127554354970656) (lf 1990885) (lf 1990885)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 900827138461597726) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782921) (lf 6641611579735509680158) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 130852890828836) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007283) (lf 127557309071428) (lf 2007283) (lf 2007283))) (node (node (lf 96217938911367) (lf 1144014369366499382) (lf 96217938911367) (lf 96217938911367)) (node (lf 532527) (lf 7379481350381815316524) (lf 532527) (lf 532527)) (node (lf 64327135158341) (lf 936849886690082824) (lf 64327135158341) (lf 64327135158341)) (lf 3227907)) (node (node (lf 100615582834823) (lf 9371657637358869921808) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558581) (lf 7084369478396991160372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 7231952420594004721684) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 6509830175) (lf 6641602569237720039448) (lf 6509830175) (lf 6509830175)) (node (lf 4362592287) (lf 9371954907919625748556) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 114362363183136) (lf 6778560549) (lf 6778560549)) (lf 3408255))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 684626312694005776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 7822194189957278826520) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 698139315229851656) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 127556636950560) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760533807327459983364) (lf 1008895937332641822) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825541129) (lf 7895990176750040891422) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035269) (lf 127554490163238) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007221) (lf 1108015263859523652) (lf 2007221) (lf 2007221))) (node (node (lf 783713206245908614) (lf 954868685058244672) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362444817) (lf 7379508371979579588652) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726246480931749908) (lf 9002902895471056437256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795)) (node (node (lf 118208171532423) (lf 7379454313390888255504) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772715033) (lf 7527136372163099492404) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 9002839851673342902292) (lf 6510321749) (lf 6510321749)) (lf 3293509))) (node (node (node (lf 1089541) (lf 963849490866397200) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 532513) (lf 127553751842828) (lf 532513) (lf 532513)) (node (lf 16040911015) (lf 936849888569131044) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 1008898681950724136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962452104) (lf 7822284265248361283614) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 1107994370387132486) (lf 1679437) (lf 1679437)) (node (lf 17114783927) (lf 15973843176) (lf 17114783927) (lf 17114783927))) (node (node (lf 114908697043081) (lf 963880282359513160) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929043885775664726162) (lf 9371810775139363586092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 936857583540027404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424537)) (node (node (lf 31338296188949) (lf 8264952072126085890064) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107875993) (lf 9371954894725486215220) (lf 101717107875993) (lf 101717107875993)) (node (lf 778327) (lf 738672804677025814) (lf 778327) (lf 778327)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 9371846792941266337816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 114359612375060) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726093) (lf 7305739406784581795878) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217707533) (lf 1008913530592428078) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674276) (lf 9371954882630858309662) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 5534689829625983565832) (lf 130306960629957) (lf 130306960629957)) (lf 16443580601)) (node (node (lf 46732801155093) (lf 1144030862041055299) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761493) (lf 675621310113693716) (lf 1761493) (lf 1761493)) (lf 3227941)) (node (node (lf 828746454143238280) (lf 9371864802941729341456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007679) (lf 8265105215404137693238) (lf 1007679) (lf 1007679)) (node (lf 15101305041) (lf 130855843577878) (lf 15101305041) (lf 15101305041)) (lf 3473755))) (node (node (node (lf 10134560903) (lf 774708756708950046) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 7895963155152276619294) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 13959651360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 9002902921859335503928) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 1008913530995081268) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 8265006128515753967656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734856) (lf 882780298318970888) (lf 123159329734856) (lf 123159329734856)) (lf 140204243271870)) (node (node (lf 30238650327059) (lf 7895891089861657165840) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957911) (lf 7822320302841473335342) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 1098959680723746836) (lf 778315) (lf 778315)) (lf 3424567)) (node (node (lf 10551960982613777367054) (lf 7895918115857467949080) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 9371909865326282195008) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 882796790993436704) (lf 1892547) (lf 1892547)) (lf 3162487)))) (node (node (node (node (lf 1335429) (lf 774708755769425936) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 6641611576436974796824) (lf 4362346513) (lf 4362346513)) (node (lf 17114341567) (lf 747682759421771784) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 15570960416) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 1144001175226966046) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 7379508364282998194206) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 882806692436803640) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 1098992671576195142) (lf 2023543) (lf 2023543))) (node (node (lf 18143082831885) (lf 963875879145463872) (lf 18143082831885) (lf 18143082831885)) (node (lf 532521) (lf 9371756731943835041836) (lf 532521) (lf 532521)) (node (lf 117112149942421) (lf 130857454075912) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 7896026205551489900690) (lf 7895981161854204739600) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953443865) (lf 9371810779537410097204) (lf 35737953443865) (lf 35737953443865)) (node (lf 761941) (lf 1044942875622146068) (lf 761941) (lf 761941)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 1144003925214478352) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 7379517368183718068248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953567420) (lf 747682759824424974) (lf 12953567420) (lf 12953567420)) (node (lf 15638257833) (lf 1044943976207532068) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793767399556) (lf 900814494413422636) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772000427) (lf 7527172388865490616350) (lf 15772000427) (lf 15772000427)) (node (lf 1495245658989871116) (lf 15973613691) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 140204310421719) (lf 135255904059510) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114358941237384) (lf 954875276826345539) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864341) (lf 9371846803936382615596) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 130857722544140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3473693)) (node (node (lf 10330428900450345598996) (lf 7896026197850478526480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288703129) (lf 7896071254737473241142) (lf 106115288703129) (lf 106115288703129)) (node (lf 778271) (lf 129752438669334) (lf 778271) (lf 778271)) (lf 3424597))) (node (node (node (lf 1105927) (lf 918817891968114712) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 82471626735638) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676909) (lf 1062958374851231782) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787531) (lf 864790095440904244) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 9371720700947792756776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 6789068426640514777096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040507)) (node (node (lf 99516071190661) (lf 1144031961552699459) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7084369475098456277038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761481) (lf 936831195797438484) (lf 1761481) (lf 1761481)) (lf 3162407)) (node (node (lf 2214764557) (lf 8265105194513416765456) (lf 2214764557) (lf 2214764557)) (node (lf 1548459) (lf 7822320312737077985344) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 130857454190614) (lf 827459) (lf 827459)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 810734798842003486) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7084324430306089467934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477220814650114056) (lf 135250333057056) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577880243) (lf 1107999869891428408) (lf 16577880243) (lf 16577880243))) (node (node (lf 81604190059559036492267526) (lf 878307492667850806) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362461229) (lf 9371864816135868874792) (lf 4362461229) (lf 4362461229)) (node (lf 1008921229187940496) (lf 1098953083653980168) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040481)) (node (node (lf 84023517546404981246148614) (lf 6346391609265000529936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 9371864819434403758126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 7305649324896429572116) (lf 1827037) (lf 1827037)) (lf 3277113)) (node (node (lf 999886538786652302) (lf 6641584554839210524696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 9371909869724328706120) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 891813885987192864) (lf 1925283) (lf 1925283)) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 810737552788455440) (lf 1335431) (lf 1335431)) (node (lf 53328528744465) (lf 7527055291976643887128) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226783) (lf 129752775065608) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 15973810208) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 810740302842593320) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 8264952079822667284510) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012041) (lf 129754721378360) (lf 15638012041) (lf 15638012041)) (node (lf 13798732086116386390070) (lf 1108015263993741382) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 2214731791) (lf 1008911876090257472) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 666609712812425228) (lf 16443416725) (lf 16443416725)) (lf 3244301)) (node (node (lf 1253401) (lf 7379481334988652527632) (lf 1253401) (lf 1253401)) (node (lf 11511056563710483300376) (lf 9371846808334429126708) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843421) (lf 1071965572898013204) (lf 1843421) (lf 1843421)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 711652308504789016) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 7379562404179991855128) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 127553751859214) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 130855843692580) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 9371846796239801221150) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 135255500742774) (lf 114912724082829) (lf 114912724082829)) (lf 9372058511608756486326)) (node (node (lf 10134659219) (lf 1144026466477916236) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 8265096202707324796972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 936838891976294414) (lf 14967038151) (lf 14967038151)) (lf 3408159)) (node (node (lf 10268893333) (lf 7822284257551779889168) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 7896107283534492270646) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 936849887629606934) (lf 15101321375) (lf 15101321375)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 963853888912908312) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 8265105198911463276568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 129752775180310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452463) (lf 1108015261846257702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774698310208405636) (lf 900827139937992756) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 7896017203845363302440) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504253957554880526) (lf 9002677715489687502856) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16376365244)) (node (node (lf 7822230218758660702340) (lf 5829855753602429288464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 9371765740242601426990) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745049) (lf 747678904554356756) (lf 1745049) (lf 1745049)) (lf 3309863)) (node (node (lf 1279072875734892556) (lf 6346391613663047041048) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1564827) (lf 7822338327135587500096) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 828752495148040224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 864777994370547742) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 7895981169550786134046) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 114360216412196) (lf 110514274869385) (lf 110514274869385)) (node (lf 1675403390463279156) (lf 1108015263054217272) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 96216999387271) (lf 1008906383028650038) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154452497) (lf 9371909852132142661672) (lf 3154452497) (lf 3154452497)) (node (lf 16309182611) (lf 1044925282630533128) (lf 16309182611) (lf 16309182611)) (lf 3162371)) (node (node (lf 87421443301511) (lf 7822131135164449013776) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 8265105211006091182126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 6789149498030877360148) (lf 1827027) (lf 1827027)) (lf 3473723)) (node (node (lf 2214846489) (lf 8264898033328603856920) (lf 2214846489) (lf 2214846489)) (node (lf 1548461) (lf 9371900864724097204300) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 130854232195104) (lf 1876069) (lf 1876069)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 9371729699350954491928) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 85221546655756) (lf 4362592313) (lf 4362592313)) (node (lf 15638257863) (lf 135255903092768) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 878307491728326696) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468516) (lf 7527091324072197799966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 614411) (lf 129755526684740) (lf 614411) (lf 614411)) (node (lf 16577880279) (lf 135255501176950) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731785) (lf 1144021520621748288) (lf 2214731785) (lf 2214731785)) (node (lf 16308936883) (lf 7527136367765052981292) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 936830095748923404) (lf 1761367) (lf 1761367)) (lf 3277077)) (node (node (lf 18143619768329) (lf 9371729694952907980816) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 7896161325630509187124) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 129757942546452) (lf 6510338135) (lf 6510338135)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 774708756306296856) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8265006119719660945432) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 85222083526676) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 130857454305316) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 9371864810638310735902) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323589) (lf 135255768916086) (lf 130306155323589) (lf 130306155323589)) (lf 2023657)) (node (node (lf 14161207443) (lf 963886881576763476) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 9371954890327439704108) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 129757942497294) (lf 135804116164759) (lf 135804116164759)) (lf 3522847)) (node (node (lf 101715094446217) (lf 7527172381168909221904) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 8265060179407863906358) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 1071964473520586774) (lf 1843297) (lf 1843297)) (lf 3539287))) (node (node (node (lf 2617434119) (lf 1143997876692082712) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 6715371534432717832222) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 107762541953056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017663150) (lf 9002893914660080746552) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828891648401540) (lf 963869282075697204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458745999) (lf 7896026211044618059816) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504253957554880526) (lf 1062931984558505992) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 14093884496544902398014)) (node (node (lf 17044108140563) (lf 6715299469142098378768) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638307581975) (lf 7896071250339426730030) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 114359141662740) (lf 1646745) (lf 1646745)) (lf 3375413)) (node (node (lf 10551816850933027094542) (lf 7084261376612771282968) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 855787295240175770) (lf 7896161332227578953792) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876163) (lf 130852889853984) (lf 1876163) (lf 1876163)) (lf 3178869))) (node (node (node (lf 40133852274697) (lf 954852741804097566) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 7084333437505344225310) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 828753601303609382) (lf 15638012103) (lf 15638012103)) (node (lf 16443662517) (lf 130855843954756) (lf 16443662517) (lf 16443662517))) (node (node (lf 6420178585566483398790) (lf 1144021519950659638) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 385041) (lf 8264925065921484406828) (lf 385041) (lf 385041)) (node (lf 64327135043605) (lf 1044936277746974728) (lf 64327135043605) (lf 64327135043605)) (lf 3318163)) (node (node (lf 118209782161559) (lf 6346436645261274316816) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 7527091336166825705524) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 7305739396888977145876) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 35736342749209) (lf 6715389545532692463640) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309023) (lf 9371954912317672259668) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 127556502716448) (lf 15906709733) (lf 15906709733)) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 711647910458277904) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 7895981166252251250712) (lf 2214797329) (lf 2214797329)) (node (lf 12953575607) (lf 698140414741495816) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 129755660206112) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 1008893184392585246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 8264925058224903012382) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 129753513418790) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547829) (lf 127557309087814) (lf 16443547829) (lf 16443547829))) (node (node (lf 783713206178758790) (lf 954868679756505152) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532525) (lf 7822230229749414133804) (lf 532525) (lf 532525)) (node (lf 14295916741) (lf 127557308579848) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 118209782210711) (lf 6420241635954756255760) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 7822284277342989189172) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 9076626827968315326484) (lf 6510321741) (lf 6510321741)) (lf 3342661))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 129752775098380) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 1044936279626022948) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379454313395251101828) (lf 1008913530189774888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154485291) (lf 7896071241543333707806) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 15570960539) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 135255769809014) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724123619464) (lf 963880284506996808) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 12617996332616565440534) (lf 127557308612620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3375389)) (node (node (lf 31337759285257) (lf 9371756716550672252944) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 7379562420672666271798) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 828744798566613014) (lf 8523604055) (lf 8523604055)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 864774695835664408) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 7822338305145354944536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 127553751908372) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 1044936279760240678) (lf 15906726061) (lf 15906726061))) (node (node (lf 5167751181) (lf 1144009973803499566) (lf 5167751181) (lf 5167751181)) (node (lf 1062944631225090188) (lf 6420241649148895789096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 666607513789169672) (lf 130305886822541) (lf 130305886822541)) (lf 2007225)) (node (node (lf 5704687637) (lf 1008923975214694486) (lf 5704687637) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255881) (lf 6789077440436839301140) (lf 15101255881) (lf 15101255881)) (lf 3260709)) (node (node (lf 1302683) (lf 7896161305839299887120) (lf 1302683) (lf 1302683)) (node (lf 11585104751533025017898) (lf 9371909859828724056118) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709958095056) (lf 1098992668354969622) (lf 123709958095056) (lf 123709958095056)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 878296495940796446) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 8264898036627138740254) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 15570526240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 127557308973112) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080497675) (lf 1144021519816441908) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664227982) (lf 9371810772940340330536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912656949392) (lf 114358336356360) (lf 114912656949392) (lf 114912656949392)) (lf 140204243140798)) (node (node (lf 47832446984211) (lf 8264825971336519286800) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 9371846805035894243374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 1107966880112705556) (lf 1007711) (lf 1007711)) (lf 3506487)) (node (node (lf 105014031999119) (lf 8264852997332330070040) (lf 105014031999119) (lf 105014031999119)) (node (lf 499765) (lf 9371954901322555981888) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 127554489204768) (lf 1892515) (lf 1892515)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 878296495001272336) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 6715398552731947221016) (lf 6509830161) (lf 6509830161)) (node (lf 12819292335) (lf 828747552714588168) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 15973613600) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 1144021518340046878) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 7527082316872943042590) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638077641) (lf 891813891691561016) (lf 15638077641) (lf 15638077641)) (node (lf 69826975260759) (lf 129757942956102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1140973581) (lf 963877535526600768) (lf 1140973581) (lf 1140973581)) (node (lf 335889) (lf 7084369473998944649260) (lf 335889) (lf 335889)) (node (lf 16443482325) (lf 130857722511368) (lf 16443482325) (lf 16443482325)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 8264916043329066860560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616424) (lf 7527172400960118521908) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761933) (lf 9076680871163843870740) (lf 761933) (lf 761933)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 1143993478645571600) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 7527091320773662916632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567416) (lf 828747553117241358) (lf 12953567416) (lf 12953567416)) (node (lf 15638241449) (lf 1071965573971755044) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 900827139401121836) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 7822320294045380313118) (lf 11745452171) (lf 11745452171)) (node (lf 1495245658989821964) (lf 15839592603) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 140204310323415) (lf 1108019664590389364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114358941221000) (lf 963882481382768716) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325524299813) (lf 8265060173910305767468) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134471) (lf 1108015260101427212) (lf 14430134471) (lf 14430134471)) (lf 3490077)) (node (node (lf 10330428900450345582600) (lf 8264961079325340647440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526453) (lf 8265006136212335362102) (lf 12953526453) (lf 12953526453)) (node (lf 8523603999) (lf 130851950297110) (lf 8523603999) (lf 8523603999)) (lf 3473749))) (node (node (node (lf 1006706695) (lf 954852741401444376) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 7896161310237346398232) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 747682760361295894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 127557308825638) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743109) (lf 864790088998453300) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 936830095480487944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443613405)) (node (node (lf 810731505810817156) (lf 1144037461594194016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 7379517380278345973806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761433) (lf 1044917586854330388) (lf 1761433) (lf 1761433)) (lf 3211559)) (node (node (lf 1279055281669701644) (lf 9371909838938003128336) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1548443) (lf 7896107289032050409536) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 1108015260772515862) (lf 827427) (lf 827427)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 7379472335485979164702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477220814650114056) (lf 135248185573408) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1108019665060905138) (lf 129757942841400) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87420906365067) (lf 900827140072210486) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485265) (lf 7896161319033439420456) (lf 3154485265) (lf 3154485265)) (node (lf 5839167571) (lf 1107960283042938888) (lf 5839167571) (lf 5839167571)) (lf 1040449)) (node (node (lf 84023517546408279848181766) (lf 6420178585559972954128) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 7896161322331974303790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 936838892378947604) (lf 1810643) (lf 1810643)) (lf 3326265)) (node (node (lf 999903581552459926) (lf 7084306412609045069848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 9371954905720602493000) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 114361557778464) (lf 1990851) (lf 1990851)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 819734301515366416) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 7822203197156533583896) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 130852286693384) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 135255500439584) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 878300894658461736) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 9371756724247253647390) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 130854233006136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13798700558169410289718) (lf 15839592656) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143082815497) (lf 1008913531800387648) (lf 18143082815497) (lf 18143082815497)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 6789068428839538032652) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 18143619768341) (lf 7822203192758487072784) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 7822338320538517733428) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810645) (lf 127557308678164) (lf 1810645) (lf 1810645)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 7527136356769936703512) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 129752775114766) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1098992669294493732) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 1008900880973979692) (lf 11476787339) (lf 11476787339)) (node (lf 3020251173) (lf 7822338308443889827870) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 15973843099) (lf 112713566560397) (lf 112713566560397)) (lf 16577896681)) (node (node (lf 12013707411) (lf 1144026468625399884) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 9371900847131911159852) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 936857583674245134) (lf 16577650887) (lf 16577650887)) (lf 3440927)) (node (node (lf 101715094462601) (lf 7896071233846752313360) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 8265042165009354391606) (lf 106115288604825) (lf 106115288604825)) (node (lf 17114587351) (lf 1044936278686498838) (lf 17114587351) (lf 17114587351)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 1008895936929988632) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 9371909843336049639448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 90170355646496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139654017663206) (lf 7305793459875714990136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918813498284261508) (lf 954862087988478004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384971407) (lf 8264952085320225423400) (lf 131403384971407) (lf 131403384971407)) (node (lf 183623408467982) (lf 675614713043927048) (lf 183623408467982) (lf 183623408467982)) (lf 15839494332)) (node (node (lf 954862087049461892) (lf 6346364587667236257808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 7379562416274619760686) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843401) (lf 828743699054985236) (lf 1843401) (lf 1843401)) (lf 3326247)) (node (node (lf 1279072875734794252) (lf 6420178589958019465240) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1466539) (lf 7896125303430559924288) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 882795691481792544) (lf 1892581) (lf 1892581)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 8264916051025648255006) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 127554355945508) (lf 14027399367) (lf 14027399367)) (node (lf 13724904574675183108148) (lf 936857587298123844) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938927759) (lf 1008906378532118582) (lf 96217938927759) (lf 96217938927759)) (node (lf 385065) (lf 9371954888128416448552) (lf 385065) (lf 385065)) (node (lf 8929188018558074372242) (lf 936839991085285384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3195139)) (node (node (lf 100615985504407) (lf 7895918111459421437968) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 9371909855430677545006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1044926382947483668) (lf 1827019) (lf 1827019)) (lf 3506491)) (node (node (lf 2214846481) (lf 9371702677753190219800) (lf 2214846481) (lf 2214846481)) (node (lf 1564735) (lf 8265105227498765598796) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1098979471933243424) (lf 7852564549) (lf 7852564549)) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 900809545336029200) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 747682759690207244) (lf 4362543137) (lf 4362543137)) (node (lf 15638257831) (lf 1108019656671526944) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 900827139132686376) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 8264961087021922041886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 1107993270875504708) (lf 15772262603) (lf 15772262603)) (node (lf 16577880247) (lf 135255769612406) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 918844288233209928) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 114358604791820) (lf 47834326425623) (lf 47834326425623)) (lf 3162391)) (node (node (lf 31338296188951) (lf 7084360451406527102992) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719529) (lf 8265096207105371308084) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 130857454174228) (lf 794719) (lf 794719)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 878296495538143256) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9371810764144247308312) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 81372115107860) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 130857722740772) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 864786796906020910) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9371900839435329765406) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 135255903395958) (lf 114912724033677) (lf 114912724033677)) (lf 16577798329)) (node (node (lf 1220629) (lf 1008922875703066708) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7084360467899201519662) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 130857454125070) (lf 135804116066455) (lf 135804116066455)) (lf 3178785)) (node (node (lf 10268876937) (lf 8265042144118633463824) (lf 10268876937) (lf 10268876937)) (node (lf 7084382990303170461848) (lf 9371864823832450269238) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510321697) (lf 936857584211116054) (lf 6510321697) (lf 6510321697)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 1144021517937393688) (lf 4764917767) (lf 4764917767)) (node (lf 127005875314855) (lf 7084306415907579953182) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789314) (lf 108862053597216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017630382) (lf 9076680890955053170744) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 963877534721294388) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 8264961092519480180776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724066449) (lf 738665108095631368) (lf 114912724066449) (lf 114912724066449)) (lf 140204310388959)) (node (node (lf 30238650343447) (lf 7084234350616960499728) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 8265006131814288850990) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008923978503880856) (lf 127553281196052) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3391797)) (node (node (lf 10551960966121102950414) (lf 7379409281792660979736) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1098968476816801824) (lf 1876131) (lf 1876131)) (lf 3195253))) (node (node (node (lf 40134926016521) (lf 954849988058832926) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541157) (lf 7379481342685233922078) (lf 3825541157) (lf 3825541157)) (node (lf 13490512009) (lf 882796796832153638) (lf 13490512009) (lf 13490512009)) (node (lf 16443662517) (lf 129757942939716) (lf 16443662517) (lf 16443662517))) (node (node (lf 711647915559436422) (lf 900825489529700416) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362444841) (lf 9371729710346070769708) (lf 4362444841) (lf 4362444841)) (node (lf 12544308438262509879364) (lf 9002839845076273135624) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3350935)) (node (node (lf 100615985488019) (lf 6420223621556246741008) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 8264961099116549947444) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 936849887495389204) (lf 1663131) (lf 1663131)) (lf 3178821)) (node (node (lf 53328528793625) (lf 7084324427007554584600) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341879) (lf 9371954913417183887446) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 1098986069003108384) (lf 16443580645) (lf 16443580645)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38e41378e211f6e014c1ab82550e9a1fc43838fbb010d09be30f826f1f8238aa2e6c4210725172e2fb8e3684df015430f82230d7a38e471985f50b9a172c2e48fbb0d86021c71b87110bee3f1c3bd8e290f221fb421d845d1f461a5428e8db306a609bc71a863705b2195c2f986e70e4a0c8c7e74fd18d3617ca7e7c5bb032519d67188fc30ce91a6630984351f46148c3c786990fd71f2c3f54785844609b237ec6fd0f093f0e36482851c4919d67188fc30ce93d8e1c984231bb1023630a8f62811718dc328400181160004046436986d209b27e6c433005a112a33ace311c5619d47e48e209f9718dc32d4fc980aa3eec35e86c9010e38e4712870f06ae1f2c3aa8fbe8ceb38cc71886751f6f1b2471246758c3e088c7158055086a3eec35e86c3010e38e471b87090e22184c33187f30ef61f7c3c887ed1f4611746d9851d1f8e1a541a9826f1c6a18dc16c86570dce16ec33a8193065a3eda7e3c6db1e0a38d27dcc43b1f713f1639487349f8718747e0c43d08fa118a7dcc0491f713efe10f861704a93eee012802d00523eea7dec5bb0dcd3eee6b78e290a2610ec3008fb9891211527abc21f03420d547ab808a9f6f04d46b74fb585a6094a7d9c2cf020d3ec620c8faf8b7607ba7d6c007002e182c28884549f57144c0a84fa98f961d5277ec0751df91996332860b0be53e9e0cf8dd89f4b182c2888f4e9d7b10ec75e4fa38c26148c22e4fa18f961c3a7cfc1b906eb0194054437386e60f441ba4f9d859e04123f3c21f05a6094c07687510e331f9c38c4f9b8a7211927ccc00b000e06227cbc00703153e5610f827d04a63d540444721887a117a0b6c16d0ea61f643904f93853212540554f9180de118a1a8c6a30d4a06321a6c35107960d3229bc53708bd3e3e2b6819188261b9a0c6c191002606327c6c6a51e4d3e2e6638ced0662337a7c4c135029d3e1e1e486e89f0b183c125450d8a1a160232cc6370cb107c61e783c90b6a07c27c1c411082a09ba7c0c40f06d93dfe2f880229efb04d40c54f7b8f321fd43d04f798dda27a27bbc6ed147d3b2e0e38ecb0b013dd62048efa9ee30ee40564801841e3dc23bcc801078e1df43bc4f7386c61ff43b2c7ef0ec93dc610381f713cd3dbe1dc84268863083c2184f6d841a081c0fb89dc9ed702cc06b4f698396035a278c4f10cdd3d9e05980fe9ecb089415580229ec70d5c12a4f618812109a7afc43500c21172119c5f9046619e633c87470fc31f643f04f5d86320f72797c1b91e5d3d6e02481509eb3088c31285f29c97014c02a8e4a9eaf09547aac65d0e0d14ce09e853309ed3d4e146862500ce09aa7a8c0870e871d0c3f987088eb71f9c3ad47ad8fde1eb27a7c43b091600fc22a4449886611223c4c7f10f1108be10e822e9e9b068c0ce81a91a8d3d2e4aa81f912bd25ae0ed896a92bb25944ae816912a930ee61d8c07032e301261dc1a3033a30ea7a4c7150e893d1e33385809e8b0e443a687f10ed13d0e34586d49e8304d40a84f3f83de3cf620c8415020903762dd84190dd1036606c800901b93afe2088ebe8d6316dc35886e69e770ff40af81e09e73100407581e29e6f103434d86e683df071c0f74561881a16cc373862107de165436b863702b112be2d98f32895712ac2b084ae9e6b165c34186d89e6710343744f318e021cda218c207041a28f2217c5990dad056636a86d70cca18142f9415382a6002c0ac40ad88620f2421740ab815a001c0554f2f80ca02aa37cc04908a11bde00286f90ded3cb631e84a288cf01cc23347258d361b9c2ba866e8a7f1fbc3924467887a14fc31384668dd7105c3754f2b8c02113a794c603051618ca3a5c43d0e953c9e20986e49e4b0c841ee4f2386320dba790cf130ed53c7e1968e369e3b00640c54f1b8fb21db2230c43d08c13c6621d82210096008a262c607098a113a78bc4731e1d1f8e3f9871a8dfb1bf43f14c399872160278ac60f0096114a789c7f30e85118629c847708c13c4623c8f0f8c3a3c0a3a5c53908ee11921a2c047068a055237fc6ff0e9502f60e580bc9e1b10f42304f03887a118a77ec43d1e051cce77e87329e171354784c7030e713c1e30486509e0b18dc32b4f038c56118a780c22304dd3bfe09a81889dfb1fe43e64efb85520b9277cc43d08cd1c563f387149def0fbc216479f8ff21e7a3c1c1490f061c763ec871c9deb0fcc36b47818fe61e023d9c7f90f653b9e77387b28f4b1ca43e747038e061e923ddc7d50f751c0638087b68ecf1eec3ea87669de71e143e587489de316642674eef8ec21fbc3954eed838e072c07f499586220bec4ca4eeb8e021d941b14ee98c42195a773c7f90eb93b9615482e09dc708ac6ea4ee18bc617a432b4edf8bae176432b4edd87da109a76dc3ad1d653b66112822707b93b5e15482c89dab12842c04ed387ea193c36c4ed180d603fa394c7f50e513b3e11a83f105853b3607d81f09d9704f40f7475f8fea1d7a764c43f08821602763c4ef0a053b1627785289d870c64760c2a907e20f724b0c209041a258275fc1c702ee07ba75ec60b08a9197e3a0865d8fe21d32082c65d0bc2197a081c1030022041275dc13500453ae60e381f09d6f1fe43994eb58ffe1cee3ea873a8fef1fe43fb43ab87563ace1f584268e5f0fc416247058e0a1cba758c5a307f60782264c49f0991) (q (ReplayFast.packedGroup 6 0x1f2e02c87e68f93014c7ca476d84fa3d5a119c21d04651d5e0e387568e3712243b6469980a61c6a02fc05f0d311f1e21d87e48e1f014c3874665887619923e2c0611f851f0e21a8fa28efb01847e345618ac212ba116c21d045908c610e823084a3087c128445d886a1172129c21f04a51dee20a8ecc8dbb1b3436e473d8efa1cf2398c77d0e611dd63ea87748edf1dec3b747118ef61c423c7c7cb0f1d02c63ed80b08f371f6c3cd47958fb61e523b0c7ef0ec11dce3fa87728df71fd437d47998fea1e623bbc7f90eed1d8e3fc87628deb1fc437a45d58fae17522b5c7c90ad51f063e1856a8f7f1f142b547778f7e15aa3bac7c70ad51dce3e0856a878f1ddc1e347138eea0f1a37dc773078d02c638980b0800b1bec00246f58dea0012714c1c31f2538960308fbe9c4310f47c84dd984463e0a6d9c2211f0935be1118f528a6711042994d358b663e1a691c43f1e5933ce2d68f388df310ec37c4c7588123b72230c07308c1131621d84c4972710ec795474b80e61d2a4b5c61f1e510ace11282b284d7088c1354269844609a2251c43f09451fce1028eb084970884125424984420922122c2210489091e110824684cf088c13344518876114222bc43b08ad119621e8464864b089c19244f7888213da121c221048507b60e381ec83e7071c0f941eb838e07aa229c43b08a5113e21d844e8d63104c35847ed88763c523f4c5991da51f9625f8452859b0f5c1e9836e858f0b1c1e682cc8fbf04544b547dd80d21f663118f028ceb181c33a47b7881e3b0a3d5c32702a91dc625084cc891700fc2458f9e8ed702e40804769801204023abc2231f0607aa1b4c22306d114de31385368e9b1fd43d546df864e052228bcf470b0204f427b450d8a2e1432225c4330895095610f82548d2f042c04346778ad61edc3f787c286d318a41b44095812a1b247184615837a1b7a2e6c61d08d23c0a2e5c0731f35118e30e8257887a118a04ac2571c62187404a8469087a172c231c06908c5172e2e58e211c4a095c67985cd00e636cc1aa81a10c2a38e413e8053011a1d343f887691ec5185635e8e308b9b095c04a84691e1e38c22e5ce3104ae187421e809508d201d42314455850a173212bce3104ae3eda136c6190c65095e71885cb04da115467980671c4201946d983551c56185c10f804d012a11a471886bd0d8638e471b85230cc61a5c3f487d90ea63f1c12b8271059e38d438f863288ab09b40268007002e38ac04a84691c6211ac71486c90d7a1b0c300845f08aa389471c8e371ade0d342aa8545034e0cb430a8a251c42148c0388db28c2b069c196871a84db38c4364826c8b97186471a426d9c4a38ac71886bd0d8618546798e310d8638dc35e8e390b96388430f826c8b971084331861300c209e41ab808d0e9e1d5c3a687f30ef61fc43ef87ed0ed21a5c1c783930a460c9c19681951b6635bc09a803b0b96055427c867284db38c435e8e390d8638dc331809508d2088c148826d0dc20d4c6b7832d0ed619dc714876d807e18047a78555015119de2fb84fd0ced1dae71886c31c6e025435e8e390cc6184c3ee87f10fca116c34b46159c6e38e4712809508d238c402a846b1f7638a4300845f1ade0cb430a471b84fa0d5c7a2808c8c2b069c2108285072a1dac3b687f30fb21c6c3a9870d011a020c71081130232088c69a86151a451c5e3f8871682db01540cc813306be148c0b68fbe8dc306fc36fc03b0151117e300845e8c2b10ec02280b308aa008c27c851102623c7c0a4416b8b66171a001c00302d5117e2898fb884df1fe43b883c6812b38c413780950d9201d4710821f00de34d40348cf300e636cc0268e2504fa06841aa845f04a21d343f887071f82000222fc07300d201d47108cf31c4a09f4026806f1a6a36cc00b8b930c2a38e41aa8e3518ea0b3c08286a30d4a1b7c37081f308be18c40758a5c88bf187422f4b9384fa3f047ab45cb8bea17dc2e58f4f1c510256718826f0d9202523f5c63f0cb51c3e10f827b1f691bf621a87110e1e1dec3e587910eaa11740b18fbe812b38ac3f5806500ce02547108e251b660d5424a86bd0df902560328db3012a2e4a3f5ce2b19e638946ec8e25086a01346d986bd0d8638e471b86130a460d647d186630fd53f262fe808a9bb301c40358e211a6a09f46ec81111f913f5e2f4865a9f8f0d547df4695837e00ec052426f84de33cc71886951f4f10f430e848108c538ce0d880a88dfb0dcc7d38a2c8d2b09bc6798e310d9212547158fd70372389421a86bd0d8638e471b86130cc61bf405482710c5a0a44710806106ae02343ab877b0fda1a547e38e328dfb009401f803b1c5235bc2fb832d09fa112c37e86769faf12547158db300be38947eb8195033635bc35e803b1c7202a413882911f8638827ebcdb31c4a38ac7eb8e2106aa2e4c51686bd06e53f5e1488fd7015200ec3618d6f1c4a38dc1a6832d14413f5e6d98e2b1727389435e86c30a9e06fc71c8e37069a35bc291832d17253f5621d84548e3f176432d45cf8fe21c7a137c5cf04dd19d621d80450ce91fae3c787eb0d2d172e28985150b9638a2046c21f01193e6e30e843d08fa3e6a7e9c5e50bce008a7e7c2cf02013f0e21a835f1f463efc7d4cfa90f1d3f060888dd88ceb131c22945cf823a3762137ce310cea3f0c2e785c90d7a) (ReplayFast.packedGroup 6 0x1df41aa876d1d2a1844753816f1cea0b6472a8dcf06aa0e3c68881a108fa350c70d81eb1db911f673a8111071e34446a1804f1fee3a140168eff010e1c1c32e82d91caa3ab423e8e1b035214d479e8dcf06aa076c12889db059e404279ec53508fa3ab479e8fb8a023106408245359d5a103c808447d9cea04441c78d111a86013c7fb8e85005a3bfc04387070b9e197416c8e550a6a373c3be83550eda3a543088ea702df386c0ca81db02de11f428e87209f7311e409a8111071e34446a1804f1fee3a140168eff010e1c1c3c482d91caa06240c680730a3a3a5430b845c8a6b06d423c41119a860e3c68881111d5a0e3c6888ff71d0a3a9c30c846b1d2a11a4390851d0b96373c16c8e551a86013c29a87070b9e386c0ce81db02de0d547dc45359fee3a141c78d1108d63a5475385cb1b9e00b46a1804f0a69407622f8ea6a01b11e416c8e55071e344413b827d1c8239d47fe8ea69fef3fdc7534fd78bc63f5a7fbc45f08f13fd674a85cb1d4d08b6194822c88f33a7c6d0838f1a221d4c73a81a705b2395413e80291a86013c08982d301063a9c383865d1e52094430b83551d2a373c23c8ff49fc73f8c74a4eff9dfe350a7f6c60f20193bfe1c781111a211eae14085f90662020c3a182308a33011c7fe42d99d4e3ee428c8ea7071e34446a18113009e0a1480f8e4100563fdc3848f131e423abc16c8dcf0342407419383291b4214540a942d9871e34447f682d888ab17ec3d542d9a03e39046a18ead0c4a3a9c80e83291b4204d4038838f1a220a14015804f02263fdc3868f1b0a3211541a98f011dfe063c16c90218b723ae280fcea712d63f0e2478e9e8a333a9c6a181951f863a148108e750a32390480f896a8a33180480e83290656368475785190092407c7ea50218c023ab4312828f0c66407e2428e9e9f870654753838f1a22350c089804f1d5a00b47e18eaf0bee407c73a90211c820a0404187091e2608c419881c11b41408614786250c060ea41da8785000e092280fc38f1a2200b41428ff70e123c4c7908e410aba25aa334c669064940761c78d11050a00ac089804f2037020c3868f1b08420e52001c1db0005406603883670f09405e0228450a02b183c0258456a02702d469142b38c7e0aca808c41302093fa61c78d1108d211ac7f48632a01f160409c84f68d2f009c0278696a01b012c7ea4fa39f46022229acfa3010514be29a852f0b0105260a48230a017129422450098a261be2803c11d1c354016300848520053f9622f8da1071e344469780271fca020a7dac04b1f693b0e0248ec2a00701143e3500189de3ffe256879b0f7d3ed61458fb49ffb0a54301833f04913fee01680291d0a117c6d04ff980ea3c5a790c32b1e413fde1c78d11010e020c0d081a71b9e36842e5845f1d2a11ac7424ff580e63c3a7f9c5fb0891388630e8e209fe3108c70d4f218bf208c2321c49f0c851c7618c837087233c841c841498e3a05227dbc38f1a223edc23580451d093fbe1c78d111fdb06a470d4feb849a39d46e7837306aa2b627f4c6011d093f9e0438f5504a53f960d18e1a9c4311e47104fe38b96373a7f0c38f1a2206840cc8e75067e36827dcc6c91ce918ae315826a8223044470d4fb7871e3444234846b1f6d3e8e0ce8e1a9f23019c054438f871e3e1673a87538d923a9a1c7cfb91caa3a9c24a838f0c2e3e8a1c7cea70ea63904301838e8ea71d4c7538fb91caa09e47c885ff0c023abc742832b006e08c43a0865d1f0a3a7a7c8c7531d4e12547dc8e5504f23a7c7c2874f1e263f646978039024a1f1c74280371fba08c46d08327065606fc34a8eaf00263e427ecc02f057a08ba7c2c7531d4e12547dc8e5504f201746e785cb1d2a01847948d4302463e123a9c5f5071e39042fc85fb1fb10e3e7538fb91caa09e401e82971fb609246e7832706aa01741c787529fbf1b0c7574fdd806a0ca41184fdb892a00f414b8f9e9f0b018403281b9014a0024012803d0072390469782bd045e3e143a0405d80ba0d5412a4fd99d0a3e947574fb99f723a9a7e7c7ad0f813f1e30682489f73019c65d849505223ee430f86e10e36390436187851b423a1413f85fb006e3abc1a9833104621d1c1c7cf1b08420e3a7e1c6c31d4d3f0618c840f06e13efe1f88ed69f7701940db80a89f730a5c01e80671f691e1e30182468007015c38b85cf000603b237fc7870dfe08c27dbce9f1d0a18043e34fb58c3e180c3c2826b04921edc1234fa987a60b227d3c60f048d3e8e2318e949f3707346974f9588be3a127c9c0691f4d1c7638e87469f2314540aa47ab806e112c11884f90f553e1e30b80611f0b19747e782529f070b6c3128f008fcb0b6c3f24f638cf617ca278c32109e13d5e13c877c9ea718647e54f398b2a1b421b2c365031d3cb620c85bb1d71199631b86649e5717dc2254bb59e562ac40af8bb49e57058c0b08a9a9e530b4c1294f1f807e18042294f158aee171a76ec1db13b517262e484489da715547ea4ecd8b6a07b2761c5191d793ac60348f0c9c7301a43ea4e378b7607ca639cc730b0138d62fe8632896f02d425b8d229c633ea47124e2b8c5e1af4361866f0be51fe620887f58b6a3ae23f8c6191e091fbe03281b901491f9e2d985930b8d1f96312826a8fb728f40fc89e68faf18ac23247d58c3a119228bcec90a2d))) (q (q (ReplayFast.packedGroup 6 0x13841ae4f959d3e2a847c2c3ed1a5d3e0e1cf84269e8b0eb40564edd8b2a0fd42d984130dae1b9c37486471db9032e06780cb00453cf63038fd49d3f07e474f81f51c8228d2795c3f51e37165436a4e418ab63902784c55117993bfe24d84a89df31d9439b4edd8c4205623d8c7310f613b4e20685b308561aec3734ec3877610aa74fce9f01593aee11a83489d3f0eec74f4eb387da1f22757c49b09b13ab603680229d4f0eec0564e9f83ea0fb405687c914260ee417b89f09d2b018c083439585260e52742cf0909b1395672a8e75841207e44ef4e55946a07d45504e4183f607e45e847798d9a1a4c18b87789c73101c1d1842a9c4b100c2028a7e9c372a846e7c3ef0f911c3620a870c8c4f189c3904da18b5a05a422d8f0b03c9350e0a081d29a5f10342164d11875e02b265ec6850da91dd63ba87fe8f77031c3dd47eb8d061b523bcc7790db91f26204842c8f7f14242c047bb888a1d4c1cb84aa8ea70f942c580c70e27051c0eb470d81ee1fd2286c3b7015912de256839703ad127607b82e489033b7c13643a1895a0e5e3cd872c872b00f405443918f761ffa1c7c60d04890d76251858086b71ca439142dd880e0e5c7594243808e090a15fc3a301590aee12c82de856f01cc78641e9880e0e8421541e78bf63f620d9c27f1fb105be2408e3882cf3c8419583908223013c08980828003069c7ee8743000102c6756811103ce3a9c3e4833b1d2a02c430b8e55051e06cc0f440b19c361c3415f8d431d5a04443e4833b1d2a1d4c75381e702de037c1c78d11197a06cc6e7876d03d20a3c72a8fa3043a10d438487071e2619743c4822f1c4a117415d82b706ba0d6c0b387130dee127405841e982220e3c688816f0ea61c346a18e1b057e1db469780b30452079c756829b00da1efa0d9cead02221f2419d8e9505ba1c1c32e87eb0e123c4c3c083951b4204d40358e1b0e1a0afc1148d430ea63a9c0f3816f071e344465d876d1a5e02cc020810703d212dc7428455036605dc23e829a896f010430084b70a19386e1ca8da1057e1f242fd85f91d0a3b0c75742dd85ba1c361ca8da11d5a04443e4833b1d2a3a9c1c78d1108d63e5216ecd430ea60b721cac2bf1a863a9c0b7838f1a221b243618e751d5e0ca40d38f210e8e3c6c7f88394857f3ab408887c906763a543a98ea703ce05bc1c78d111c820a5473a8e9f1b42069c15f8fb708d634bc74281191fca1c343618f1b1d5e10841968394857f3a9c0f38e41052a39d474f8da11d5a04443e4833b1d2a0a2c72a8d430ea605bc16e87070cba1df46e7806b1c36073469780b3057e3e1a74fcead02221f2419d8e951d4e079c1458e550c2e0a5473a8d430ea605bc1c78d11203a3a1423582dd0e0e19743c48e250efa11741a98dcf0a3a01ac09a81b5031d350e753838f1ff634424c2c06b1d7514362868fd48fd71d4c0b781111d5a0b3c16d8e550fcb185c12947c99f863a9a3dfc2db08fa041408384131f5d1db67ec81191ea11d4e753838f1a22014402a8fe288fb01b47c143458a2a0d1216ec16f071e34448038086857f048474f41e79d5a04440f3833b08ee3a7a0f3c2dd071e34440f38e41005605bc23e8741045e0c2415f447d857e042474a8ead02220b6472a8617071e3444029816f0cba094c1678103020a0d0e20c8fbc857f3a5416e8ead02220b6472a8617057e0e3c68881e71c8200ac029816f010e1c243838f130cba08bc178825285bb0b740f38e411d4e17ec2448e8485bb3a9c74f8ead0c32044431985f50bb23b7c1a1865b02120b7427584798b661b9a1a1c2bf071e34440f38e4100563ab408882d91caa014c0b78985010e04843848d2f1e263f6215fc1111d5a11a419d8e95057e3a9a19dc06f0fb10afe75686191fd1079e75681e708d23a9c30c86030c65079e23c8ead03ce3a5431187d90a9a3be20f3c753071e344419d8da100523a9c3018ead02220b6472a861708f232ec73a847d034e1f2416783430032002c09d81070492091c0f383f1057d0d0e756811105b2395430b838f1a22014c19d8da1005205bc73a81a701121c1c3c4845d0a3a197471283530e121e0423e8ea708f2063c1a18e850b9e3f7a1a1c60300960d0a2e7c4fd1e550d0e2448ed286773a9c3018ead0c3211e41c78d1102220b6472a805302de011c7fe82491cea11f419d8343026a1db43838fef0b9e02223b6c1351d5a044416c8e550c2e0e3c688805302de32ec32e87891c4a094c22e8353059e14740c981e70fd60f7215fce1b07ba0afc7cd45cf805a009c7428d2f01663c6223cc4791d4d14d638187be88fb3ab408882d91caa373c1c78d1100a605bc73a8feb0efa06843aa8fa1011200b474284831d3d11e6756811105b239540378e9500d6373c003816f0c0609241938fe10d9239d43be83551e8905be0888ead04e20b640b78e5485b301b43f2416f871e344413e8f8482230e3c68882d91caa11e40888277201a011c72041118ea604441c78d111a86013c7fb8e85005a3bfc04387070cba0b6472a816f06a60dcc7128ff482df11f40b785351f723ae47dc8479026a04441c78d111a86013c7fb8e85005a3bfc04387070cba0b6472a8ead0b7616e40c780731d2a185c7ce82528a6b11e40da816f9cea04441c78d111a86013c7fb8e85005a3bfc04387070b9e197416c8e551b9e) (ReplayFast.packedGroup 6 0x323635c86d498331af423a86370af20f5437386190cad23be23a8637079e0f6c161860918fe304c30c8609044218dc1ea83d90afa123c35e86c90c6625ac60c8c0f06de38ac4778c0c98ff072c0e48f1904420f3c1ea83d90afa11a43ec8c7f18261864319896b052a1af47158c0d181e0dbc214904b183131fe2348221079e0f541ec857d18fe11ac65086190c6625ac14a86bd1c563204647836f0852412c6524c7f88d208841e783d507b215f464d86190c6625ac14a86bd1c5631fc646836f0852327c825c357084223b265fc607097a022a645ccbf0c4a18846454cbf997e18a4644445d80aa1172824c1c9008e05427acc6371eb1411e0e3883703f22122822c6370dd1410e2f08650a08307240e3853903153dfe0e481cb0bde3dfa81fc607090640f625e845291df0d5c477503b910a07e44894fd38392072c7e95037879e15cc36186d48e8707241ea83d9038e062c0c981bb06dd17363a1808288eb11d461385cd206e3052593c98b01862c9a81bc03b189207346344f0f854e31a22e6c3cf07b60b2423a9037193a009461385cd18f2011c7878cae88ef11dc3ec4f0f993a173463c903d207611a42358f0f194540f6301827104f60a141228c87192a187c1ce8784a0773274624903b0e121e042e786c3197140ee08c9039010e315402a85cb1945173608c828103ce1d247d08caf0b9a328c02a846b010d173614081e70e923e842e68697186e38846545037984e0094025803f009240b463c8c1518920a0408c9037195e009481c8c550b96328c02a8083034631a281cc0510332020a81bc2810e123c4c117822d0bf232bc64a86c5197140d6057810f019140ce13f8c0f0d92304a814c1cb038e0b6c083436987b215f41b490290cdd1d6678987589f330d9c7cc502f8396071c81750318c3e09aa23ac475196d40b661382bd18f130e661c82d3191130e62bf85790ae615f461c48b38392072c4594fb38396071c0838eed059e04247f348b3848e08842ee8022916331dc1398c84915b048c7764475879e0f6c164902d039215e41ea81cb184e321c81880230442179c2f68c79057a09cc4488fb3193a11d465188b1115a116c45986570d461b9a458c221184e0f3c1ed82c90afe15cc81988b1099a1214243829ea0670884061880d01420a7c2428ca888eb3c0c23a8473053d3ece1e783db0592321c1108c7904e6309c15e88910bce15fc2b9844303ce133c3a088b10cba030c654880d1f66328c7818f1101420a7a7d9c1cb038e185c0308fb2a0630f3c1ed82c9205a321c61381cb038e10ec21e8c9d194600c430b8061206631e415e85fb04e608bc8188740a067321c21e8ca300c2185c21d8c9d006217740e581c7048e09c46578297182a046423580870e0e40c632e8fb39e52094c7d98c36a05f048c07e502d8392072c11180230bba309c8168c79048e0a2c657502d8bba18946548caf205a09c4140863309263052816c43b193a17ec15e8031087a328c4498291182a11ac02a876ca05705840ef4f438b2e0fcc7a1502986820912813c0c703a9409612c83a50545408e2c380c703aa0e5c1db501f8c7a160280ec5891a8540460c08185004519fe33f86890be5403620885b9030e07ba803c59d0b422f927f8c589041e3fc27fec41102ee07aa7fdc4d51fef1c0c3dc41798b7205e40f74ff58822060c0f54ff187d203040ea4fef841e3fae0fd89729cf739ec683846b1d0d081610288369cab20cc1028856866b1bbc52242a7854e0cd472a4fe98c72128a7f2c091025939062a48bce854f0cd472082a68c1b18341254fe384b60a6a7f0c41705cf1a8c2db86e685c70b9c1e982e29fbf126c1d04fc389de1dda7dec25906e53ee62d98fb7882e1ba27cec59502d53b4e3778bb89d6b165436b4e9f87de165476986d483d30fbc0f44e75881238961f78ec29c370fbc36b49f18b5e101434989f0956b01b41334ab39b96076c69e43359d4e0cd2556c40d07de10aa53fc4091db5280633584f693e305a436e8eb503c91de61d7842a866b0a9c74f80ad07720cd43bc8303140121e630482448ef307d415345618d4a1b9a19ac1f513e10a9e74f8a6f07d20cd473a8aa107de166436a8561054e2ad22b0c40d1f710a9e15386ed15650a9e19a8e7515420fbc2cc86d51d3e29bc43d88790ac22ad470d8a7f1c4a0a9c71c85490d0a2a6c5588a8d0b4e1de219ace7515420fbc43d8879155a0cd43fd8f9d156615842ca8ab50daa38e42a48a9b1562169c3498fb708123ee6363842a9f6f389436e4f9d9cea3e745504a618b2e0fbc3f543b78b0e12b219ac7291d3e29bc73a8aa107de02b419a86d50b2a165c5598aaf04161d4c4ef83ad15190cd674f8a6f1cea2a841f780ad0ebe19c419a89df076e16541058ab2876f3a7c5378e75154219c43af872907de031c2c781d7015a0cd44ef814102862a347a18aae866b0de40f483ad076e2a6c5468a61062e08ac19a4e759cea1bcc55944ad893612b273ac55b1ce93e562d885c69d3f3e5420d8e9f1ca93ebe2b185029f4709847c04e9f9f2a3a7c2ad821115653e5674f8aa11f2a2acc7cec20b1d4e277a7cace9f1f2a2ad455083ed0b2a3acc36b8e250c9e2ab42c785950daa19c436686851c7215243418a8d15362ac455783e70b4e13bc34981470dba1fec394874d0ee6075c25385049f37)) (q (ReplayFast.packedGroup 6 0x3c448028c9d038e224c651408398f209dc6248c95034e020c38487071e261974790808d19721ae465d489388d63c3a053c89308ea049401c80a691270f6c1e781cb052e017c162812500720352448c1c90396088c03a802290cf17ec01b8f51045d2196364834b0491218e0ed8c68903b09dc043471780e20d9c13345d18d9232520b2c21f0e2e1974129825101da17440b286f48ab315642a5872090233f4c781480f8b5e078a3adc1fb15451d1657281f914cd1a5e0e38697038e218a388c1f512f102660e481cb038e0a9c04c809f0046071c388884503ea21ca388c2091ca918ae03a862a8d2f08440fc89788cff07247d546498d8e1b521d5c28518f9070660a8c171826017c0e08c0300da30341d582790c92303a1d5cc1300be0704601810f0c9218dc30c85fd00d6301c0368c0d07aa0f64607836d06aa196c07a8981053619fc15a806b180e01bc608806d181a303c7ab87510eb60d541ec83d506da071c16780f506260eac4b8467f802e005431b8007079e15cc125867f0da9192600a80170c321a5a1d5c1f91811070602f81c1182201cc6038075181a0b4c1ea80df07b60b7c1d542d98c463f2a0e0c1c105b219241458c128c93192481b82a48c930a3c60945cd894e1dda0e0c5cd00be0b640388c0701be300408783db079e0f540e381271812076c3ef82eb05e607344b68973180a0b0c0e084268b9b017c16c8071180e037c600810f079e0f540e385cd04b6049c60481db0fbe40cc0e68c0b180a07042138c0f083e25ca2e6c05f05b201c460383ab81be043c0e381271812076c4b742d988b2037c02f83db07aa303416f807705a6300408781c7024e30244b781cd03ea30140da8958821f043c02f811d0236045460080631835043e02f8c1d021e046461580631811017e16c805f092211d402f82d90b9a0f6c1e783d5038e1c441d582c3047208dc324822105120a5c1498fd31efe17cc3a28427101e319a3a2c05f0b9a0f3c1ed83ab05860a5c40843ab8e2211d402f82d90b9a07240e587450442182401e8289052e092c01183ab1023309408d8c6687573f4c63383db07aa071c1d5880f8f22048c27082df1f9630e446281fb10d11e460e3880903f220723a2c05f0b9a20443a2811b0f220af481b8c768f2307240e581c7101e025c3c8480f8392072c0e3880d12da203c01181f50136255a3a2c47500be0b642438c5d00be0b642e682710e222044252803118ae0af40f387450e2a40d44568c2a9023307416c805f10ca40bc60d8867022a2042433c05f10ca11d42e680971fa63f2c614486580be0b642e683db07aa22b416f82911849204602f82d90b9a0f3c1ea902f183620441698c29183e35bc213845c902307240e581c7102625bc40881f50046026c4ac48639fde26e2388c05f0e220b642e6809709cd1c460e481cb0e2220fe2ee85df00451c4623a805f0b9a0f6c0e483cf039620fc01185eb10c60a5c38848638396072441f80230bd611d43288fd308ea017c16c85cd07b60f3c161828907b60f5465888ad05be3f2a41fc47507b60f3c11085ed0e21121e303803f090e40f22e6c5cd184a0b6402f8c67039a311c41dc03b037e124405445cd85b2017c23a83db079e0f542fe84930c66186430f8fd305c200f481782c3187217345638c29057a31ea2e6cc7b04e6322216cc05f08ea17346558625194e0a443c286250c6e15e41ea82d88f1b00f44594743937a031c4c5470b90b607d444445cd9842173408d8c628b9b320c61085cd0e1609cc13c8ca7012a324428c8c45039a318a385c05f08ea07241ea81cb038e318c3a182210c1200f4011870b0492218c0fa81f910763b6c44e47439842017c1ed81c9079e072c0e382c3012a0af43a1878d0f2302743c8802310ce07d441f4791838e21940fa883c8f1b07240e588911126008a3a1c03b039a3112388c2c30ca11c2e14b8ca68b9b3bb46418c2100be0f6c0e483cf07aa072c16f8c3105a6204c4088023007a0b0c04a82bd130d08b62e6822c80bf017c37bd037194d1afe33d866e8d6f1b2460746978bfa0f642be86370be61b1435f866e8c2719ec36a405fa06e017c65841c18392011c19f81c1029d174e1428c9288ef2c8c0fd8a6c88bb117417d82f1131111764c3830713250576140828518e103267a480c880bf11d431b815d00bd0b662b0865682bb18641e7857907aa15cc32b86d50d6e1b9a02fc47500be32fc6128c131936009c08c815d05b231dc0f385fb0e923e841b4876d0d2e014c61a902919090da6234846b0fb2328216ccc1302ba18dc3048c7f05b2184431186251c96321404387071f6605b216cc6370af20f5432b8c9f0dcd05b632e870f1869057631b827104f60a041428c8518ee324c11186250c1222cc1b4800f0be5017e23a863707b60f3c15a82c30c1231fc4778c1900be3092042c2a718cd017e08c80270396072478c8c9b08ee328402a805f0c223f4c3108625008e32d46428c4704f605b40438c530e0e1d0c3c4851d08b9017e23b8ca100aa10cc08c80270c6e327c65a861304e209ec1428c8519260b641358785203230d4167835318a602bc3e1878b0f1a1e4438c87110cae03b404286db02ba017c2e986f68c27184c02a81c9038e021c383870b0f121d6c32d87c308ba0b3c629851d0626062c0dd8c67083e324a64fc3cf0ae6) (ReplayFast.packedGroup 6 0x328416c84570c2e014c043802502da1c1a16cc001190a014c01380a7193600b403c809901060b641b6808718ee1c24304815d0582092c3c082a3067e0d0462385cf196502160008c8500a6009c0538c9b005a026404181cb010a001c03782d906da30d40438c770e121c1c16087810cba036c79484a50b91021621e80270392072c0428c770442010c0114085804e0004642809900a6029c64d802d084e021c3848f130f0217ec1b6844b046201040a38c468003009c0538c9b0132071c042843d112201d40208043188e31dc2fd842700020eac649805118a606ec7cc44278212044c7768c348757009c0538c9b010a10f4448804318ee17ec02083ab188d021605380790106072c0e38ca1084e31dc160804301b6130c24b8084884f01540538c9b06da0104623842708af047463344278bf601541d5c02d0132021c000870919261e042e786c719650db60538c9b0bf600b404c808303960b6404388670e120ad43c0900b01b50b660848787194d029e04c80830392072c21d8607008a131c22b80db1ed20ad4160810918ee00ac0538c85044622440118ca1009a01c40438c530e121c1c7898789045e1f0c2fc8cb1196a322c21340a78056042402980870e123c4c11785f90a2232ca03bc113010d00960298007004a3eca013ccb105b2020c1d58077010618dc02f806b00da0b64026810f013232846128c8518a6009c30b87c5010e32d438380a7037901de16c8ca100be0134003810f0132020c6128c35004e0db404387070cba01dc6298071190a185c3874077984a017c08782d900f2056c03b8083000e0db46588625009a005400b80830c6e009c04c83cf0ae6021c38387890f86056465a44278cca32ca1d5c05f000e32841b6cca708d640fc64d42d980be01d41ea806f07b60b7c04181c185b232c208ac4bd0fd902660418115013209c40e0815d00be182400385d304920d042ac41c1850231da04cc1150132304a08ac36d022a09c40ae80990382187c364827b07550db608a827102ba017c00385fd04921b241e783d90d860d2c71a85530aba41220aec0430afd045604c81151816026413f86b6822b1b240ae4099907e17441ed83d5038e151c04c806300ce0b7c249808f06da31446178c7d022a076c169896e86db0264249808f0ba20f641ea854700ce0db4031883f079e109c3e387ab038e076c08a8973070225c2249c79119621e442e88c970af2151c04c80690afa09c433f84931c6a186c2a0883f038e0a9c03180670f1a1eae13c8c2c8f2318dc33f883f07aa071c04c806307b6019c16f80690a8e15e42be865b037a18642a0879109220a9a3c8c09900c630d42e88c930f1b026403480670a8e20fc0e387ab0f8e116c0ed819f13c919fe04c80670ba2320c13c8c908aff18241608246813320fc1ea85d1079e109c138805f007215fc05480a308d2155c04c88b310c915fe02f803908ea3f4c138867f0392072c2bf8023044622c424a86328aff20fc1ea85d1079e109c0e3843d0f1a1e4404f82a70afe116c44e88ad0a9622ce0fc81fb122d22b60fc890e913b071c432854b110515fe2e8857f191d1e360e3878c8a8f20fc1ea85d1079e109c13881c90396019402f80390cfe22744588223004606e403281c9038e062c05490470a8e21940ff81fd122d2276032805f007209c40dc84950151224e0a388e490cb071c431c8770422222241fcc6704e220fc30f84951c6920fe62c85d104f2316a2bfc2710afe15e42b9857d00be09fc33f8c728f8f09e462747ab84f232023c6c1f7041a21da34bc20f0d2d1e1e2618f688cff0b043c6460f9eda3d2a2e8c6c70ab30f3c2b986d488eb07240e5883e837b188432d4083810632a42478cae814f0b3c3c340839952029c00385d1193a1eac6438083186e018c0358c1518aa32bc802860108be3eb46138fd5189232e423a802709f204cc0cc8c7904ee05262fc83310291020e3d58c870ba23274053804d000e32a40de8c5500ca3054657900508be3eb46138027021611d4364808288eb117c3009005079e0f6443283db079e0f6414a82c9069636ca0dec1bd02b6037c3d580a71952183c6348475012601dc65b86230ab213aa23acca90ba2327423a8c27039a312405380070cfd183e0de87ab0ba2327405380071952024443190050f8e183c14f4863814e06f404880df024d06f606f87ab190e174464e80a7000e32a41ed83cf07aa071c4318c15112606f409282df059231a41698fa703b640b453441bd82b61eac64385d1193a32a41ea83d9038e11d40558c2718d2076c0e68c49037a32541b6835512e1224e2e88c9d1952042423a8c27021a31a2431c0df0f56321c1ed83d5038e0b7c13d82d310c6296a3d5c5d1193a029c0268ca900da019c0388c37182a315465790050c02187c22f8fad184e312465c802702160664319828b0f5631e23c3c65d04a517460e38f0f0f0e3054235802d195e328c053807318aa005c0038891190e01bc61b804d0ba21f7e13d82d303420d540888f5504a11e1e053800707b60f3c031806700ca30dc6438c55195e224c14b878705920a5c6548c69038e04947148c9504f21f7a449cca907b60f3c0e58893184e049416280d4912731a40e483cf07b2073462481bf02a2053c28a86c90691029e0538cae88eb011425f8f68814f11d465480a7182a)))) (q (q (ReplayFast.packedGroup 6 0x32d665a8f551ec62de27b4c3f508a93d8e17c8be69eab32d417e86ef16bd32d67aa8cb48fd7165c3f54cbf828e32fa7abc03901ad3d56650840b1ea30fb47b74f4b87da10b278fc3ab1e2316647884ca19e3e3282306c29d0c1a0a8a7a4c0e315513ca637789169e3f373c18482fd15f93c661f786d49e23192c787c6810da110be2cc842f0daa19143258f629df32b143778aa89de7101c7c14eed8d061b42761cb8b1d831bbc5d24c71882231c275dc6ef16f13ad63778bfa9d5b05040a38a509cab0fbc3e14e4b8c620a8a499c9330e5538de18f857e85af15545ef40b785ae02da306c03d0c1938ae18f83dc9ba7180c1244db39f8a203a6d0c3e70b1a051c0e94d6f8076053a408c3fd1021350e0b883249a3b1cac3b0833299c305a42d483631df2078266fc7610e6d0e061c08b7f070e2eba1c0c37d07022e2a65fceef066d010e16482c500863f1a65ac2fd061e2b4260dc01b001a035a165c10918350ace65a82cb021230842cc82b3197713a468f4cb98dde2f2265bc6ef14b132d608482cb191e0362659c409195d32c60a18cc6995f0fcc3bc48658ca62192655c00702a132a61f982470db1011e1a580470691329e12386d2994b16bc20281e0901f10144074ca38e621ef2613cc27175e28f41c28ae485d301c41744ca186220c245914ac182c6057c5604c9d844a088c1704c9b9df20d8264bc6930db9060e0c1817f00453256648807105bd324e02080430699324617282df0c4a1e12647c5991841322e00381009913166436a42b38182030c59740b7816e0aca643c599085e191460e4c858e6e24ce29f81ac926324c449980228ac3104c2b0483f863220fa123c3490c12091a0d5c7370a7e06aa641c03b02a132062dc81f28ad316943cf87b309b215a42944c7f81863472638c5b9030e07ca33ec40108062b12314c15b03590b2e7a182cb0c8e1934342867d18e20ecc11a871b069a089c18e831b18aa05442f9803b0c5a0a8431486ca85971a1433e8c7107e21b642cb83b3046a0fc438d834d18020c6c165804102a131f615482c48cfb34441888c71076208d434287e9069a2f6409f858f01863f7c33e435b86b606ba63bc58d18ed31ee2ae8bd098f316341f18c778286074a3dbc0010f6d31ce031806705bd31c66888c6986220c3c5724c638a9e2f8a62ec17b1f450cf61eb833d058930761a180dd0b76188460e4c5982863b1a62bc5e50bd6195a62ac00f00420542629c3f10d12193436949bd8022099a33ec0c303a10a16142827b1c8d13ce279869d0cfa26f2628c1ef00d63ae2627c0650311312601c80a4988f311c141827d1ba5311e670827519bd31163b18726987313dc80f4c3780ca063a61ac0670f0930c609f834e92e3105c4b84c2f8d4a0d0a616c5af1e7530ae0038266985315e43734c27984e0e341c18ade984f28c41c089f4984b056c0f04c2187e632f24b8c6550ca625c260fc6a51f1e1b52343c34d069618241e890450ca108ee343823b06993076764815891233f144484c1b89d237ba1e9c3d30595306656880e114cd305e0dd81ee982b11142554c13855a0f72608c3f1047e1a1c1a449598b5e2562607c45b1c05303620081e2978b072418d8ec081f703ec5e24c0b847a05341a64c0788962daa456ceb9016622b2602ceb719e51c7e2eb871e980729540b489e698030f5c1e68348978b03e40114a6983de3b2c0c74a5b94622f140b08a9e937b0c74337424786920d2c023824693170c7433e8724930323e41c088a692e30fc47608ed9063a17ca4b7c79b095925b60718d3092b70c741ee495981c2078a477c44b17e522c62258aea915b07bc75c806b0201227600c818e9123038c2d681e290cf0d0c0de80dc90cb19542f9483f88220f72408c1690b5207823f2c5f30d52098c1b747df86321c6a354c69f0d5217ca3ebc3fd1b411db6140876c8f8f014c3ef47c587d2408a3e1c40b08591eae2ce8ec48f2303d47f2478d841640723c4c5a920551e1e01490388ef70f9c6a1471b87e23aea1b2c13b06c91c3e02c8f288b930fa42e4449387e6124a34bc5bd0d2d1bfe01b8ff28def01843f246b780e641022e7c0350b9d14de21e85368cff102c3fa4665838e1dea30dc3ef1d6912362468f1e80eb01d43eb45d3809636ca2e8c40b02f117262c790268aff09647c041918b660642225c58f089515ae35283708ab316a40b081e08577103c15d45478936162c2b544938d0a1b4a231c3ef08163b0a22bc2e105ca02cc75644558c9e10ba225c0c303a9109e2d686e707ee3a140f143ab8d423f421b6c4191c6d0da63028f58868316942778ffb0a4d0b663c08f1308a90706246846282db019c148871a821f00dc2fd844a820f019409a81b1031d02660358106810f07e45ec40858bf60212041c5fb006e05b2000c1c1000201a423f82d91021000681b80010132020c6098ca105b21bdc087808718ce017c612806700c601946428c3518a6185c05781db0f950b66003803900bd021601b8084838340dc0008c1282db173c19886fe821f04943c340a7806e17ec117408782121e1c087408588923bcc1174001a06e0002013c5fb1fb900960a3814312b500060008027010611a433a83db07aa326c2358ca1194e10f401288910f0e048416f81c0804b001c1b48cb08003009c04c80a7193600b40008c85010a) (q (ReplayFast.packedGroup 6 0x40d438a87509fbb018c052481d805620727afc6171ebd057614b815c9bc737546f1827719c53f4e386865a9e930fac7a484289957004c6554fd183a23f1e3d285c09f670fbc3694fab8ef63f142ac4ce195ae33841a146e5882e1b927d3c61d0e41190e32286429ed70f9c0e94ec3880a079271bc1fd1ed532761fa8ec298d30ff4634478d874a38da22bc3ed0f850c8e1f3878c850f0c8c1434165993a115a02bc05702c9393e1398e4e9f4707ec10588369ec714e47b14f8383fe21da7c0c3c906e1330e1088cc29eff15742a7846481b7004400380da961f17245874f7b8b42168c2ce8ac29ee716842d1897a9ed70fec2ac4c0d81c230327b1c07308c9396e72d846b1cc53d5e1f986d89e930f441e483489ddb04e40a84cf784e60a0467b4e478442391a649cc931ed520fe0e3883e9c8f08941624e278b0e16145ea44cd808a1332711c6011fa936ce5ed80c3137533e60fd85bd1002082c4aa497f88022d5219ec3f10679046e08d897e850b0a1467c827919f933d611082230541326e1108c9a99bf204448547bf81a2008a287c50f0f7d32861088ca0998707ec4394ca183f6297a64dc22305351d6e108875a959f07ec108820b13b92b26303844e821734c468f810b19cd2b1e39981e0930f261c5638275050633e2563ce4704ee33f24c3ce271c4609f467a49838b7a0844218820b12bd25fe68f811919cd25f62f184f68617083c1088fea85f32d744088b4c85eb0be418582f512fa2b22185caf9159e0c044c942f985f20c2a4bec2eb05de260a185c97d130e0bfc4bf42f9860a0be41858ac6990f1674292489d802222724bec2ed05e625f217ac2f505d6262212fc3a9013a18b412f4c7b9b423f1440841dd88020772634c5a902d20792601c419190d2b5e2cb8eec915b071c45681f284df29dc0fa8a0883570c5c0fa8141158209bc13b81aa95830c5c1f381f5028230b466f833284df10140fa815f04dd1d8e52c81f515890d8633886d484df326c61641dd9d6e1d8c13781dd05aa0d8252dc5fd0c0a1b2a12fc25f054519b63368a5a859b0e9c12c82cd057522b608e83dc8cdb2b04601447d8d860a821c0c38115be2b5c1bd8ae484770ecc11d436b883230bc173818e83ef301c336411d86d631ea07ccdb318d203e46d98f491e6a3ab421881f70b763afc06e8f2d08fa10641a18ca102120ef434d8f5705360a8c11c863110ca13ac456811b823a046c6614f5783ee03e46d98ead08623d462dd8419037207ba7a4c20d12253cd61068916991700246454f1f8ada1b52777c009000e03fa1bbc227003e00540c583769d87193434086d2990f071c76c8c8699c3191478f4c97881a3bda63dc13b0cdb19b419244ab862e0ff467041f7895603e40fb8207041a2b1452c846317cd12ae37784aa84cb05ec1d4829d0d5217cc1328372895736cc07c8ca108623ab41fa8f6917b2030c2c78ec3175e0ffc3f58bdf192e1fec3cc84ab088a31ea389c3e70e25325e64b8c629d873ff475f80df0b3612b47bd8eae8e2716343894db381f23b0c7778e7505fa36ca777c4631d8703e41f787c3100138de0b98e369d5b08340fb8aa89b6707dc5434d1d87fe325a07cc30f01f130763388c18871f0e3c43c86d283570ffc2d7815f03560782477c31718310cde1f0833685a30b441b04613888a39622bfc1451d8d11561fe840517910ace1d3857e84bb0dfc19b40f981f223bc63440f9994223bc07c831104b90a761fa861284bb0acc5c58aa91e920f9c1fa85ad08aa2f6422587270f3e3aba07ccc1d194203e41598417038e347406e865306860aa4617825d1e5a0eac16d82390c5e1b0414e4d1d87ea3b6212ec25d197f0fd41ee4cb5827a160260ec31111de0bf45af4c1987ce32fc6d040fd8036005407e48b18832071c76c88b10dad19a63348c078032004c08049599f8a1dea477c0f9081a3d2c650436386fe0d8a458c647183922461f68e388cfb3bbc3bd45ef87ce050468e877a81f303e42f7831117cd17be07c867d1942224457b40f981f219f42f78eb3194117be3778ae48597010c36940f9994219f445880f9059513d6190836e85970acc16583bd07ea1fac0a9845502123b0c27a8113183213b41de8ead198e124460c42cb85520acc76183f508aa1fac27a80df0576301c165837b1e9113d63778aa91b6623ba143c4f50cdd04de1ff8c970d26058c7b940f999420fd433e88b11942042407c8415038e0aa415987eb08aa0f7476c825d050e3b5c1618ec3180e23bc39387f709d204da143c4550fd6042407c82b31d8623bc396879b196909762f78021064904de11b864d0c8e0ffc20a82a904ba0b7c07d8c97026e30642a786ef17c5097612e828b050e17cc33d8958996b071c20a82a907ba115408480bf196a0c9400c800b01ad32d633d86d50b061bbc2568bd898333ab46ae4c078dde2eba4acc66d0d9503e620a81c7055209641d382bb1dca03e422a83dd1db20c7c4ac823718ae03ea4acc2c31eae0a6a458c67d194222462048f508cfb32841598cb50cfa2b5c60c8af714ce0f9c40787350e523da4458467d8cfa0bf45bc467d856619f417e8b488cfb328465a867d150e101444883e707ea301c6d0864f1e6a2dc233ec3f50cfa3d8c4ac87350e5211543f588ee9ec73dc477c48ef87ce36844774c978b4e325a7aac6ef15ed) (ReplayFast.packedGroup 6 0x85c7c1456ba05e23cc0b0887088e3003c010801705ce062c2b5843b992e167c56785890fa617043e68eb708e210ea3e9c6f3109111c679d847107f623b22f2c5ef1e7511c679d855911e509267e38da0801f0924007855d0a9e077c2de843d09ca380c3798877121d0b6e76483d5079e3234373424985b6229c2de8248801f0b6c45385bd001e092643181df881a3892007c2db114e15542c4854f0b3e17043e78729001e24f46d08c8f11bd003e2c4859f0b821f3c39487cd0f663adc2f585e510422044007865b1f1a20aa007c5890b3e17043e68eb70f661f3c3948821102221bc1d486a50b821f4c3ca87cf0e521f343d98eb705b615742aa84711246116c007856b14fe056c3f98908801f23641f38f6b03aa02fc007809d1f7a056c0ef8126801f23642f285dd087a003c31982491cc60ca4716447187521a942ae85e50bba10f400784ef1b4221ec46a845b0a4e056c7de8633112e09247168e63050611c243dc3a90aba15ac53f815b0fe6149c43bc45b120521be2aa88f11b42323c46548218b3e15742aa888110f6116c2778da10a4e321c437815b076a15ac4628a7f08771bcc43b42db9042209c21d801d002e3cb408084190b76305c2ae85bd09d607bc0dc888301ba0b6c14282a3113d220e22d88c8904f1af41a1443b904210642dd855d0b7a13ac2a78827124e07bc0dc820f087a10ec7018dfb08d6339a410c55d0b7a13ac2a78017003a03fc41088271106080c4b64821803a005c07f859f0aba16f427588e503f615742aa88f9124620842c284ef01c6170461983090f9a22bc3bb8f690936247a47cc43d181d23962ae85bd09d610f4404887b08b6083c70148c9887a3a1a462c5e5087a005c438835906be3c0472248bd86d607ba1adcc7702860d6a3cdc79b0fa522e622d84d28d0f082c343485b88320b9a415ccf311791cce0a28e328d0f17043d283228bdf1ccc2e0451b88023eaa216c38504560c5c2f7441d828206b21c3c6ed1191053e0a7842d122d053e20e8687029e23943428387083a146c1da855d1256108c21e843b1b0a399472e81bf08d633fa1c3c41d0836053c4728f3510560e1c1f986710bca1bbc4a98f2d01ba1b4c07b8fca8d0f082442d43878836218c20e414f883610744318f351056082442d8327029e0e1c20e8f351056218c34388a78bd61794444cf2d206a03721c3c379070e0dec4a546878a361a1c62b8d828f6336843d885028e17396c67e46878042003c343441d8042003c20e86878e16053c1da86139e86054220ec41d0c26053e010800f02ae15540a74613885a245c20e84210042005c007843b003a3d0c610894318aa1664498855d09ca184c495441d885a245c37789531172107447c898106f6239434283f3092630841a6856d0b3208d4343441d885a245c377895311721074462885b0bd6179461786a51e4e3e3c2b088890aaa30842cd865b128623946d083870e4e229c75b8c251f79378e7e28da0918b245c28d8d5707060e2447c88e506323bc245cc51b1aad1c2e21689170a36008400b870b077a0e9c42d88f904121b0445c8953068622240c4815f1a8922e62168f288e1710b448b830d114d10b621688c5015a0ee417b88a6885b10b44a98d110bba003c75980ad1172092c1dd870b1e5a03dc819470b9a22239428d8021001e053c3858d5304560ee4453442d8812344447280171d6602b421688b906f20eec1dc83a3079a216c45388f9192206ac44480f7060220aa449c3eb2079146e449885b0a360504472451b912604fc28d8de29bff1b0c3638cfc82f310640bc494b91f2229c0bb809d0389224e2aa89431126410448b843b076a37fc7d1855512861574495854f129610f427e845b1cca1b0c7314dff9bfe410421189169de31a14704c3f3069515ae18c84130ad5146e21d84410d16165c28d4dff9bfe410448b843d0a9e15744a5892b08b610846f64dff8876070c2ae85550d8e1b2449589431bfe13f46fe4dff887a10ec6768e0908d637fa21fc43f0876193c0698ef0a08315544a181471e8a239276dc40b1db540ce07c882a906f40cc43b8209106d40fe385903f10b6082422b8916a07f08441058457109140f62058778a0730ecc11a834c9bc7250c0a1885a83bf037c0ef4c47988e378a7e8c20b02863f4281bc20f0b8140d607b865aa06707e40fa88488eb3165421f8441038e1d62810c40b204121a614b863286270af418981e69027204c07188689f4710942108dea8eb316d42c0470b9f461c2a189c75906252476379891ca05f057c0b18882923b1bb448e502d882a3ae2815c2bd0cbd40a620a81eea04f1e6c2544ad38e561eb428045478e62151a4f6c5d720851e0e569814313d91856033861480a3014401581a1050602222e7c4fd0b9e0cb43c14ca183f208244e9474599421d12459c27f1ccd218e45988629fcf165478c4fcf84f604640298fe699f313bc7e78ec6820f0d4c28e81069003015401481a701111c464008cf90e22259a218c4311306259c10489b89c6338c47af4ead86163ab44bc81f913711f6e56787db204707d41048aa88a7314e415b465f8c2e09cc387865f014d40766918580a01717142974ff382a23b6c0ab4fef828624cc63b4cbd87e6165465e4feb881a1b9a7f2c5b5081607ba719c15f1e760dfc642475180ca00ec71947158e1e))) (q (q (ReplayFast.packedGroup 6 0x13f446b410183de105408041178bda179c08b45f18aae139a08bc6e7022e1b8a232cce91bce09dc6ed426f877a0eec44d41458d260d8a08bc4170cb502162f38015003e17c42ad85510a92155c27b8465109e021408b826f10a62104006801f02aa16540a3845b028909be2ad85510a92155c4278085022e177c0068fd50be2007c27b81550b2a050c00a85e708ca09bc0a2cc431b2217b400d814484df09bc2f6801b0dfa31040a28d8a8dfb00542f38465001a007c22286fd09c2243c43e8d97031602a414c8d4d033e35fa37ec45b125d09be2f6801b187a35740a2c5c31f35045e084800d003e055411088d3109624940a284ef022e0f9c13787b11aa60cac1ad426f84de212a08bc92509de212c46980150bce1194006801f02aa045c137c2a70412395447f411787ce051411182210f62354c6aa8d5b065609bc02982770c2e1bf47f740858aa2177c00685571faa007c2ad8155002a088405280d5022e212c464881f040e356468a8cc71aa6030c060807b0109045e2ad801f0aa203542ab800d002a029442785e70a9211942ef8fd502aa088441e880b1082200c0a3893d102a11ac6ac81171a3120566ad81171a35202e1108815028a24f403e880b1286356c0d482091afa0ee440c494388d635646c681a90d9235ea49eccc919a21b243618ccd0656335240ac81500fa250a41ec55b003e15442ab800d002a02944278155107a020449e88151287081c658493d810205141c58939999a24de3648cd0907b156c00f855101aa155c0068015014a213c0aa822304422104401807f028e33246658cc104ea20f46ff8f2a9243261c44a487d999e36442358d8a909f15442f8801f0a9213dc006855b02aa155c2ca80150442213c46b8921126e21f40e385b51caa1604482838912720294411807d04263e2c3638ce2927317b400d890f094524de490893911ae213c00a85e708ca003400f815503b205840c5814108b6352a0d5c38b03550356006801b01aa3da460d493188b63652495ccdf11d1249e6d089049247162c24d8ffe907b030441e4363862e0d8a255c37b0955247e1bd88ee8137026c11b829a923b096479148319062336c6da81a71a9920c64188ccf034235fa418c19b033233ea172c2e510620b7a48bc011000e035a487c5b51101242620a87f49207169447ec45b09b523e660287268c870ac432141eb882a03dc0f5419183221b9a357c6af0d5a17ca479cc3700161fba478cec711aa156224ec2a9093923b61548efb093b0b7c76b849d0585239e22d852691cb16cc7f546658b6a199246fcc8503c123662d985950dce064437447b18b1a051c3d848d58f5a1cda468c5b30209232e07c882880831b542b685730dce3b641d5400f8166010400748c98282234a462c3f3117b1a1465348af8bc20e7418c85e30bae1f92453c3f5053a327436b86470be5064631086d70c6e056203bc6a50321013e0278076913f01bc78648978c6e188c2f9488f88323b2a441c4ef0b3a149a440c59309c2171a43dc17302f61e0a43bc5a3158e1702438c639016a128a007c00f130921960078ce084cb003c1324183801e060a217c00f085d217e007886481f7003c07d4837801e25c20b2c00f02c90eae00783aa9063003c7ac4369801e0da23f2c00f0fc91aa600786a89057003c80840cb801e032a40ec00f1db9204e0078f6482b3003c0ac45f3801e17ca011c00f00451fce2db86a30dc51efe4b08a35040e26c216cc03f08a106c609a81b100760b62370c06705221b82137c053103903fe07f826e88ef00ec03281b1014907460a181d0868f0f5c1e68346829f053c23b81f914ed1e0e00780cd0f7d1d6e3ad8da719c606646ab475b9e9a33340cb8cd88eb305043c145e593a607e44f7456b8282354c6b2832b1aad127600786091eb10e6e0058f96810f1d6c0438aba85b733a413d8de6829f07ec1088a6c81ff07ec10589d4801f003c07f402187363f0200bc0f71ff9003e2ad80170042003c0a74021802e00843ac883680430b6c2ca802118d63b2221fc415093903fe07f814e870f16e421d42db8b8620aa10bc5b30dc5003e007891c81ff003c48e80179d4e005c16d8813207d005e16d8f85002e0b6c409814f087e1bb407f8217126e223c75382bf0b0e217c2f288fc81ff115c16d4017870e008400b8831003b16ec79940179026007400b80ff00420b6c7ba87f31a763da427443878ad6204c0a7800f05fa0e1a2b5ceb305b7204c0a78ea7001e0b6c2c486ed0ad50b6e24982db184121be1f48c7690c710142ac436586ca0f72424c3ef1edd20c6409814f0dda20c2415c0211c1d20861058c7690273f9c36380ac90131b1c7f347f3902603ac07288088fa733dc04a46778cee3b122f5c4211be5177610787c48ad7217c47384718b3e1a1a21dc0f720590b6e2f585dd0b321942010cc5705b6165401042db98ae10ec0a785b305b510ee0078c56842f16842d1888e831316642654021829e003e0c4800f083216ec01080171179081607b8f2c8313005c0078021040a062410b843a840b081464b800f08261a94373859b0de6212446884418b121a1a21ec3a71f7908160078c97040a008400b843d073a062410b87d30ad61bcc7a18c551212050c6a2443d801e11c41e88f4318aa3bc210bc43d088216dc3518540840b085c1028848842f) (ReplayFast.packedGroup 6 0x2cc0818f8700d63ec2017c61704e604940918d211a660af401787150cbe1294700848d1c2d020e0838d67010606c63618e1e820f185c03081b10e9e1e2c12a81071ebd043e7058e291b6217ec1398c6f1bf21df41aa874f1c621e04789851f0a42043c37f81b3124512e609080d888f716340a385028897001c78643c7816a12d4691437b88a63f5425d84b10a0e16021bbc00b000e063a1a7c03d1f210cde2f281f51942297a16ac8b30129098620782a905be09841fa82d50196072471542d587ea103c15480011e4a23b215cc5bb111d07462c681d084ef082463c4275892a1b82137c28d0c2909962d78ec2844f12e4438422588f61f7200ac01504c908866288a688327103c3f2419186fe2b020abc02f0ed9045e1fa88b081c316dc35786e681931bb4579408d8b6e0fbc206808583223cca00fc40d05cd006e01780c9045d003604285bd011a006c111822704ea045c112800d07920f7c1fa83f305ce22ac466826f0b12007c3528376803f242c4398015003e0884474819312560ff418b81690e6a31346d287290df60ae40ea400d811a02142de801b022e089413b88730b46003400f822704421fac76c826f07ee105c20988bf11d203844828223001a007c466815707ce249c18b81470e4e1c1461f8d551d6e0f1c16a81e284ef21cc2b983d50af20f3c61082e70ac209bc3f588cd121623a463d8904844b17b42ef8225044e0fbc556840d00820f7435d8c2884eb0214376844b1b9e3dc446382f71151021604680851226373c7b888c105ee228a08bc5ed0bce2222046c01b0bda179c37986ef010a253c444841b110a0234137811707ea0c1c45a411785ce251c2f685df1db201042bc86850ac21b9c47088f501471a34255408d910a106c11382210792104c3f588f5127e09bc1f1858d011a251c4088c7b0e6a238439486851862074a046c5b7022d006e00d827500360214414801b001a005400f86ed105a2984556840d10460ee41d783bb1fe6028c046427590320214379882881fb0dec18b833681ab1a143f4401b8212035400d40e18d0a0d241a783b502a1035606a8275081209da06ac0850212232c2948ef7081a0354376888a81ab14a477b840d0d32083c08480fd0656038439a87291fe2035468980c30dda24d47b488ba8d331bb4463444b8de61bb448c432f87ce112a0ddc4f706b9035e28385328037003400d8699065e06ec06b4085997a021234cc22504421a6419783f505851a66112822107de0b0c13a466187c6163c0e9437786ee0ea41b7465b817e1c4a08bc6a3022d193e36086b9069918c627787b087330e6448e456b8b463cea23ec6c106850cbe1978311060e2032197c819061222aa13acd11065e09d42068409118e0bc445d446581d627c2197c0850dda3dc445a830311450cae2d1820318190ca60fd8da084eb089411383ef04e909de112822707da09d600083dc8377193c1fa8e46811b02141118221011a19c40dd827504ee153c3618cf5130e228c45084ef0f6207ec108886108c6226a13bc1bb010a051c13b83290d86357a194c22304420ca4105847d11450ca664d883884ef088c11086c3130d09d6363808c83771b1c3618223044233d4490408d810a023413a832f03760ca442041bb865606ec42b8211108a0ee413b883883770eec0dd826f998640ea0ddc1bb04de09de49b82230442205413b883c84df084413741bb8776244c10688290aba24a42f685e7002a06ec3608f7f0a9e07ac1a189470cc224c2195c5e70bbe003400a82210656215c0e28f7f0aba3f54494893d08ca244c0fc888502ee23d41bd8d7b08d635f2232c54f002a071400f8464865707ec108832b10662114294c1c708160fbc76c432b802a007c0e2854f0656119623181e903250cae2a782230442330c485817711d20cac67a898711350cae11086bd104e24643498d731b0e0cac6d1432f84ea023423281470653021447081fb042221ac23188cc84eb023413a832f06520ef4232c14710810ca60468275065e177c111800d04420a843188fd50cb611941948df709fa37aa194c08504460ca442088e111a607142c6854f02b6236c2ce84ef0b821f343d9852911061a642358de488cb377c27e8dd6865f088c110832f188e088411183578d921192197c147112909d604282230442354c6aa8d65101609d441c88a3112a0cac6ab86f304dd09d611082231aaa202c6638d530056359413a837902ce0a841ab86bd1acd09d60428d57077a0ee442b86f310890236111814304ea02346aa4275828609d42b58085065e1bf41dc820b0412244a37ec5df0446003411082a10eb6333431885cb1faa35f44a1820b12510cbe0a182750ad608840d48cd519920cac7b886fc811b050c13a856b044608846a98cc71aca00ac029832f06f23c8415087410d7a19740468d66865f050c6b282750ad6355c1dc83a70286355c1108d53010a1b046b3881f065e238437988cc903f212c379881f11e9212e474881f86be3fba2b5c143010a088c11088a3112a0c8c105872b0ad6355429f83790d8206b46b3835f0de622641d1889a84eb0884425880b103e332413a8938903f06a440f484b844608846b48ccb050635dc3648d74907b1b246bb481f84ee35ac40ac6c91ae1202e6a98277198d200e0d28cc48dfb0824466465b844233946638f8b19da)) (q (ReplayFast.packedGroup 6 0x216c23c88250d1a16940b184d31fee14b21a7c435086e16b402782810e710cee2a8829512890a0e219843500fa11b213dc6ef0b2a0cec0fc828304f60d3c2a48c2111b909ee2d4827b1e6238da141c2830ab62172141c33b03f2163c2d9833b0ac2156c2a488430506215219dc33b04120d8c252835501ba0d0c31083ab0e1a3f4c7e580dd0c7a17a420c8fb1068616d40e38595203e1b44765853b0a1213da1d5c55709ce3e7219dc33b06ab1bbc2a889450ab60a5442e433b86aa106419d435586aa0d8e2ad8834867716cc37486e70c4212942ab84351d720cec70184e70e1a3f2c7034355997a0d3c4364283886610dc40882830e690d3e2c78433086e1dec813872c83c703ac0f14345882e043a196c6710f610a562198439051f16340a18ad304ed0a2e3a68500851316d42ca85c683c710d421b85ad1e16078a141c79909510a0638184d284fb1cdc380827b887210d40b0852684c319c47f341af80f60e2c0d7425587e61a1460f4253810607ca128c3191c1109363bd8c4506c508c621b84390ee508be3228050845b165436386c10daa0f2423c40b18b6a02c40f742238b2a079e0e08f0f089d070625e8ac8836716842d18abe83630dfc18b8c1c810b10341f785990109064e1d78a6102a5060e1bb8fba82db03dc171416782ce05040a38a4282cf28840a18b9082b30cc433c823082af0a241a741498c0a18e4028400d801a0982042c00d01090236006808c81c300340704119801a21ea08ac00d112d044e00686ae82230034453410f801a2362083c00d115d03ee00687828197003443240b1801a060a053c00d085d0226006885e8107003407d4073801a0eaa036c00d0325018600686a880bb00344154057801a032a02ac00d1039014e006815880a300342f94023801a008a027c1fd1e7501361da88c4803702bc00d404b8a66160201bc415197d00b611c8c7c8057166436c400f801e385a014c1b911e5003e0078de9006e1b240168cef1fb636c40258d67026600a47008035005637e40cd85cf0361012e0168cef1fb636c424a802b0096003c6f485191bf20dcc1aa827915b100ae015804b805a33bc007804b1bd100ae0158de10c0611a402e402d8106003c6f48053005238040168c6f04fa00ac6f0804f009a1d3c3aa87811f421e3c0448195034e06846b38db1026a172c1a28e0b1c3e3d7c2fb85a508923f3424d858b09f619da027c0291c0200b40078de908d6382c70885cb1c42013c6d8404d809a382c02885cb1b6101460078de904fa014c1aa81b304a1013e3e38d32809b003c6f4827d03661bda015c00f005637a2007c0291c020134138829105160a3c6778de11bf200b4007846b1c1638442e58e211b6234cc0d08111021e1c22007c0571ace00a4700804d051637842fd829119de0a3c6fc827104460184705805502ae348400787091e2601b4708400f80523804016804f00a2003a036c0291c0201341458de10bf60a4467780611c1601540ab8d2104e2029c05882b50986041a030c0291c0201341458de104e2018438487811e261bfc05384a501620ad4083406180523804026829119de00b4138804f045d015e0148e01009a0a44677802d051e37e41458de104e2069c02b87491f420444699806103ce382a030c46b1001015e1418026809b013430f8e35016101362478e1080970a5c01bc02b1bc100a6014845f1c2d003e6d8800f1a6500be7888fd48053385c6b3802f1a6600dc7058473038233bc01481131ff237a4015827b1bc2012c78b8fed00e613e46d8819902661f1c3c38df90e120a543f186df1ba500de3008d671c2240142428d21009a37a402b84530fda001c01b8de080af12f4058404d890a00ac6f08115016100be6b3805700c601b46778de9009a12247d68e1f010600a413d802e80af359c63680571bc23ed46f48f171c1601842448fed0a22387c0a48271052e0a546778df9005200be1968e11005e401469081192035052670e84890c0209b202bcd67005637a470890051c4234847058037857a00cc0b68cef0502046402a8037051e37e4017822c806f05b4677861f0f0a1b0c36483531c3e37e40b3802f834e117c6b3402b805633bc0178e0b1c22089470e402b805e382c01581491c02385c30e8e110e9638846d88d3300ae044c01b8d208293385c0178e0b029208be69981e79c4238420a4c02f1c1611cc30e802b1ec636c43e380838d9237e202bc02f1c1609cc02b80a701620ad40418e17020f3f2470e40838986384202bc2d300a631b43a087490cba3e84129804f1c3a18442348e11078e1c84297900b0982139201bc03705a609cc0f380af00ae1d02017c2291c2e020c234802f19de11ac70086010d92093414d805d84da3872017c08308d2385c30b806104e6041c70080371c2200bc7148df900ba1d3c087cf131e4206c202ec2530e1e01741678d331b62018c3b487ee820f041c0178e10820f385c300808308d200fc7ea84f904e61fbc7148fa508be36c46fc8e1f1ace00cc099819b0291020e0838cef1c22020c70084870161020e70b810719de3844017845904e6020c08741079c2e185c0158e11020e34847e781b3859e02c47a98e1c820f00ac70b8273200a38042fd81070e0e1d043bf804f045e1bfc69982b5094a12e2083c61700c21974129870f1c3a0b3c69981050242) (ReplayFast.packedGroup 6 0xc64355840f073a008438e834b8696011c7a041138b6e191c326883702261baa2eac0710a81173e24a84928b972a946d08a8a8a772f846d08b8c8a5b2f346d08b82806f0aa401b45298dda272a292c02512c605044d045218b3e3aba0b2c83702c9094e31e80b9094501760c2805d102602f20bec41504a500860be802081270ec411a80931fc513fe2c284fe8a3f0c7c65f4519814a1fbc03181ec8a2316142c38ab689ff161c5fa44bd8b7a12f4756820f003e07ec273c6ed12f51376376885b147d12f610784bd130605e410884c38dda26ea25ec5d1003e083c10584898dda25a2239c4851d6609f423982fd091111ce2de8f6909d211cc61784bc88e7121413e8eb308e6040c69844bd890a10341f781c7097216ec1a180dd1e6e12ec141863f06490556009800702a912263768b76890b1214244827d0ab608341038a3a891312f413e8f69091112f613e8311097913061fa87ea897b09f45eb84850b1e030c65e8b891fbe0cba25dcc9d00e5121e03986e4890b09f407c827d041e1124379827d090e12141848b20890b09f425c8f69154e2f5c27480e30186347c2428d308973327406e84a906850a7664e8111053a022435086e489531a6c044449f8cd604f427b44958c9a191c02844498de61122247c3a70d0a1f7a246c59f01ca3aba244c30906222c82243c2fd06222d72242c9171ecd11ce07180e5150911a63768af481e711a43a0400581e60012234c0f30de9119e07985d488a705040a18b9c871b0e341c48ad488931bb45f24325982622b4603832488731bb459d44378dda295a21ac40d0ef110ce3768ac2885f057c43b427d84fa10bc4b2855b139a10dc21a442f84fa10bc4e7820b041210cc4e64437886e10e423189648873082c13e442f885e156c21b8e55136e09f41048964886f25dc13e84390ab610da21cc1fb139910de4bb827d03ea2592059c411016202cc3fa4435842226da219ce9f136d0b4639a87370df61d94168432d8b5a0d3a13ec27d086e268a087c3f5021d09f6219855b086a26dc219827d00ee26b418b8439065a259221cc98d086a0c1c4db4437997a10ca21ac4331d3e09f64e78433197a268c37789b714c2271c6d087271d6e273c37789b71caa25dc2d782bf1d4e09f2219c9cd086610bc4e7840d1e9627344c6843307de0bc43e4899888671bcc4db442f8dda27321e3c5a1069f126c67980eb1d090cb61fa8cbd1e561fac4d18671138e0e2460c4321827601c40c7429598a620dc141c6211f96124a13ec9ad1e7625920f4c6851e9107861fa8f69089e2b2430586d281e7078407986ed04f903ce0f080f3041608440fd81e910ea077c41a41e983c203cc10881fb03d20d0c20c80dd1f623cb43468283069e2432141c893023a071c1f783dd08ae02da13ec1e101e6082c10881fb12362234231885c81e709f40f085890b821f343cf80f284fb167c0f041e9803e216c43a41e386421afa0f0c1e903c624540f0828283c707a40f18a611281078e0f48ea710b2050c2c68433087211240f481e112a21b3421c84370529078613e81e903c224542068469128216340f18949086610e4712885903ea050c443850108a61ea213ec1e903c224542068caf03d209f447b84691282078c4a488e31b4231ec3938453110d09f60f481e1122a0fbc23489410872095460f832d11c507860f48435110e0fec0f189490b5210bc234894104fa23dc12a88e31b421c9c75b81e1087a0f1a13ec1e903c6252421a88870b5210bc13e4435885e0d0c0f481e31292169423489410b1a10e421a843709a61e843b98c6108ce3ec2217c1e903c6252421781f902b6221c2dd84191d72037c2d28439086a10dc1a1868d1ff614b2236c9ed1f9511a60f48a61122a1fac1fa8307116d117e0778eb888a7169421c8435086e1e7c3d9852702b60db406f84dc887b07e467941e38d4616dc0f486e7081a105c48a88c303d20d0c44381f903c510be0f481f91f62221a1e3c8c3082e056c0f482e7129205a447b86a5087a0c3445242838dde25420f9c5b900ba07ca079c435086e134a077c0f301de008a13ec439086a0f1a13dc0f31fe909862dd808484a30de45564231857a0cca111c39d04a107a60f48549044608c474f894c83d308c413d85a9085e09840f4816110b907a6111823104f610bc2d4826102d207a447d426184fa16341118433087210d429387b50e9a098427f427b8462088c141822304fa10d421b867f04f63f92141c88d05062392224c7a90a0108c6366827d086a10dc2c685ab04621e84269442f9d3e088a141c68d069d09ee0ad80df0681088e13d82230ab6211a111c27b0a92243413e858d028610cc2ab8901087214043d4842f12361ebc3ca819509f23e74141881b00ee32f411684e111d6233c0a9822306fe35ea217c439086e1b342d3877684fb09ec217855104f90d3e21c8435086e16942698ff70a4909f613e8e9f128909f62ad84490a92154449d885104fa395443f427d8b4e101413e834e889309ec217c551120d0d56202834f83ea15620f1c40103c50cee24f8050852b16ac3bb427b8ab60d3c1aa86ef04f60cec2a882948677164c270816b06750a5614a892c878f05a440883639e62149a1aac34f04f62134270859302d61bbc42e434f8ab60c4440286ef105e01dc40b834f100e10e421a84370832))))) (q (q (q (ReplayFast.packedGroup 6 0xfc43428493193a191c02045cd89de31dc0e881430b9911c615784708b9f20fc1ce863b1e0e3002111c6850445173628083c30b99129e2538500811b1f3c394877b011a2a5a218cf3b1759061607b8c9503d503863e7861d0b9d0176379805d01c219ac7f084ec81c303840c2843110b616e63798f768863061402e80e10b7210ec012801f04ce1bb42ee896884cf1bb450541858b7a099c0c2802500ba13a47f086770b7a03642188d1f018a1932320cefb00ae0fd4770849c84cf017407085b9087600942de84e9003e298406c867f042a190410a85870dda099a33fc5b704161f122f3c7290bcd19060628d1e84cf19041338b36830b03842dc843b00b906063128c81030206141fa8ee10481038602e8fe101c2017437686f31b9e28fa33cc0d9197519de37686f3164919ae6e7805c8cbf1bcc261464d818e262437889908b6f1bb44c842a184b20a82238c40f1eb90b863768bb085970e64654423f9f92194415882e081430e9c12c80a11c9505962228efe81c3193402e8acf1fc20384089c6f308e1038602e80e10de63f842d185870dda3f1c30f40e18de63f842d185870b8213042d187cd0f9e3adc3948f3b0dda14ec3db8bb0805b105c2db8fb70ca6038437386ad0caa0aa41fa8113092a00b41654113882e2f1400084170552044c7df872f019e08fc0b2464d80ba102400f8caf0c9a1bb4335464d83fe168c2048caf003e161c15f86ed0cf20ff42208b80868f07fc1a3461d8f9a1f3c75b87291e761dec2e48b008b9f1ca425e454182be0ff433b44f38f9a1f3c75b87291e76197a25ec77b0b9229aa216c77b0b922c32046c7cd0f9e3adc3948f3b0ef62e0202ec05d003e1bb4216808d04162932216c08d00ba082c216902101be1bb42cf8eaf0f421ca4449854508ae28a45298753141510b610586ed074307ec4f4408d80ba007c04642dd8f4a1742046c08d05ba1bb45b642dd811a01743768a1d14c22dcc2c38267018e2bfc22b82dd15110d1e2d1873285bb168c2e084410f9a2d2c75b82dd068d023602e842d0b060234216805d14c21bb427f426784ce07442b283a0885b12f427986ed00ba29342a08abd201a115c4498f71177e10b4598454187de100443b815f1c722efa279c05d003e1bb402e832d0d3219fc27988930c9913ce610856d0ade0ebc279868514c20fbc2e78caf0d4e0f44365834b0c3a150234cc9e90d0f0bc422b8a0a8cff3954335c66b152d19e62d188770882057c5c046778286237a216cb9b085a2bb2335c59f088117be2f784a2848f0f44123424180ae125416482c7055a204c12080508cbf172458c465d8b9229e2326c2f114f1190606180c7132117be32083dc897b007c02e41b7840617ba0c1c1b7030511ce18884bc84bb0f9c12e41e9875e07a2058c4110161064e1dd8192828b0ffc0a24435804a11ca0f1c69f03c50fae1f584348c570aa415d4399881e0e62083c40f020d005664e8014828b058c0a24629832a1d622e8c589206d146e0fa851a822b07d47d5405d8de6045402e85d116b2284453e8587047a1ac45a683fd085d045637981148bcf1f3c1e3c59f0b8104562f384ed0ba204542f383c7065a2f6a30fc5c91649179e08a84010ba2017430f86b105ce0f243f58e270bce10bc5d445e78d4616dc213411580ba0454238c6ed1555045602e8aa30ba2187c2c3811508e22a2a08ac2e707921fac55281430fe61a8c2db85870d0a13cc2498c210ade0bc45368c9d0b3e3d4c08a85c10d9615043e883790bcd187e4ee8a370c3e0f1c51f461f8b6e2774351842685570aac15684a289bb0c6c067815089a717243bd8b0280bb1bcc02e44598b9227e202ec05d0dda216c5ed405d90b6017411ec6ed16c1017642d805d05e21bb4592405d90b6041426e85d100b908ce3768be080bb216c1fa87eb0b3e161c2e086870f9a1f3c394879900ba1bb429d405d8b0e13cc3428c210b9e15bc2b88eff076e00c405f86a70f3e126c2cf82b50b0e16e42de852109a6037c22c85410a9a0604272805d195a3a84751823d0eee198c04a84fb046518460a18b868ba308442e845ed80ae3b3a2e8c20b1eee216c56744ed8dda2f6a25ec2fd06122be20f9c309163900962f68eb3004901ee55a81f2804b18442f680250ba201ec25e8f6909d900960128a610bd900962f6801f00f60fb425e85bd1ed213a427685290816224c012842b0326357230ace4f012907ce63889bd03e51756391853f0e9a1f447d785c089db175437684ec8c23007c2f645d58dda2672276c97b065a27121a3cf3b16a901fe131807e84cf16247e841f398e230ac0f9407f8d660dca03ec3471d9d01ee2f68eb30bda02b42a7854d0bda3dc42a28f69003e0fb41d183af0c921b1c0c986110d9215bc2b686d300f618ac2ea826680f716f427680ab00fa1f4c1608d0700f601fc520816718fd01f60558d070dda17cc03e8ae88c231a7435386bb092a1b4a305c1a1198d17ee2ed85e30c6517de11a8c011d9d17be2d185ef065517ce37689f684bb0c5c0a0825c8bdb17b47b484bd0de626cc37689bb10b63f844b9832d1325109e24d80eb084d17b67b484c10b7a13a43798e270bda1bb45f08db30b3e3f442a78a3e8bdb12f442d8fe10bbd179e29f86288bbf040c2ef45e597562ea42228ba68bbf34c407180e514f90d2e342834a8043) (q (ReplayFast.packedGroup 6 0x32f42a484c10ce2287c51d8a39093613bc3e087ad08f505962c783f513ba01547ce83451456138c50882a701d6126c2d687d709b228ec3d085430f32059451c441d883a07e433f441d87ea0d1417d81f913ad0cd609d841d066a16542da85f10b8d18861068968866b1c34359870d066a27fc3108a3f0d9a32f42a48551143e28ec51c85a70d4d0cd63868621197a15442ab86ef0cd60cd450587bb14511076016841d146e07e44f0441d805a183c09d802d0d761b3435f89ff13ba16bc65e8549143e28ec353841c8d7f1bbc35dc6bf13aa27a47ce86bb09c60fcc15389d90b1e031c3dd84ad13c61e5c2a1879f0d52279235fc1f913fe28fc7ce86bb09c60fcc1538a1f0b1e031c3dd84ad14721e5c2a1879f0d5228ea35dc3450c411ace51b862106791abe17d86ad85e227fa310c5b30d5a0f2469a86e70c421ae47e58f388d5b165436b86d513da1ae47e582168d53169424d88b88d4f1d4c2778546827704ec3518eb30276286c05683b905ee27d2351c6a31b9e04ea351ca090bf30bc450d413b947a32dc2fc802d07ea1f6c0e385bb08323ec4628836b068604ec60984ba8d1708143ed45f9947a0c1c50445cd881e09641d3806109e915067778fdc852b17e439040a391f23682016c0a3149600b41f782950f92286a14ace55065a279a134c0dd0686071c14a402d814600b407c8966805b028c51e802d0dde296410282fb143500b60518a3d1496279c1348a09098229441968a1b0dde296420b802d053a010452a856d144e158463d8a3084d3028c2198a4a8147028c1348eb31fce3a7c05681050d8a385222cc5950c9109a630d8fe70c0a194431b89ed197a29846e7815304d2288c52381471ac509a665e8a6102a60fbc7b88e3904d211644fc89fb140a15040a38d5481471734051868b13fe0bc4508468b81461a2c50182ed14291a2e051868b05f627e234ec6ef14151a2e051845985e21a2c22c40a3814628dc21989fe81471a6465e870d0dde0c1c4ea89fb141601dc7f0841713fa281c05184788867163c2194699860e0c444ab468b8e5a163c063896e8b9b32f479586830b9a19c45238a371446247c5178077067b1bbc5264043867a010a2fcc89f0bf119fe37789e88a3f0aa4207851e8b9b17342ab83f50fd6165436b86d50c0a113c36183350cd611146fe466b94721bbc52946699472051c50f4335866a28d22fcc6231dfa0b8a2e6c3f50b2a1b543388117068a015465e87eb0b9a17e419689dd13c6247c4ed465d865a27722fcc32d13b117365088a0f141a247c50b454193fa093c4f544338b92031c7ef441d8aa228e2128c20b08ba023402e8251097a150420e841906861a3437985891752058c2198b851e8601045ea8b1d0f56328c437441d84a21bcc046858900ba12f422e854109a62ea420e8aa28a8315842cd82550de611045c244bd8de62f5a219c77b0e5614fc2cb80b71751094622e840d011a01740708a610b1215ac2a0859d10920fac2698433097a165c54783fd04a2237a2a0cab90b4609442a0456b912215aa2a0cab9177615045f8443188621702219cb7d15b60e2c219459786fe10ca27fc59d088110ce219877a82b317e40ac44d382c6058454e44bd8282050c5cb445d811a1bb422e86f317b5117610586ed011a01745fc82bf177e117455e8a6117ea058c25c8893173512e61f3837f1fdd117653084ff02c610761fe887687ef165c3458ca887e33f14437428393560304589408d8de6023205bc3890839023605b805d011a082c2c383f70b3a17043e687cf0e521d3426985c90b9a3d0c58f408d816e023402e86ed04160fc208ec4b9083203741a18fb1050606f408e8c1287e30fd42c383f1083211742ce85c108821f343e787290e9a173425e445d808211721f8c587200e11242e087eb0f9a1f3c1f88be0886315a43e6442d8e4e1ecc3d540b780ba02dc070808c878303741a186210b760fbc20581c7185e010425d84b91f960ab46098fb30cd222b2070c457003902de105805d011a02dc3768587112603842ce85c10f9e1ca421640e18f8a10e205bc457011b023402e80e1159e0f0405b85a30b0e0fdc0b085c110ee1f3c1fe8729161e095426943f78f8a2c821e0c08d01c22b3c2c3805d07822a9c2ce85c109821f343e783f115490f062c3805d0b4610c40b085c1088221dc3e783f707821ca463b84bd808213045c344318b46170422087cd17123adc12a843081c3082c02e8f8501c202de2c3865d0b3a17043e687cf0e521d3425e85c90b9a02da32ec7c514e903867c2840d0ad632bc2d1858701c217022b5c3ef0ac2307c7c6856d0d02022c70d44f39f8e1722046c05d1ef602342c386ed041617043e787290c3e19741f78e3909e5023602e808c88670504499408d9ef6161c219808d02262984376820b157e17043e687cf07e31ca43a685cc811b161c0ff81610b8221dc3e687cf078210141fe8eb70e5215ac5d8808d19660fc22b5c3f50fd6224463b8be088673dec224820b112217043e68eb70c9a15ac219464d8dda2f1a046c1ff10ee1014046445d8b3e117231dc16302c22a6230ec1630d263b122eec7671d8911ce123849288bb11045c4408d841602342e043f19e7625fc2ac436588e6117205bcf4314e500762dd841918a23ec479681c707de007455680b706c903862c380e08083) (ReplayFast.packedGroup 6 0x21bc5ec8bdf0d060bc45af86dd0fd63c4456b868d07961914278806d06f206b2118c13f04620aec5918a77141210347a18b350286095458b82cd05ce2ce2166c15f07fa16a446f838510922b2a15dc2bb081a32bc11842bb827e0bc45af843304862f62118c13f0462166415d8b2314ee282458580851e32166c33882cd162e0bcc79d42cd87de3bcc56582f704862bf215dc231027e0aec206824305990bce39a875f04b90b3642482cb8606093215dc2f104862d7a118c13f0d4608c45918b2f14ee2c2c2d6858f0ef61c9c75b8f3b0ad62c5a118c6a305960aec166843304620dfc5de423182820fa42198bbd0b5a0c5c79d87350e521d7c11881ce859b15d455d42cb88662e6215dc13f0ad607562198bd8837b0d0c06e869b037a155461c413f860e075418382bb027e090c59742bb860e150a0b6c0f704b20aec166816d05623ba211fc141045608fc6ab42c98c960e7416441298ba621e4267409f813e137c09442c98d0a0c6403082ca849b0bc45684243882e3c4412180a707960934044864300a1093633d87248487178432a8486847f090c6ea423985e22d2209fc41b094a005409f858f03aa08241f18239185e216c1a18b1716721a341fc838302c609345858f431fde2cd211cc209032a29dc1fd8239162e057c17d8afd1fc206346d68dab1f9236ba11cc2550d622c2c08a8b3883ab1bbc59e41858ace013e75b804e827f106c2528015041210ca050c3d107ae0c74172407d89361b342c784ef0ee61e8426c4015802a2f6403e8abb1d6a04741838b2e80fb00545ec8eb503b200545ec802d0142021c1f1829d09822dac5f9858d087a1cd43948da103aa074c1798b99017e04fc03e8aea81430054597830717b1024e1548184802b005436d802d063e024c05082290ac22aa42608bdf0b5e08e45d7858f18c616bc24d85ea8473163c366800d01be126c75784c10f422f7c2f6877284532b9417b8b5e83c7163c3a6814f894e1dca050cb2301370c0c5724093863e005436d802d0142053c04d8561175e2aa40498b8b0a9e2f8c2608bdf03af34744f887fb01be1ca432d83b0829f0c7c01680150142163c0a78aa9093616ac1d28baf0aaa2f7c2f58c62829f0c7c00a8b5f080600b405085af029e2ebc2328c62829f13045ef809d077a08e42c783f504e224441a9848f0a9e097c5c58be302220f9c0a384ef0ade078c24a80510da618d41568671058a0b2411480bf03ae1c9c39587f70ec21eb436e83390a0a1a3c3488393088e1dbc23340a18c562d7c09d80a1175e053c3fd8d1d18c5053e3cc814e81432c8c04e840f014209648128bd10c5e08fc56b849317be1eec5c5462b85e22c8a2f5c6cd09de1dd468e43a584be3afc2b68110863f1bbc00a40938d0a024c18f90390032052a11cc62f04720a920a7c55d17a215541d24015805a053c2f58be7002a2ebc24d811d155216b414e8b5f0c5613643d3873d18d2318a315c0df01d63cb455445ed89de318a2f5cbe70976105c591813b0b1e0fa4256879d0e62075c09f85eb1716308434283b50926262c2b6834d0c1219fa2f5c71305ad12ee591841385e22d7a1d2cc1517bd06160f58017082a03dc0b88175030a015c1d8409b84b21e3431583a5013505e621285ea829f053c016817906d217b41fa81f908262f243f584ba8827000420984588bdb2b142b0c1eb082a03dc0b881750c81104e006851f074a096404dc0f501e2026c011436985f62de20bcc179053b105c14e431f855217b20bcc02d002a047417d8a8703f2153c330411d87ea071c08e401587ea104c1d486a5183e3e347c7867b0dae191c1b4801506de0dcc18f855d0372015c272812e829f00b40bc8307167a081453b814f0ac10ec604e812682f305e45bc82f1167905e61d881790a870bec57e41798b1e3cb406f8179018e12b43cb879f05e22dd42d28eae8763150c53b814f0761150e21981f9029b0bc4543414b8296053401144bb97fa150c2a78bfe853b0a742b68fb70dce194c25d466189820cb45ba8b5316e2204463d873516921ca402083b50cc20f4409f8ef08bdb024c2f645619fc215822bac43314ed15862b0823508662ce458b88110e721c0c2ba467f81123eda2bac6a90aba2caa2b0c43307630cb457e42358ac21a947c683a90aea15b432a865303c601443408a5b0da101f611a83b100f919be18682fb15a119ae58b861b85e22d4a2a1c81118f61cd45d287290d0a198409f903908b30c3457b43ed8ade191c24a86cf097619ba09dc0c7164500b609d8549005905962228e7c805b059409d802d07da1164056402d8a86059409d802d1caa3dc42ab86db054e19ac524845b1b9e186c08289ed1c6a1c84748466b87de373c5308e39197a19ac50389d513f211944fe466b85e228343dd8a168a8705942a18f850c433acc7b88a1d05ee27da2a1c16502763a7c1d5ca0b1b9e0bc450e433d8e0214aa19ac1f913a9059609d802d066a05941d58a370a860cf21d5c3ab027600b419a81650b1e150c51f86cd09363cac65e84c10ce2152450f8a39147613bc20e87a908f50eae016813b0cd60eac37786208cd70cd409d802d02ca19ac0b2870d020a1bbc21185511e5632f452986c702a628a40a38d828cd704ec2a1c419021d10762d28fc282cb183c20e8a3713ba16541fa858f02ca28fc36685af0daa))) (q (q (ReplayFast.packedGroup 6 0xfd40ec80fd0fd6054c0a0804d009e1fcc33886d31ea6357a07ec2fb1d75013e08c8b5301fa16b4027875c82330e241f080ff062e03f40af875d030a077207fc32d1779020600a801d07ea0204366811901fe2e2c5ec8aa9082205042c7900d0b562f8c24d84c117be01f467c80df0ce23c7c75c4119802a06540ec80ff16be2f64083c7db065903fe3778081810203fc5f38c2f155103fe1b48c2f01470bec5434081802a00741fa808117ce2d7c5c58bd90fd61ac460f840117be2f8c2d686710b160584075857f11aa0792040c015003a0fd40fe80a30fd61ac40408e370e6a1ca41f18c7705f62dc2051cb79065a2fea040c5ad16ea0d3c5fb4015803a3da40168ea7002901ee2d3861c80db169c0a2869302c61772026c66d031a351200ec01d1d4e013200ec01d009a01b41d783ef195e1a14239402183ea2a7a00ec04d1b9e0134010808114122c2c07f801d0282041459e82bf162e0c5c1bf813716723dc458b840b15fa2b2c03d824f1c92064c6bc4081809a028c20580810b320fbc0d540a3809a00847b882f30606028a053c0a7144d03460fa8a86810301346e78080814f07d454a40a383ea299a040c04d07de1f0c040814d14ed020601081f50d4501b67b8804d80da0344026406d809a065400a813f171606b40c881ad027e01340ca8015004201b45f3808115522c8c05183030e89028e2aa8b8b175e2f7c0eb8c628103028c3a2855518c62f7c2c68aa917ce16bc366859909de029c06f80f101ea02040ad811902e6099401187350e721dcc381849911fa2f4426f844d0995029e5918b8b014614741158f11048a020408c817b013e3c345e8845b1c5e09b471640819e220ea42cc808100c2190c31b809b8d721b42040c40f06e60dc413183cb014d01b60d6804d032a090c00a404d827e013404d8be701022ebc1ff806d171606b421d838703d6166c5f1815b0d261b743fe87011d8a041a036c13f01022ebc04d8be7009a28f41bf831700da06b2040c04d01020fcc41f81ad08760ac42b68ef505920fcc32886890b9d020609f809b009a40345f1827b147a2c8c5c5813b17b216640a081ad087607ac2bb817f01f605b457281290456073c2a9853917a2116c04080951ada20ec67841cf8abe137c04a41ad827e12ea09dcb2317160f9451e849b027605042c784b6813704fc02682050975013609f8a3d204600860268021027e3954591404d80420134449809a81a30654068409b809a323c09f81d4809b008404d84630042026c0ca813f002a2e2c026819181ee08141c3843b03d6005c5f38be30b36056c0ba8171175e1a4c07d831707fe1b741d887fd07023baa04dc02101360fbc20581910b3206ae324842a8323008404d86a314c2373c00e81050472054c0a08d62803b007c00e409b804204fc51e8b8b009a03dc20a843317b2090c5f3809b175e0dfc18b813717c632040ad854509722f7a04dc13f147a2e2c010804d08662f640a0824302da2b94115809b0b3210ec0f5827b0aee05fc1b380fb0252354c7c4803b06ad026e09f8b8b004201342198bd9048605b45728a3d071608fa036c387026e2f8a026c13f0825008609f8021009a2c8c1f7806d075a1a142498caf0a1a091a036c13f009a2c8c1f78021161638e471283bb0a1a373c58b840d020a2b2c1be8df4809b01b40108195009a29fc068404d804201b40ca813f0136034465783d100990346647801481371434209406d804204fc0368aa9152a0fbc1dd8f711b9e0e3c5568a67020a08ac6ee406d804201b4753813f013604fc0ca80151716028c5d782d718f6318a051c09d077a166412c902504be0a6c31785d30496034405186430c6e18f426740a38b9a0142036c021027e104c1f783bb1c723dc41c782390c3609341be8ee2804304fc1188021164629dc5048b3d07de01b453083af166a028c58b8c2d0e6a1ca40e88f61141204fc59180a3162e057c2498c210b3227b45978a61166a050c34283af167a16bc36683ef15fa196417b8acb109207a41e890150696078c6de84fb1ba1028e1d7840706320aea036cb3d141204fc5918b0b00da102415f8849162e06ac565406d961604fc5918afd14c2028c59a40218042373c0a68021035a32cc0d68231032200841658a6118421664036866b185a1cd439481ce8597323c01641ad832200841f7823105961024166831f14c221242148379035a166436a867106de2dfc5cf83f118590dbe1818adf11de2bc20d6c30303590c7e204884905e70c0c4fa42cd87de29645e48ba506fe0c5c166859914c22ff460e86d4859b10cc5fd42cb8322008411882cd07720b2a166c5f914c2054c11c81050282360c1bf861a85770fbc42488bc839f21bc2e48bf2835b10cc5754191857e0082036c2f116f10086118813f147a2aa45f3806d00422ebc61687350e5221bc083cf4317bd008603683f3027e08c45f38aa9147a0c64209810717c61aac1ce868507320fdc010410787e6218c39a8729020e17240538bd880db04fc1188be7155228f45c583e500da2ebc61687350e5205040c882bd039d01b609f8b8b04622f9c51e806d02821aac209843317b23c440d68ae5048a08ac6a9854502a506b62cc840f074e09641b783cb0daa029c316860c80db2e2c55485af080a28f45f1816110c61cd439b873b0e5214fc3ff81410b92) (ReplayFast.packedGroup 6 0x3adc3948cf303f907763e687cf1d6e1ca440881dc849b01bc093424b84623de2123c58511e109162ce82450f721c0c29084db08b62f2a122c59d0a561eac22d8bcc8483323c040423d83f608f211fca1905e2281a108c211143d08f6065804f13b101ce1da807281ab042406a41ff8b0a170205bc209016d04660ff81188473163462c42378bb6173201bc1c7006d032e19380ca81ff0c9c07f4231832a1172114c19504a1087608485de83cf16142ea41598906079a079c48306f500ce0198158806b158c23d4027806a08740798026844726d40608b1e83fb02346d08b5a83d329b41788a7c828b051458f8da1160505162e4814517aa051c5c241e58e2606f20f1c21103f62a2a0d6c1fb035907765878ba882ef05dc6a141d781ba219c31b8ad683ab2d6406383b683a72f6c06384ac839f084455541bd84222a920d6c211154d052e1da83f30296088a0c9c0c3018229c20a5c31918ba064c0a541ab9cc2148c7364193839611c20c8c61f17b5035606182828083064c0c8832701aa3acc2dc84170081064e19380d50322064c14e845c83273da40c8c32701aa32cc64780f184a21bcc51b87c513fd03363778a32817b0abc07884a1019a02f20c2c4c90cad04661fe811881fb03f42e8418180ba32cc07b8415009a0db406e8c2f0686262c04483771e82124c304864e82fb0c340bdc30313fd05ce2518cb482db1b0c1a6414d8336182a0a2c3e90b12074a065c04f01aa2b3c0fd83eb01963de206acd1101a904fe3768a328277176c2eb86b481ab03fc2ce804f01aa16e412a85890b821f3475b86f313ba204451540d582760354128413b811a323c12886f30d5904a60fd820b13c903fe09480ff009e04ec0fd808d009e03fc0948f4502760cb464780cb149104ee37683eb158504a60948f4501fd04de37689c48253323c02e41198b0a10ba083c12b1d2a04ba07fc08d009e1bcc07f8aa7191e12f40fd832c81ff323c2a7805c81330bec1788a6c811b026404686f3167e0eec3768aad16950266046804f01fe3a9c04c40ff811a3a9c04680ff076a01cc379823c80e71a146108041092632742b683d10c8e0fb403986cb0c321b8a07fc08d009e03fc37983f30d0a1b542cc8af916b21bb42e48b610e4e09542a78eb705f103fe3798a7c813307ec1088a7c811b023407f8a0d009e29ec5308b450dda2d2c00f8b4709de05842c281ff0b46170443b87cd0f9e0f1475b87b30ee602643c440ff811a1bcc59f408d811a032c1d786ed155a2872065cc8f04a102363798c8f019501ee291800e809f1bcc03d808d01fe118c027823c81ff118c59f408d80f61bcc0838a0d011a01ec3798107167e098407f4107991e224c065408d811a2d0a07fc6ed169503f63d28ff0819728440468b5880f71bcc03d80fd0196118c178811d160501862dd81c700c1032e07e80cb01fe017407040ff81fa0984065c0fd00f61bcc07f8a1f10b630bc60180cb17122dec1a183df170e058c346842d104103fe50f808d170903f607e807b08ae1bb41788b0c81fb01ec379808081a3071c43382ad0649033e3768a28814f322c7ee40818dda2e3203dc04f0de601ec76d80808133134444140818dda16242a78be5200e323c2aa8bdb17c213bc05387970f521f342e080810131029e3cf86a9013315745e94081888a30540e6850080f7224c6108599009901c624d900080c316640de4057812e04ba027c3f308321a1402086d301ba300c236404d84a216e2021cc0706d900860358f1d0131007609a8f5a802b00747b4801d07ea008400a81c7009a0aa421f80f7082a00dc4ad849d05be2f1406780570c4a096c038849502fa010c2b68f56809b005400e84570099011e03d83911a39005600a8d11004100560238021002a065400e804d05523d0c0278c270d0a0182027c01d0042013402382a9009e3d0c00a81950d0a018477c81950fb611540408baf17be2f9c0af81430b5e237a040c6ef08b1018676783b32072137438d404f853a0072026c04d004200540ca801d0d0a0ecc81c871b0bee0c6c0678612808f008400e87b700420c6400a8195003a0fd42478685073a088c0238c110982124c1a581510c8e004c03086cb20620dca026c66f045100860268dcf003a013400a8457032a29840a9802117322d2454a80a70659008615f802114c206540a08c97020a02040278a8701a22dc46f18c2c809f0dfc1f380fd03ea013a07ecd8305ee0ee4533404f87fe0c5c1bf86cd02be0b4461640218042013a040cb7917f61d8c1968ac4809f2d4c07f8a9e809b005400e804d0552013c5c58bd90b1e0a745f38081001a2ebc1bf831701fa10fc20a82df026e06045f140fd832a2aa43ed8959185902060ca80df01ee2aa43ed8959101d013e026801d053a3b0400a801d009a0a7402782a9032a02040e3843f01ee105401b82df03020c840f54081997206543ed84c10dde2b145fe815f0971013e00e82a9002a06541fa800d081e03dc07880f50fb6000428f8f2500ae008c12082c3007a098c11b8ee50c320b6c7aa404d809a2e2c0408baf062e00541bf8bd916be065400e8141009e2f9c09b8be3020a03f4260815281fb36642a684e4809f00540ca801d023a041c554404d809a013a051c2ab0b01013e17d8b48809b0054104801d009a028c08e80fc809b00540408195003a)) (q (ReplayFast.packedGroup 6 0x3fe02186ed17e900d653083ef00863da42cc86d50ce200d407e86310a9e10e207ec0430dda2cda01ac3ef0b321b543388a6101320bbc7f8872b0e521eb43e780f1006a07fa078c0430dda2dca04cc043002e118c27381fb0086005c2318f730776026463a80ff01fa005c1f78a6101ee166436a867101e1026600b804308c6139c53080f70b12026407f8087810e10d207fc043002e16da04cc0170086118c7b9809901fb04fc09b40f78086005c294409987de166436a8671002e298404c80f18c62153c13e40e181862c7206ac587076e1e6c1e3409b8b3a168452b40618b3a03f2021c0170b7a325c03080431fc20a7412184850616260c27480d906863ec4796868d02b6037c04d8f510235026e00b86f3131226cc2b480c70f2e0eda021c0610136086464b80170616260c42d81d700860914242409b8de6018464b832701360fd400b86970616260c1a1841910ce3ec434d81771825026e00b8989002e0bc44c940618de6325c030829d002e090c04285bd09d2036404d83430d7a07cc0618d268137325c030829d002e090c7f08485010a16f427480d91a3e03c411a85550326035463d8222810b005c3798989086626ca030c6f3192e0c9c04d8017019630bc20c80dd068616ec0e3886703ae18fc021808507ea32fc0fb88ac80870374433863d185e216c20c85bb0b32088406e88670c7a0d0c3508fcb03ae216c2dd81c70b32018436885170085032e00b85bd043a13a404fcf6906c9026e64b80171326167c04d897303ae162412489b481370cb417889b31ed2262204cc2f1132d024e032818a810f16747e38328810b16242cf85c10f9e1ca40a24017810e005c056405d8dda294a00bc08707de005c04c81cf00b9005e0428087002e0fbc53080930132010404d84370462166422986d5064619c4395876104ba19347b48ef3087211a41f2822b07160ce204dc6ed1745024e0438017010a024c753812881333a9c04340939b9e0fbc22b840b08c610ac0e78231047d02160438017003e103404c8093109203841218c8f010a3da42cd809b16120bc4046409b8136110450c409b8252298415f809b05d6281c5998a750e662c5204dc9f315de29943998adc8133021c206801f002e024c530884901c208a452789f3025227940208a251b421c9c75b8303140e0a746798a188127077c043c6f3010d02263e28676810f0224043824101260132044c0870112005c7f080ff05ce0f243f58b8710b62a2c3588b7b0232153c50f40878132021c04985b90b12179c1914099810e024c10585b8810f0c9c04485bd1fc21ac442d82e707921fac049805d0fb6166436a86710b12096c7b587270e563adc3b0809919e6021a04cc9dd04ba2a62049c54f01131bcc00b84490112090c7b4809316b9022600b8449097a02245ae829d040a2c840d6843281130224049c2f11641022608e8aa7035a0cb2043ca11169a0d1c5ad4017810e373c04480870b3a1bcc3768589002e09045c6804d1842052c2b682e1013217043e687cf1d6e1ca4408819101262aaa04cc43b0131005e044859d01361554044859d002e026e22085b8802f022437986ed04660c9c0ea8089028e0f9c043809903d6005c04980f702b605d40b882e10cee0c5c04d80fb0762027c5738bd306fa08ac22d83331dce220a04dc58909da074c1cb8752811302246e780868113026c04380cb0112090c14e8f430452084407840cb8de6026c04385bd0112090c14e822901e2287c0c087da81131bcc2c4809b010e16741028243053a08d404480cb154610cc5364089853a090c20b85bd03c63084249868513160ed42b68fb70dce02247e486070c120d342ae8537037e0a9c2728e7a827f1624279409b810e373c04d80870b7a090c14e868b01e1026e7538087040a16242ce86f3048608d414e809b03f6032e0ee85c0813716245518a6d0866031c256879d0e6215540f2408783c2026c065808707de298409f808d009e07a43768a2917422a5c1148143080216641b08246827f021c1f78e39010e29840f086ed07de04fc114820b02ca16640fe8bc2827f021c04d81e10dda298409f8a53047a0e8463d89e8847b1a1c50e41fd86c218c20b2c20b02c907a6105823c83c3325c04341cf8b3219220b2c58904a1026e75380878b3a021c06586f30dda026c51f84411719026e04381650de6032c04d81e1039e3da4114865d146d07862ce8a11088202320e7c6af09fe0bc4581409b810e059408e83430d4203740788fcb0b32026a0b2c0870b7a1f6c379820b0b72284408e86ae810f1bcc04386ed039e2d840b28113065a0bc42768f690ced07562c4859d1f8e14ea0e7c087039e15542c481d50b1216740fe85c083ab16742e087cf0e52172c03981e8839f16241a18f2d1f621a3406f815b049d06f61e58f80810f1bcc043409983f6073a043c1fb0b7e16f40b2811314fa02640398f690982078c04381bd028e075427786a9088a0a2c3d041d58aba0a9a0b2c51d0dda05945b083431e5a3ec408e868d01be056c0b88af90ad201843cb81d482cb1bb412f8f69023a13042768233098216f4082855d1ed22f4c0f084e502c9097e12f82f10ced097e28e8fb10aaa05c403082459f62056c79680df06861a342ae824484b719a412cc1410c21095619e87a284a3058c2cb424f8b3a10c20fec7cd0f9e) (ReplayFast.packedGroup 6 0x7e2c782bf003e03dc04d8c2d0e6a1ca43bd8d11018d067606583fd07f603dc15f80e4829f163c3a6872918ee050c27783c3029d066606c8d1483273ec40358f2c81f702ec1ee40bd8cfa097202bc0bd0f2203ec02b8022823304642698bba832306340b382a7176a35120c2c19d19a506062ca801482ef39bc13f8e3a81830ad4060874282eb08244da41719cb239842358cfa82cb192c117415987ea19220a5c1f504122a8a0a3c07d054d051623f8eb0827f36dc0cb8d80803b144c00e413787920f4a094c39b1f3d04766d6811d19d503e635b80f8823b06646b0411989a6057c55c40a387b6028a015cf3d08a23af401540898ae23c5203ec07d008e00540278089002d01f600a804700ee065400a80471e5a16d420c885b121e1ba412985950441011e00a806105f6005472a8bd3008e104480687f5179e037c2d381131796154403e8bcc8227243c00a4047802a39545e98ba7009e28d40888bcf008e3c22088c5490029018672a811100c21c342a88b730dde2d6a088c5511f62056c79680df0a9201843868b6f0b4a02245b4849b022604441a184d50d1a0952036c11b002d0186036811900c2152438686ef16ed0466030806d0ab61c347d8815b10b6286403b8b5107060f8c1048fee811313843f3406189de01b4030808902321bbc271855b094a005c3868b67088a0a3a08cc06d09de169403080890ab6129400b820904ee31942a3406180da3e7479680df0b4a156c270801700c23abc08c87a080c3156c270801709c63ec40ad870d16c601843da81198e5209da044c70d0112243c5b640898dde01b638685b500da104480681ef0fea2d7406f807716c20414366811916b213842ab8b570a72022208cc4ef0b4a162c24d85351d5d01b62ad870d14222d340368fb116c2011c08c411b8b2613847ca406d997a1c345a6855b142213e459f837f00da2d8479685951f3a243c1a184e308c2056409186c10d7a1c2c5ab406d8ab61c345088b4d167e01b408cc54916b9044e38685570aa22d92088c45b16dd040e2da85950b8e152436383a70c923ce41e481f1044202e42598fe881ff1d6c07f880319ad03fe0d38f4d1a8903f6782818481f330ec61e8c090332312a047c0410dde026a016c08f013a09aa00bc017005903de00b89ae81e3005c4cd40e5802e26e2070c0171385035600b8bb681a3005c4e440cf802e086a065c01712f1032600b8bd0818f005c4d240c5802e263a050c01712cd026e00b89d08133005c5f7408d802e26fa044c45b1d15021e78a84ca810b07d40e8407380e60202041c5950221020620b847880e712a47dc407187923ea2030c5a509de239a02ec60310d1005600b8014809f005c2ad8014809b12fc80b40439b9a34fc0ed8e148083005c07c4035802e03e44dc4025883230bc1fa829d06861a6c2dd80d0802f1bcc01a8041004a010c089804f082a02041208685092601341da8017193a00dc1548bc518160c7404182e4802f00940218035048213b400b820f0111005e0218025002e130a021c6f3004a010c02e8061191e01c414e8b1d01c2083c06a40718086009401a8017009e0c2c065406180ba0104012803515162c0c14e804e80bb0c24021c041004a005c2de805d12e616246478f4304d2216c4d989b513120364242859f09d2031c611807080831bcc01a80610086009404085bd1842160c043824109da030c00b820300820ed4249868507e613a43e28d1f0cee324c64e82c101420d22030c043004a005c32f40438de6010c00b80850406010403080250b7a01cc06c84e91a3e03040704087836e0232021c6f3004a00d4042820300c207640658b85053a2c0c0628042810b01840ec8025002e0174185804100e60212030cc8f03b20094121805d04061bcc065405d804a00d400b86f3133d010e00b85bd04060ad433c4025804a010c02e8c8f1d4e224c125405d804a07ec753804080870fac012c03500ba01847b48025010e08c423180ce804b00d402180611ed2005c012805d0b7a298414e83c10a220234081859f09d22a445498a8f01ca126c24684ef186614d2030c06100ba021c01a83ef0f92013a043c0350dda2a5a030c04300ba00d400f8099048608a4043846313f601845124099803e010c02e8035009e021e5358061152501766e78a61008600d40468c970dda2e842c281b680870fbc01a80170dda34bc4d34035802e010c01a805d0cee009426084490b3a1bcc37682331376083c16e8da080bb1bb437980350086005c4dd820f0b12179c7f840359ee2032453083ef0086021c01a8231042a05047b4859901fa1b5433881e7035e1bb45664035819200d40218017041e162402e8da10e521f3c04c80250136170204cc04304cd0176530803500860172043c0c901e208541f7804301e208c42cc86d50ce229840a080c9064e00d40a98099010e3fc439487b10f9e158c2e8409987de0262078c0c9006a0c0402185f2819329841f7803500860c9c00b80f70b12149406482310646166439586d50f5a19c428185630881032602180170911026619382b504560e3c6a940358132083c73a8034810f010c06440358132010c00b8a6108c600d418480f10dda368439487cf0b12021c53c80251ef61702043cda10e4e3adc2c4832b010e2bfa078c043036603c407f832f0e4e3adc60686ed157d)))) (q (q (q (ReplayFast.packedGroup 6 0x3120b9cdfd021e38120b8c4b5094505a6271804082cf0dcc2f241598aae01020a7ceb1113e04b20a6c5ad09de05a4041836318d1051e2ad8040828315442ab8f3c827f00dc08bc13f154a3dc408b413f822a0c444ba411794c604541878974822b00345398115060e2a9208ac00d14e63dc46e78a6305d62a0a088c0831b7d007e00f81110aa226d2088c4f9003e16c413e89b509de16cc4dd85b512e6166c2ab855b0106257c0b085270f7a1cf41aa402588de0092087c46b004901560ca8054803b06d400e40ff8bd208da07bc53d093d0186030801481e332f402040e5801a194206ac0bd1add03462a48040818f136c2b284d6818b3fb403e40c18aa20102054c5510b8a170c80740a38bde160204cc903004901560e3803b9eda08240fa8972801b00542ad83f50302026400a86d50b86031c09284e309c2003428a8cab007500361fa87eb002a32f41fa8181002a026427080c70daa1b0c00b80a3024603040628055001a034202ac0c5002a0264270801701460304054805501a315240c680d101aa03866af80d98842096206ac1a5033e353a068c13f1be102a60828e71020a38540d28d9e814706041fa8099002a1b5c32385c309c2031c00081230fea07b420881b90a92032444e8172807700ec05180a881970bdc5ac40c980ca30dc3fc818a818f04440628015013213840c083f50b861b5c36a8647000202e42c0850f1e8e14cc27b8139038a028400b40c58302056205cc227094602e409340c38a1e3d1c29940c183020fd432480ac817b002c00980a88147054c77680a31d9d02de0b8802481330fd40c08649002a32f4260855b1ed2005c79586c3015a06540a98d9704b202362108e66808f06042ca80468083010400a801e810b181c7a7408388b6009203fc14102862c1a03ec4971cf60092023c041003d00de2228025811a00dc01280470192156c03f8a34806f009402380c9006e2f4c7b48b1b0b66220418489b0806f009402380c90aa2011c01280c90ab600940238a35006e03244d8807f1ed20c2458d404f9dea054a01bc047004a01f455082a7019232f4046852d0e4e3adc01b8a3510c63902023c0471caa0a9a023ce55010600dc05e804707de29840a98e390a920642023c0bd006e288401b80471b4229845214047810a1cac3d687271d6e020c01b8fe71caa2984338804713be2ac411c8aae808f020c74f80471caa329402782bf176902162a48082809f00dc6e78cf3142500de2ad8082804b00947b4803705f60c1c57d4025810a026403e808300ee013c65e8025002e15442a4822d02a6059c1c1818d176a351a04cc995006f0c1c01b80858132020a01bc037010a020c2d984170dce1a3405b80c3197a3f8403b8b0501822ca2061c083082e043a060c4ab004902de041810f14dd00de01b80b6817b32f4041403781060fd47b48f1b0d0600da05bc0830dde2cb42a88243006d02362a88082810b0a9c03e80830836156c3df4083802a0104046407f806e0a9c65e807f179a2e445f48fe70b1e021203fc58d00fe020c05b8aa116ae146c72040b7854e16347f380858ce202f415f802481070a9c65e8b8f151a0cb45a0407f997a01fc6e78b8280ff16341538da10e561eb403f8f2b1d6619c42bf8e4080ff373c1538bcb08662c6a01bccbd1caa156c00b816702a602145c18bcd1796030403e858b040e0cbc061872b0f5a02dc5ab81991caa03041038cbd17063cac04180370ce20c5405e857f183200945e78379030e01fa05bce5505fa0302042ccbd0ab6054c0b386ef00fa021418889c0810b156c00b859500ee045c23e8025010a03641c18d1681331bbc2a48047808e03145228bed0132165465e8b9507ce031c5f5858d18ee18c4128872b0ce2009429f8fe71e561b545e98b2d079602dc17682ff02b62d9c1598ae8818f154404c4047854e031452280471caa2f4a023c2a70426011c4e040c58ab60262060c07d1361004639085e30bc23c340088013037502863ad80ff033e053204dc16102be2b72047c1f5154d02160608b26804b00940a3802500fa2a6c06a80850b6622045d9832d169e0d141fa8433162102160428ed3174d02160478bb3004a373c5a7807d054e0212047c0d5004a3954153855b145a373c2a48881031a2ed44688dae804b00945d389a9011e3acc17e8b4e811f26a41848b10804b3b4c0128b11011e026c5a7824308662eca04dc02505e22c42012c025153603540478f69010632745d986ef177216cc03986a1084e2d3a012c9a9060a2c440128ed2811f08344d44085865a2a6a01ac70d002900961348024803f00d400f80e501360a7417d80f0803f395400f4035803e3954062830701c9007e00f808f006a0384065832d010a373c0784085813600d4070808501420cb406540a1803e077c7564085806a038400f80cb01e2023c04283bb18ea10cc0624085810a08d407b4085810a1cd44088fe10909021639485c9053a031201ac0850069023e7538eac806b007c753809a803f1c4400f80e1014200d404d808584863da407882f1018900d61f78c8f14c20afc06380d1191206c407b401f833a028438880cb0b1e007c13e85a90ab2045439a80c70e5200d404780e514c203440a78084806b0fac7a1803504ee034200fc7110196007c7f0832d01e1007e06587110142007c04dc08f01c9) (ReplayFast.packedGroup 6 0x13c00c8c9102a20382075c5db004e017c0b487d903661b0438f8035028e0d4406a80250d7a03446e780cd018603a42c080a909ee02f4070c23b01d603846f840eb804a00540b48115029604a401b81b681ab051c01280d1004e005409380a104a602a2061c0e9004e00540b484510012001c691805f018603342c040c382d20054228800b0bb6030a05ac02702d203aa033c02702d20352027c11f019a002400384a300be1602013c11f019a049400a804f004e404c75286c30da1013e068806701f6013c368857d0169013e0a3802500ce03ec092811d0a16013a040c17d01023f5a033c0fb0242019c05683ef0c91048600a81250bfa051c364802501b603962f480e481b70304068857d015214cc0504067801a019a061c0d109ed02fe2be813103da030c36a40b58a12145a033c169002a021c06d8f03024a02d40b980b5024202fc00a8169028e034406080250292023c08a81290296162c01b84ad093632640334149826205240f64059804a00540b48115025201640a540fb8002160205ac01502d2400c80b87ed008a19d42ec80fb016a047c2838581079e0f6c23a82c501b504b601b8a9c8253020c0474021832a0adc01080c1030a06341cd800501f2020c0478f4101e2114c6ae40f99d123a2c3f88e86804339540c680ad1b9e0e7c0108129025903be07c8016819306946674093819203bc049417f882205fc22f41b79b72065c6c4406f838e04cc0f7806f113e10543b5852e807700ec30740cb818e072c76a40718172107c038803715c2032c18182e3163a25ac1634059806e39e2020c059008100c601880408293052402041b383660102016c02d008105060a080408303060402040c981920102054c0a90081064678d804081130224020410382060102039c073008102060408040816702cc020416b82d601020bec217008102c6058804082f33ce402041778cca01020b8c909008105767f38040829b3cac020413d8fea0102099cecd008104c60f88040825712bc020411f8b86010208dc54b008103ee2c8804081d316cc02040e78b6a0102069c5c7008103362e28040818f164c020407195c60c0c17b8b1f16b601c477d40b99c6a021e00689ec804f18e405c4025829a00940998dcf0082005c270802702b20644012813300821bbc2a482951476020c7434061819a28aa02bc0410dde15242a880f11476096c7d3815301063652013c041004e005c01280fa804f010400b84e10082186400b85930aae15440b880fd0cae3c14711863d0999009602085570082005c08d8041002e1384012812f01a6061c0a786af00c2009c743801700ae06c4036c0411f3a03f202bc4c71d11009602085570049009e041813c804b010400b890f008201b4758801709c204f40418e871d1200947a98e8a804b01040368eb1002e138409e80831d0e01e40138443098e0094095879301be1e7c0634027808201b409e80831d62005c27085931cee009c08f8086804f01040c3801709c204ac69b80d302ba05f40bb8095066e277404880570532039c07481db026239840138dbf1efa36420bbc307066901b60368040827b061c51d81f913c903f602085930c3203f2099c041020a005c07dc4e11c1d03b62f8804081d7188c06acf0300d20932057c69f09e9028e7118077807e01da04ecce7033e33ea03bc045025d019e20e879680b703ec05140598b261dc2001c0030d8606da018c6190c66120435e81b2805b15242e185c50192006409e901c800b01dc020400382d2000c0918e13000a39fc69e82251ca206e40328125005a0e546948e8f205638ea016c1b9005a08947288065024a04246948e8f1cde02bc30b8279034a1f2c6ce81d91efa00542a484e4805b005c00ac4e10029001600181b91c26019409281230c4a055c01682c71cfe34a469e80411c7610940028dd90fe900b61469018800b0af408480ad02ee29b40758312800708940918109000a019c312875702d2384c69e8ab31b9600c40ca809d038600b461a8179059e0d4c0014031824a34a40848041038a07340cf8d9d04de39ba002c125024612440188005037e04247098d291a7a3a3c5598e51015e185c3e5827904e209cc7378e3b067e0352018c03100b634f2018cd3900b23932002c1091cfe34a469e8e511b96367401880af05a6087c09980050e32384c55980ec836306c468441c5802e13844aa41b1836239f20ddcf3909d606de79c8014836b339c0878e028367085c040871e82bf2a9c0af8bac811f082404741b1821e3a2a0d7c041035e175c2ab844b1fa906be2ab872082db1b240b640cf8dde0662001c1db00061cfc06740fb81f616020a4c5b5038e16543f586d70daa27b433d81490a2d06161448040823b04740c281a3032e33720c2c1851aa104560fa8114835b405c16c812e833b3d1c3654199832205360b8804081c728ac4ee8a3901c605320b8c5b3002e22040b841918322282c7b48016832306441838a3e832318841d54171802e3da40b881879ee205ee020801701e23da40c88187033205ec1df8077002e3da4181869c833320240c841878322202407889ef030e0efa0c8c0171ed206444f580ad060e27ba0c8c0ad002e3da4186817a830f01dc37789f682f705ec4f741818c8a3ce20b8c69912be0c244ff40b5816a05c20b9c17319d1031615182a500ea)) (q (ReplayFast.packedGroup 6 0xf40c2403f80721af4361801f007d012602285231cae066c6c440459cbe066c6c74041807a061401c86bd0d86007c0a38017015a010401f863a808300e435e86c3003e051c00b80ad01a2057c01fc1bd032100e601e8e0d007a399c00f8147002e067c6e04031833636aa00fc03d003d00be066811f01a2030401c401f828e0564068801f00561fbc0c2839a805b365c0d28e0c805702b4013c1590029007e0a3804f0007051c0608002801300ac0ac80d1028e030400f81c1004e0024016803f006200ba01fc01705b20282017c01f019a047c01580d1018212c42c0802f001613dc50086670d9500be0608159005d00b6066811f07363f5422885db0962012a004c01f019a047c015815901a20304004841103de04f401f802d096200e201fc0cd023e00040ac80c11c462e4c30084b11916160429985e301fe18ca004c01f023e00040ac80d1028e030400480511c4500260a38159003e000408f803f018201340e08fed015a034402080450092002400383770201012600f80cd02b203440a380c11faa3af422886cb096204ec15c8fb103260daa022ceb902e204dc17a403f807e1462020c15901823fb4152401f828e034400f804101ce0114024805186ee07b40f78415191501260608159003e039c0248f3d1d2d010600f80e7009201140ac80c1008101260ac80c100a22e4a020c041007e039c20881ef027a3fb400e82a11915010679e8451016202cc0204045803e056406081130359007e0a380ad00ce00ec068806d008a00fc024839b009e031c0698eef0216007c0a38831019d01b60ac80c11faa3c44228406782b2030403b8f3d01463a5a015c0d1038e051c015818d0af215cc03380ad193e034c035c1c70002121401d8c4b00f6317a015c3cf038e056406080d1028e01ac1cd802a80d70f3c1ea83d906e21ae40c8406781a203040d7405f81a205647d3405d9cce37041b98e9d01360d6452e40339b8e35346dd80951b92198c27e8032808f35646ad810f198d00f600080ec803b03440608147006a00f400e86c702f100760a38035003a122c023817a809f005c023c047009d00f60a084c500b900e62c0851701ee1b2a006c675001900d602f8067018206e41ba8751007a01ac00b8039006a365c70681a51cce1c5c0368615075e18a2036c1b9018201b41ce80d1030501b6212825a807306e41ba8067007201b40048dcf020d01ae0dc80bd00d6313c15f81b900d601b61ba803d1c1a0cdc30a8f9905a901ae08980679e5e017e29c807c80ab015462d405d8736016e07380d280b300040624053800201dc7ea4051818e034a027ccfb0192339a023c0471afe06a46ae40478346069c6f7404384b60c1c03f4027819a047c80480490a2612c407985810bb6009c09c811b09ed00c636181ba805b033408f8451089e00242ed85d901ae0d72013c0491dd900867868721002625f200dc3d5079e10ac02a40198102195a00ac0010182006400a8077014605047094019800203440a78147004a0064063811302d604a407c4019828e009406880010042053c00c8e991d0e3a5c0438fcb010600d40474019828e009400086c90036067c6e18dc5010e006200dce6b1cd2186400cc5fd1f9601cc7824015828e009406880010042053c70686c90d7a005400780011c1a36a40608dfb1c1e37bc0da803108420d641488166802b0004706806d1c1d00360008edf001a18040d8400d9dbe3a92000c0c1028e0004001c0f102a500060008025001a005401380030032049c129806b00be033408f86c90d7a160406d80811dc100660008169001a00c400a80270246024402f802c800705a400680010032006c00a844f00061b240504001808600540438019008e014431c8169001a02e47b88001089e019c066811f0d7a051c06886c9004a160405480db0a66048c02e813302da01646b1800f01b2114c6f685231b4d011e00a80e48087010c0b480150032113c00680271d263a0c6968e19021e343c09186c91a8202b4739807105220a5c729902b1c7d010e00680271f263884093400d801a010c05a8ea4808700340b480150032113c75280431a1639fc0878e8e808705a400a8019089e000c006c015010e019c0068019003605a47488015089e3a040878d0d0246047c0668e15084a000432885e90c72160405f85330086045c01b8aa314e2373c1788a8080370054006808a8033006476f804f008e175c2fa802702d204240298ea51a563aac13881c10c1218147408e3d1d520af47ec86630e8e1f8402d8e91021e34340918d3f003600dc339405b9dfa095c14f405380323b7c02785d7004e05a47528d2b03823a040338e911c2a043c68681cd1b3e06fc05e8c82809f17f42ff8178808f014c0b485d90bb6009c00a805b023e011c1e4801901a204ec05d85d90bb6009c00a81ef02fe14cc02740bb8d7a0064068813b057e051c76f80c280b7114400580bb009d014e2eb8066808f17642eb804700a5006600c81b300b605a435e80dd02560054068814706a21b0401280c305b21be405040c380b2385202dc1690a6d0066066871f003203d400a81b30026105c07485db004e049c63983d7079a0f6c02d80bb8a6213da00cc1690fb2009c02f80c30e3e105c01a85d90bb600540d98dcf01a2001436081470d7a0d4401280d5024603ac2bd84a30176) (ReplayFast.packedGroup 5 0x34436186bd050e03fc00e9029003e3e9c0568009018203c400180470142033c12d401f85221504171401d831a05dc0c7400b8d7a00640688159002a00147d386c3015a051c005801d096605e2009c0830681002e00c80d102b2001400080ad028e03042bd857d0a6613dc054800b0026029405080570331007608f8001018e160406581c707aa07241ed806b1da20ba40c540198c321af43618015000a05640dd818100320592002c01d0d860024056815901a2051c0608fa7000a00ac242801f1472020c73b8e8d09fa000c6c8401f828e033c002c02b002a031c068801f028e001402d818c800b056400480d1003a3e9c00f8033002a001407e81b08067007400a800902b203440a380650fde00a40558c4907361044148862f0c5a0624057833a803f03440ac801d1f4e1af4056802b090a007c0d58db4803f002400e801f02b2051c01580ab0d7a0304078802d052e09c405680d1090a3e9c3618033033636442918d9a805b055434a401f800620c200ec00902b2007403e85391b8200fc0ac80d10012007403e80750546051c0bd401d806e007c0ac8dc11cce00e40a380d102b2399c00f8dc1006e007404b802d026a024a01cc477005900de0a380d102b205147068199015a023451d85a7018228e4277801f1b82019404185270f721c0c0128c4912be34940868098803f00dc034806302b2051c00f819902b602b40688e0d0266009424286ef13ba020c0ed8d36806f051c00f8159006e00946244037802a00240448188803f399c0cf8e0c802b03440a38017002a007c01c8037019a01040a2803f9cce068404e4037802a03440a28037023e000400f8039002a051c00b80ad02b20344060801100aa006c0d08c08806f00540ac80d10c4e00fc00f803902b2034400a8075028e005c00480ad018200dc02281c701ce0042022ce6703420dcc08c8045090a340c0b0813e808b0164142805c8083056406880150faa05bc0a380c1019a32ac027403981a200e40ac8fa7002900fe02f8014807300540a3801702b203440608dc10002047c0668039002100f605481391402067201cc01b189500de00a80d10289005601e801f002a00dc0ac8110806f0564004801f007a00546da8147002e02b406880c1000610845eb8bdd006e050c6a4401580721af401e801f028e005c00480ad02b203440608041002a012c01f808f009201e4026837300060f8c02284211c860d6c1af8bc0809b056400480d10092051c0608157052209d40b68453071a35fa024c421016d00fe35e80090006012200ac0ad02b2034401f8015090900fe0a3801702b203040b08163007e012c09681168097))) (q (q (ReplayFast.packedGroup 4 0x1436386c902b2030400d801d003e050c668810f1b19007e6c981a31a0a13f4680401d840e05d200dc0050d8e057200cc00501a2051c0e3803b030e0e8c0c68c3a802b00140ac8147018202ac1d9802c80270014360800f00021b240ac80d1028e004c00a80ab077212146d585231c09005600286c70d920564060800b02e5004e00080c102b20014364800902e61b1c005c1c102f10026002815901a2051c05583a70051001600a80050012002c63380130966384a009c009000a00bc00980f1001600240568147018237c46af825b0062033a009c005023e0054063858100120344060803c8017002c10380050002002c00d801d001202b40688485023e05640a380c1002626d42d2808309de00ec79f815b005e149c24c82810f71004e0028001015a0344242815901060054002814702b202b400c80090846398a005c005003a051c0cc86db020a002405680d10002121408f81590182007c51c800b038e3cfc0b8815b005e037c24c8012803f051c067401d815a03440028001090a0564041814702b202b400a8005003200247484019823e0004063853900de00ea004c0ad002a00140048001013d002e000803a8013001408f814701a21b0c35e800b050e05642fd80ff003a40a400080ad0076051c0ac80050002006400585fb023e) (ReplayFast.packedGroup 3 0xd40a980119b82065c6cb400f80020014364815901a201f40a780050d8e057400780010309003e00381470075001e0038003800a1b1c001814d01e2057400086c9028e03040218d9680173a6c1988d96800f051c0cc86db004a03440c38485000a1b04007869302f60e9c0304001800a1b1c0bc80c1028e03440ac811f019a002c0028145000e3c3401080010d9212cc2c08cab0032319a003cf0d000e00440e581c901de32ac011400b800200140ac81470026002c05583b9007600040ac81470016002408f9029014e04ca005c0050d8e0564060800b000a004c00081470036061c01d810302f5006e00180130002)) (q (ReplayFast.packedGroup 2 0x5c06380d301ce066436d80d1030e05640608009007604bc029814f0019002e0428e968013001c00080050d8e1b240ac80d1028e03040078013002a02ac00483b3074e0ee41498011090a005c06380d31b82039c4ae80e3012a080400589d88027051c0128027000e000400286c902b2051c06083af0772) (ReplayFast.packedGroup 0 0xc1000a1b2400080090016001c00081470006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25643 : (runProg 6 (evenMask 217) (s25643,get4 s25643 0) p25643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h64 h80 h103 h108 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z4956,Z785,Z785⟩,⟨(R u29 Z1567 29),Z5954,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z7451 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z4228,Z161,Z161⟩,⟨(R u24 Z1001 24),Z5226,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z6414,Z1854,Z1854⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7755 u52 52) u55 55),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R Z349 u103 103),Z4515,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1213 24),Z5431,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2158 u44 44),Z6839,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3333⟩,⟨⟨Z551,Z4787,Z551,Z551⟩,⟨Z1418,Z5597,Z1418,Z1418⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7242 u52 52),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z6070 u40 40),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u113 Z2612 113),(R Z7493 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,Z4290,Z186,Z186⟩,⟨Z1039,Z5258,Z1039,Z1039⟩,⟨(R u109 Z1906 109),(R Z6578 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3030 124),(R (R Z7812 u40 40) u55 55),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z383,Z4562,Z383,Z383⟩,⟨(R u93 Z1293 93),Z5458,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2207,(R Z6944 u80 80),Z2207,Z2207⟩,Z3427⟩,⟨⟨Z573,Z4831,Z573,Z573⟩,⟨Z1445,Z5637,Z1445,Z1445⟩,⟨(R u45 Z2385 45),(R Z7285 u54 54),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4070,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,Z5012,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6194,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7559 u54 54),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4402,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z1965,Z6714,Z1965,Z1965⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u14 Z471 14),Z4655,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1348,Z5511,Z1348,Z1348⟩,⟨Z2241,(R (R Z7163 u54 54) u55 55),Z2241,Z2241⟩,Z3488⟩,⟨⟨(R u108 Z607 108),Z4867,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1468 29),Z5687,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7371 u40 40) u52 52),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4190,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z5198,Z979,Z979⟩,⟨(R Z1813 u103 103),(R Z6315 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2839 u103 103),(R Z7697 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z308,Z4450,Z308,Z308⟩,⟨(R Z1196 u88 88),Z5364,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2071,(R Z6780 u80 80),Z2071,Z2071⟩,Z3255⟩,⟨⟨Z519,Z4741,Z519,Z519⟩,⟨Z1381,Z5541,Z1381,Z1381⟩,⟨(R u45 Z2299 45),(R (R Z7197 u54 54) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3566⟩,⟨⟨(R Z747 u13 13),Z4928,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u29 Z1501 29),Z5737,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z7409 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u14 Z789 14),Z4961,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u93 Z1581 93),(R Z5970 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R Z7458 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z165,Z4236,Z165,Z165⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R u108 Z1858 108),(R Z6434 u55 55),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 Z2990 126),(R (R Z7771 u40 40) u54 54),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z353,Z4528,Z353,Z353⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5437,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u108 Z2165 108),(R (R Z6859 u40 40) u55 55),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3352⟩,⟨⟨Z559,Z4802,Z559,Z559⟩,⟨Z1425,Z5602,Z1425,Z1425⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7248,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z4990,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6086 u55 55),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7523 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,Z4310,Z191,Z191⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z6610 u40 40) u54 54),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u124 Z3034 124),(R (R Z7837 u52 52) u55 55),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4570,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1321,Z5467,Z1321,Z1321⟩,⟨(R Z2212 u44 44),(R (R Z7022 u52 52) u54 54),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3452⟩,⟨⟨Z582,Z4839,Z582,Z582⟩,⟨(R u124 Z1449 124),Z5654,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2395 45),(R (R Z7299 u40 40) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z5023,Z933,Z933⟩,⟨Z1735,(R Z6214 u54 54),Z1735,Z1735⟩,⟨Z2770,(R Z7584 u55 55),Z2770,Z2770⟩⟩,⟨⟨Z270,Z4420,Z270,Z270⟩,⟨(R Z1145 u88 88),Z5316,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z6750,Z1971,Z1971⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z483,Z4675,Z483,Z483⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7178,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4884,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5701,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R Z7375 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,Z5208,Z984,Z984⟩,⟨Z1818,(R (R Z6330 u54 54) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2928 113),(R (R Z7707 u40 40) u54 54),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4470,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1200,Z5381,Z1200,Z1200⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6787 u52 52) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z531,Z4750,Z531,Z531⟩,⟨Z1395,Z5552,Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z7202,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3581⟩,⟨⟨Z768,Z4936,Z768,Z768⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5754,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),(R Z7421 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u14 Z793 14),Z4968,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u93 Z1591 93),Z5994,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R (R Z7466 u40 40) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z173,Z4254,Z173,Z173⟩,⟨Z1025,Z5240,Z1025,Z1025⟩,⟨(R u108 Z1862 108),(R Z6502 u40 40),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3016,(R (R Z7783 u52 52) u55 55),Z3016,Z3016⟩⟩,⟨⟨Z358,Z4533,Z358,Z358⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5444,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u108 Z2176 108),(R Z6876 u54 54),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3359⟩,⟨⟨Z563,Z4812,Z563,Z563⟩,⟨(R Z1437 u60 60),Z5610,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2356 109),(R Z7257 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z4997,Z907,Z907⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6138 u40 40),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2674 124),(R (R Z7540 u40 40) u52 52),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z218 u13 13),Z4334,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1083 93),Z5271,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R (R Z6658 u52 52) u55 55),Z1951,Z1951⟩,Z3044⟩,⟨⟨Z406,Z4602,Z406,Z406⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨(R u108 Z2218 108),(R (R Z7074 u40 40) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3458⟩,⟨⟨Z593,Z4849,Z593,Z593⟩,⟨Z1453,Z5662,Z1453,Z1453⟩,⟨(R u109 Z2409 109),(R Z7305 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4095,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z957,Z5037,Z957,Z957⟩,⟨Z1760,Z6250,Z1760,Z1760⟩,⟨(R Z2783 u120 120),(R (R Z7618 u52 52) u54 54),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z286,Z4428,Z286,Z286⟩,⟨(R u24 Z1149 24),Z5335,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z1990 39),(R Z6758 u52 52),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R Z507 u78 78),Z4707,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7183 u54 54),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3501⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4897,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u93 Z1489 93),Z5712,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R Z7392 u55 55),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z5213,Z989,Z989⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6358,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2946,(R (R Z7719 u52 52) u55 55),Z2946,Z2946⟩⟩,⟨⟨Z329,Z4488,Z329,Z329⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5398,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2115 109),Z6797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 Z3274 64)⟩,⟨⟨Z539,Z4772,Z539,Z539⟩,⟨Z1409,Z5567,Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z7209 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3589⟩,⟨⟨(R Z774 u80 80),Z4942,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z5796,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z7438 u52 52) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z797,Z4973,Z797,Z797⟩,⟨(R u93 Z1595 93),Z6022,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7479 u54 54) u55 55) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z4266,Z180,Z180⟩,⟨Z1035,Z5247,Z1035,Z1035⟩,⟨Z1871,Z6535,Z1871,Z1871⟩,⟨Z3025,(R (R (R Z7804 u40 40) u52 52) u55 55),Z3025,Z3025⟩⟩,⟨⟨(R u24 Z365 24),Z4550,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),Z5453,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6907,Z2182,Z2182⟩,Z3385⟩,⟨⟨Z567,Z4820,Z567,Z567⟩,⟨Z1441,Z5620,Z1441,Z1441⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7268 u40 40) u55 55),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5005,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6154 u55 55),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7544 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4352,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z5279,Z1101,Z1101⟩,⟨Z1960,(R Z6678 u54 54),Z1960,Z1960⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u65 Z441 65),Z4650,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,Z5494,Z1333,Z1333⟩,⟨(R u108 Z2224 108),(R Z7140 u54 54),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3464⟩,⟨⟨(R u108 Z600 108),Z4854,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1457 124),Z5671,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2421 109),Z7353,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z967,Z5050,Z967,Z967⟩,⟨Z1765,(R Z6298 u80 80),Z1765,Z1765⟩,⟨(R Z2835 u120 120),(R Z7689 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4444,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1192,Z5353,Z1192,Z1192⟩,⟨(R (R (R u39 Z2001 39) u40 40) u55 55),Z6768,(R (R (R u39 Z2001 39) u40 40) u55 55),(R (R (R u39 Z2001 39) u40 40) u55 55)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z511 u78 78),Z4737,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R u108 Z2286 108),(R Z7192 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3546⟩,⟨⟨Z724,Z4924,Z724,Z724⟩,⟨(R u93 Z1494 93),Z5720,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R (R Z7403 u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨(R u24 Z994 24),Z5221,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1850,(R Z6382 u54 54),Z1850,Z1850⟩,⟨(R Z2971 u62 62),(R Z7737 u55 55),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z340,Z4496,Z340,Z340⟩,⟨(R u24 Z1209 24),Z5420,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,(R Z6812 u52 52),Z2136,Z2136⟩,Z3320⟩,⟨⟨Z545,Z4779,Z545,Z545⟩,⟨Z1413,Z5580,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z7223 u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩,⟨⟨(R u14 Z780 14),Z4952,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u29 Z1554 29),Z5806,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R Z7442 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3974,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z786,Z4957,Z786,Z786⟩,⟨(R u29 Z1568 29),Z5958,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R (R Z7453 u40 40) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z4232,Z162,Z162⟩,⟨Z1003,Z5228,Z1003,Z1003⟩,⟨(R u108 Z1855 108),(R Z6418 u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7759 u54 54) u55 55),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4516,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5432,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2159 u44 44),(R Z6840 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3335⟩,⟨⟨Z555,Z4788,Z555,Z555⟩,⟨Z1419,Z5598,Z1419,Z1419⟩,⟨Z2329,(R Z7244 u55 55),Z2329,Z2329⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4982,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1625 64),(R Z6071 u40 40),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2613 113),(R Z7495 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z188,Z4294,Z188,Z188⟩,⟨(R Z1040 u88 88),Z5259,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1920 u103 103),(R Z6582 u54 54),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z3031 124),(R (R Z7813 u40 40) u55 55),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z386,Z4564,Z386,Z386⟩,⟨(R u93 Z1299 93),Z5459,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R Z6951 u40 40),Z2209,Z2209⟩,Z3433⟩,⟨⟨Z576,Z4832,Z576,Z576⟩,⟨(R u124 Z1446 124),Z5642,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2386 45),Z7290,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,Z5014,Z930,Z930⟩,⟨Z1712,Z6198,Z1712,Z1712⟩,⟨(R Z2731 u125 125),Z7578,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u14 Z262 14),Z4403,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1142 u88 88),Z5302,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,(R Z6723 u40 40),Z1966,Z1966⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u14 Z472 14),Z4656,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1350,Z5512,Z1350,Z1350⟩,⟨(R u108 Z2269 108),(R Z7165 u54 54),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3489⟩,⟨⟨(R u108 Z611 108),Z4871,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1472 29),Z5692,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2466 108),(R (R Z7372 u40 40) u54 54),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4192,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5201,Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R Z6318 u40 40) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2895 49),(R Z7699 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4451,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1197 u88 88),Z5366,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2074,(R Z6782 u80 80),Z2074,Z2074⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z522,Z4744,Z522,Z522⟩,⟨Z1383,Z5542,Z1383,Z1383⟩,⟨(R u45 Z2302 45),(R (R Z7198 u55 55) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3572⟩,⟨⟨(R Z748 u13 13),Z4930,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5738,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2512 113),(R Z7412 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u14 Z790 14),Z4965,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u93 Z1582 93),Z5974,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),(R Z7459 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z166,Z4250,Z166,Z166⟩,⟨Z1019,Z5236,Z1019,Z1019⟩,⟨(R u108 Z1859 108),Z6442,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2991 126),(R (R Z7772 u40 40) u55 55),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z354,Z4530,Z354,Z354⟩,⟨(R u24 Z1218 24),Z5438,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u108 Z2166 108),(R (R Z6869 u52 52) u54 54),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3353⟩,⟨⟨Z560,Z4803,Z560,Z560⟩,⟨Z1427,Z5603,Z1427,Z1427⟩,⟨(R u45 Z2334 45),(R Z7249 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z4991,Z894,Z894⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6110 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2617 113),(R Z7531 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z4326,Z192,Z192⟩,⟨(R u93 Z1076 93),Z5267,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1947 u40 40) u54 54),(R (R Z6614 u40 40) u55 55),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u124 Z3035 124),(R (R Z7838 u52 52) u55 55),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4572,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,Z5468,Z1322,Z1322⟩,⟨(R Z2214 u44 44),(R (R Z7023 u52 52) u55 55),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3454⟩,⟨⟨Z586,Z4840,Z586,Z586⟩,⟨Z1450,Z5656,Z1450,Z1450⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7301 u52 52) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5024,Z934,Z934⟩,⟨Z1736,(R Z6234 u80 80),Z1736,Z1736⟩,⟨(R u126 Z2777 126),(R Z7599 u52 52),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z276,Z4424,Z276,Z276⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨Z1972,Z6751,Z1972,Z1972⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z488,Z4676,Z488,Z488⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨(R u108 Z2275 108),Z7179,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3496⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4888,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R (R Z7383 u52 52) u54 54),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5209,Z985,Z985⟩,⟨Z1822,(R (R Z6334 u55 55) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2933 113),(R (R Z7708 u40 40) u55 55),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4471,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u24 Z1202 24),Z5385,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6788 u54 54) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z3263 u125 125)⟩,⟨⟨Z533,Z4768,Z533,Z533⟩,⟨Z1402,Z5554,Z1402,Z1402⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7204,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3582⟩,⟨⟨(R Z771 u80 80),Z4937,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5773,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R Z7434 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,Z4969,Z794,Z794⟩,⟨(R u93 Z1592 93),(R Z6006 u52 52),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7474 u52 52) u54 54) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z175,Z4256,Z175,Z175⟩,⟨Z1029,Z5241,Z1029,Z1029⟩,⟨Z1863,(R Z6510 u52 52),Z1863,Z1863⟩,⟨Z3018,(R (R Z7787 u54 54) u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z359 24),Z4534,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1222 24),Z5445,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u108 Z2177 108),(R Z6886 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3366⟩,⟨⟨Z564,Z4815,Z564,Z564⟩,⟨(R Z1438 u60 60),Z5611,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2357 109),(R Z7259 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5001,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6139 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2677 u120 120),(R (R Z7541 u40 40) u54 54),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4346,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z5272,Z1091,Z1091⟩,⟨Z1953,(R Z6662 u52 52),Z1953,Z1953⟩,Z3045⟩,⟨⟨(R u1 Z408 1),Z4604,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u108 Z2219 108),(R Z7080 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3460⟩,⟨⟨Z594,Z4850,Z594,Z594⟩,⟨(R u124 Z1454 124),Z5663,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2411 109),(R Z7312 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,Z5041,Z959,Z959⟩,⟨Z1761,(R Z6270 u52 52),Z1761,Z1761⟩,⟨Z2828,(R (R Z7623 u54 54) u55 55),Z2828,Z2828⟩⟩,⟨⟨Z289,Z4430,Z289,Z289⟩,⟨(R u24 Z1154 24),Z5345,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u55 55),(R Z6759 u54 54),(R (R (R u39 Z1998 39) u40 40) u55 55),(R (R (R u39 Z1998 39) u40 40) u55 55)⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R Z508 u78 78),Z4708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7188 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3503⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4921,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u93 Z1490 93),Z5716,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2503 49),(R Z7398 u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4210,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z990 24),Z5215,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7723 u54 54) u55 55),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z331,Z4492,Z331,Z331⟩,⟨(R u24 Z1206 24),Z5402,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2121 109),(R Z6798 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z541,Z4773,Z541,Z541⟩,⟨Z1410,Z5571,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z7213,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3591⟩,⟨⟨Z776,Z4946,Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5797,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2521 113),(R (R Z7439 u54 54) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4007,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z802,Z4974,Z802,Z802⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R (R Z7481 u54 54) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,Z4270,Z181,Z181⟩,⟨(R Z1036 u88 88),Z5248,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6546 u52 52),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z3026 124),(R (R Z7805 u40 40) u52 52),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u24 Z367 24),Z4551,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u93 Z1286 93),Z5454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6908,Z2187,Z2187⟩,Z3413⟩,⟨⟨Z568,Z4821,Z568,Z568⟩,⟨Z1442,Z5624,Z1442,Z1442⟩,⟨Z2382,(R Z7270 u40 40),Z2382,Z2382⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5006,Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6170,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),(R (R Z7552 u52 52) u54 54),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4366,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1106 24),Z5280,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1961,(R Z6682 u54 54),Z1961,Z1961⟩,(R u124 Z3082 124)⟩,⟨⟨(R u65 Z446 65),Z4651,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R (R Z7148 u40 40) u55 55),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3465⟩,⟨⟨(R u108 Z601 108),Z4858,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1458 124),Z5674,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2424 109),(R Z7354 u40 40),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z968,Z5194,Z968,Z968⟩,⟨(R u39 Z1770 39),(R Z6306 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7691 u52 52),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4446,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1193,Z5354,Z1193,Z1193⟩,⟨(R (R (R u39 Z2002 39) u40 40) u55 55),(R Z6771 u40 40),(R (R (R u39 Z2002 39) u40 40) u55 55),(R (R (R u39 Z2002 39) u40 40) u55 55)⟩,Z3211⟩,⟨⟨Z512,Z4738,Z512,Z512⟩,⟨Z1374,Z5535,Z1374,Z1374⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7193 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3547⟩,⟨⟨Z729,Z4925,Z729,Z729⟩,⟨(R u93 Z1496 93),Z5724,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z7405 u52 52) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩⟩,⟨⟨⟨Z158,Z4216,Z158,Z158⟩,⟨(R u24 Z995 24),Z5222,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1851,(R Z6386 u55 55),Z1851,Z1851⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7742 u40 40) u52 52),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z343,Z4511,Z343,Z343⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5421,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2144,(R Z6831 u40 40),Z2144,Z2144⟩,Z3321⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z7238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩,⟨⟨(R u14 Z781 14),Z4953,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u29 Z1556 29),Z5810,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),(R (R Z7445 u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3975,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z4959,Z787,Z787⟩,⟨(R u29 Z1569 29),Z5962,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R (R Z7455 u52 52) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z163,Z4234,Z163,Z163⟩,⟨(R u24 Z1006 24),Z5229,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1856,(R Z6426 u52 52),Z1856,Z1856⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7761 u54 54),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4526,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1215 24),Z5433,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2161,Z6853,Z2161,Z2161⟩,Z3337⟩,⟨⟨Z556,Z4789,Z556,Z556⟩,⟨Z1421,Z5599,Z1421,Z1421⟩,⟨(R u45 Z2330 45),Z7245,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4027,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 (R u24 Z1626 24) 64),(R Z6078 u52 52),(R u64 (R u24 Z1626 24) 64),(R u64 (R u24 Z1626 24) 64)⟩,⟨(R u113 Z2614 113),(R Z7514 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,Z4295,Z189,Z189⟩,⟨(R Z1041 u88 88),Z5261,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,⟨(R u124 Z3032 124),(R (R (R Z7833 u52 52) u54 54) u55 55),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z392,Z4566,Z392,Z392⟩,⟨Z1304,Z5463,Z1304,Z1304⟩,⟨(R Z2210 u44 44),(R Z7001 u40 40),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3434⟩,⟨⟨Z577,Z4833,Z577,Z577⟩,⟨Z1447,Z5646,Z1447,Z1447⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7293 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,Z5020,Z931,Z931⟩,⟨Z1723,(R Z6202 u40 40),Z1723,Z1723⟩,⟨(R u126 Z2768 126),Z7579,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z263,Z4404,Z263,Z263⟩,⟨(R Z1143 u88 88),Z5306,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z6748,Z1967,Z1967⟩,(R u124 Z3093 124)⟩,⟨⟨Z475,Z4671,Z475,Z475⟩,⟨Z1353,Z5514,Z1353,Z1353⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7173 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3491⟩,⟨⟨(R Z612 u80 80),Z4875,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1476 29),Z5693,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2472 108),(R (R Z7373 u40 40) u55 55),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5202,Z982,Z982⟩,⟨Z1815,(R (R Z6319 u40 40) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2921 113),Z7702,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4452,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1198 u88 88),Z5368,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6783 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z524,Z4745,Z524,Z524⟩,⟨Z1389,Z5544,Z1389,Z1389⟩,⟨(R u45 Z2303 45),(R Z7199 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3575⟩,⟨⟨(R Z750 u13 13),Z4931,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),Z5742,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z7413 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u14 Z791 14),Z4966,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R u93 Z1583 93),Z5978,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z7462 u40 40) u52 52) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z167,Z4251,Z167,Z167⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨Z1860,Z6494,Z1860,Z1860⟩,⟨Z2999,(R Z7773 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z355,Z4531,Z355,Z355⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5442,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2171,(R (R Z6870 u52 52) u55 55),Z2171,Z2171⟩,Z3355⟩,⟨⟨Z561,Z4807,Z561,Z561⟩,⟨Z1430,Z5607,Z1430,Z1430⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7251 u52 52),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,Z4992,Z904,Z904⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6118,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2663 124),(R Z7533 u52 52),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z193,Z4330,Z193,Z193⟩,⟨(R u93 Z1077 93),Z5268,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z6615 u40 40) u55 55),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3037,(R (R Z7844 u54 54) u55 55),Z3037,Z3037⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4595,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,Z5472,Z1323,Z1323⟩,⟨Z2215,(R (R Z7027 u54 54) u55 55),Z2215,Z2215⟩,Z3455⟩,⟨⟨(R Z588 u44 44),Z4843,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1451,Z5657,Z1451,Z1451⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7302 u54 54) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,⟨Z936,Z5028,Z936,Z936⟩,⟨Z1751,(R Z6235 u80 80),Z1751,Z1751⟩,⟨(R u126 Z2778 126),(R Z7600 u54 54),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z277,Z4426,Z277,Z277⟩,⟨(R Z1147 u88 88),Z5326,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z6753,Z1974,Z1974⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z499,Z4691,Z499,Z499⟩,⟨Z1357,Z5521,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7180 u40 40),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3498⟩,⟨⟨(R u14 Z682 14),Z4889,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u93 Z1486 93),Z5710,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R (R Z7384 u52 52) u55 55),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,Z5211,Z986,Z986⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6342 u80 80),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2934 113),(R Z7710 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z321,Z4472,Z321,Z321⟩,⟨(R u24 Z1203 24),Z5389,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2082 u120 120),(R Z6790 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z536,Z4769,Z536,Z536⟩,⟨Z1407,Z5558,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z7206,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3585⟩,⟨⟨(R Z772 u80 80),Z4939,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),Z5778,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z7435 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z4970,Z795,Z795⟩,⟨(R u93 Z1593 93),(R Z6010 u54 54),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7475 u52 52) u55 55) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z176,Z4262,Z176,Z176⟩,⟨Z1030,Z5242,Z1030,Z1030⟩,⟨(R u108 Z1864 108),(R Z6514 u54 54),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3021 u60 60),(R Z7789 u54 54),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u24 Z361 24),Z4535,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨(R u108 Z2178 108),(R Z6902 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3375⟩,⟨⟨Z565,Z4816,Z565,Z565⟩,⟨(R Z1439 u60 60),Z5616,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7261 u55 55),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z5002,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6146 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,(R (R Z7542 u40 40) u55 55),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5276,Z1095,Z1095⟩,⟨Z1954,(R Z6666 u52 52),Z1954,Z1954⟩,Z3051⟩,⟨⟨(R u65 Z434 65),Z4618,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5489,Z1329,Z1329⟩,⟨(R u108 Z2220 108),(R Z7087 u40 40),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3462⟩,⟨⟨(R u108 Z595 108),Z4852,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u124 Z1455 124),Z5666,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2412 109),(R Z7345 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z5042,Z960,Z960⟩,⟨Z1762,(R Z6274 u54 54),Z1762,Z1762⟩,⟨Z2831,(R Z7625 u54 54),Z2831,Z2831⟩⟩,⟨⟨(R Z294 u78 78),Z4432,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1160,Z5346,Z1160,Z1160⟩,⟨(R (R u39 Z1999 39) u40 40),Z6761,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨Z509,Z4734,Z509,Z509⟩,⟨Z1368,Z5531,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7189 u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3505⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4922,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u93 Z1491 93),Z5718,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z7400 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,Z5216,Z991,Z991⟩,⟨Z1848,(R Z6370 u40 40),Z1848,Z1848⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7725 u54 54),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z332,Z4494,Z332,Z332⟩,⟨(R u24 Z1207 24),Z5407,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2128 109),(R Z6800 u52 52),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3317⟩,⟨⟨Z543,Z4777,Z543,Z543⟩,⟨Z1411,Z5572,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7216,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3594⟩,⟨⟨(R u14 Z778 14),Z4947,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5801,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2522,(R (R Z7440 u55 55) u80 80),Z2522,Z2522⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4008,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4978,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1613 64),(R Z6042 u80 80),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2604 113),(R (R Z7484 u55 55) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,Z4272,Z184,Z184⟩,⟨(R Z1037 u88 88),Z5249,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6550 u54 54),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 Z3028 124),(R (R Z7806 u40 40) u52 52),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u24 Z370 24),Z4552,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1287 93),Z5455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R Z6909 u40 40),Z2189,Z2189⟩,Z3417⟩,⟨⟨Z570,Z4825,Z570,Z570⟩,⟨(R u124 Z1443 124),Z5632,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2383 45),(R (R Z7278 u52 52) u54 54),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6174 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7553 u52 52) u55 55),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z4376,Z244,Z244⟩,⟨(R u24 Z1107 24),Z5284,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1962,(R Z6683 u54 54),Z1962,Z1962⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u65 Z447 65),Z4652,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5502,Z1342,Z1342⟩,⟨Z2231,(R (R Z7158 u52 52) u54 54),Z2231,Z2231⟩,Z3467⟩,⟨⟨Z605,Z4859,Z605,Z605⟩,⟨(R u124 Z1459 124),Z5675,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2435,(R Z7358 u55 55),Z2435,Z2435⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z969,Z5196,Z969,Z969⟩,⟨Z1789,(R Z6310 u80 80),Z1789,Z1789⟩,⟨(R (R Z2837 u103 103) u120 120),Z7694,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4447,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1194,Z5357,Z1194,Z1194⟩,⟨(R (R u39 Z2003 39) u55 55),(R Z6774 u54 54),(R (R u39 Z2003 39) u55 55),(R (R u39 Z2003 39) u55 55)⟩,(R Z3237 u55 55)⟩,⟨⟨Z513,Z4739,Z513,Z513⟩,⟨Z1377,Z5536,Z1377,Z1377⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7194 u40 40) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3563⟩,⟨⟨(R Z745 u13 13),Z4926,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5732,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2509 113),(R (R Z7407 u55 55) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3842⟩⟩,⟨⟨⟨Z159,Z4226,Z159,Z159⟩,⟨Z997,Z5224,Z997,Z997⟩,⟨(R u108 Z1852 108),Z6406,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2976 124),(R (R Z7744 u40 40) u55 55),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z347,Z4512,Z347,Z347⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5426,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2156,(R Z6833 u52 52),Z2156,Z2156⟩,Z3326⟩,⟨⟨Z548,Z4784,Z548,Z548⟩,⟨Z1415,Z5589,Z1415,Z1415⟩,⟨(R u109 Z2324 109),Z7239,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩,⟨⟨Z783,Z4954,Z783,Z783⟩,⟨(R u29 Z1565 29),Z5846,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z7447 u52 52) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u14 Z788 14),Z4960,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨(R u93 Z1580 93),Z5966,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R (R Z7456 u54 54) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,Z4235,Z164,Z164⟩,⟨Z1017,Z5230,Z1017,Z1017⟩,⟨Z1857,(R Z6430 u54 54),Z1857,Z1857⟩,⟨(R u124 Z2987 124),(R (R Z7770 u40 40) u52 52),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4527,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5436,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u108 Z2164 108),(R (R Z6857 u40 40) u52 52),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3351⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨Z1424,Z5601,Z1424,Z1424⟩,⟨(R u45 Z2331 45),Z7246,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4986,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6082 u54 54),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z7516 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z190,Z4296,Z190,Z190⟩,⟨(R u29 Z1044 29),Z5262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R Z6606 u40 40) u52 52),Z1931,Z1931⟩,⟨(R u124 Z3033 124),(R (R Z7835 u52 52) u54 54),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4568,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨(R Z2211 u44 44),(R (R Z7010 u40 40) u52 52),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3451⟩,⟨⟨Z579,Z4837,Z579,Z579⟩,⟨(R u124 Z1448 124),Z5653,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2394 45),(R Z7296 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5022,Z932,Z932⟩,⟨Z1729,(R Z6210 u52 52),Z1729,Z1729⟩,⟨(R u126 Z2769 126),(R Z7582 u52 52),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4418,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1144 u88 88),Z5313,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z6749 u80 80),Z1969,Z1969⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u14 Z478 14),Z4674,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨(R u108 Z2273 108),Z7177,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4883,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5697,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7374 u40 40),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4196,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z983,Z5203,Z983,Z983⟩,⟨(R Z1817 u103 103),(R (R Z6326 u52 52) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z7706 u40 40) u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4468,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1199 u88 88),Z5372,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6785 u40 40) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z528,Z4746,Z528,Z528⟩,⟨Z1394,Z5550,Z1394,Z1394⟩,⟨(R u45 Z2304 45),(R Z7200 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3578⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5746,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2514 113),(R (R Z7417 u52 52) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u14 Z792 14),Z4967,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u93 Z1590 93),Z5986,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7464 u40 40) u55 55) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z4252,Z172,Z172⟩,⟨Z1024,Z5238,Z1024,Z1024⟩,⟨(R u108 Z1861 108),Z6498,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z3011,(R (R Z7782 u52 52) u54 54),Z3011,Z3011⟩⟩,⟨⟨(R u24 Z356 24),Z4532,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5443,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u108 Z2174 108),(R (R Z6874 u54 54) u55 55),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3357⟩,⟨⟨Z562,Z4808,Z562,Z562⟩,⟨(R Z1435 u60 60),Z5608,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7255,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4047,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z4993,Z906,Z906⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6126,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u124 Z2669 124),(R Z7535 u55 55),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4332,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z5270,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z6654 u52 52) u54 54),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3042,(R Z7846 u54 54),Z3042,Z3042⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4598,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1325,Z5476,Z1325,Z1325⟩,⟨(R u108 Z2217 108),(R Z7029 u54 54),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3456⟩,⟨⟨(R Z591 u44 44),Z4844,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u124 Z1452 124),Z5658,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2398 45),(R (R Z7303 u55 55) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z5036,Z941,Z941⟩,⟨Z1759,Z6242,Z1759,Z1759⟩,⟨(R u126 Z2780 126),(R (R Z7606 u40 40) u52 52),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z285,Z4427,Z285,Z285⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨Z1975,(R Z6756 u40 40),Z1975,Z1975⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z506 u78 78),Z4706,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7182 u52 52),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3500⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4893,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u93 Z1487 93),Z5711,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z7390 u54 54),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z5212,Z988,Z988⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6343 u80 80),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R Z2942 u125 125),(R (R Z7718 u52 52) u54 54),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z328,Z4476,Z328,Z328⟩,⟨(R u24 Z1204 24),Z5397,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2084 45),(R Z6791 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z537,Z4770,Z537,Z537⟩,⟨Z1408,Z5566,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z7207 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3587⟩,⟨⟨(R Z773 u80 80),Z4941,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5782,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2518 113),(R (R Z7436 u40 40) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z4972,Z796,Z796⟩,⟨(R u93 Z1594 93),(R Z6014 u55 55),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),(R (R Z7477 u52 52) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,Z4264,Z179,Z179⟩,⟨Z1031,Z5246,Z1031,Z1031⟩,⟨Z1867,(R Z6518 u55 55),Z1867,Z1867⟩,⟨(R Z3023 u60 60),(R (R (R Z7803 u40 40) u52 52) u54 54),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z364,Z4536,Z364,Z364⟩,⟨(R u29 Z1255 29),Z5449,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z6906,Z2180,Z2180⟩,Z3382⟩,⟨⟨Z566,Z4819,Z566,Z566⟩,⟨Z1440,Z5618,Z1440,Z1440⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7266 u40 40) u52 52),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,Z5003,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6150 u54 54),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7543 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4351,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1096 24),Z5278,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1957,(R (R Z6674 u54 54) u55 55),Z1957,Z1957⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z440 65),Z4620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z5493,Z1330,Z1330⟩,⟨(R u108 Z2223 108),(R Z7137 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3463⟩,⟨⟨Z599,Z4853,Z599,Z599⟩,⟨Z1456,Z5667,Z1456,Z1456⟩,⟨(R u109 Z2420 109),(R Z7347 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z962,Z5046,Z962,Z962⟩,⟨Z1763,(R Z6294 u80 80),Z1763,Z1763⟩,⟨(R (R Z2834 u103 103) u120 120),Z7688,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4442,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1190,Z5347,Z1190,Z1190⟩,⟨(R (R (R u39 Z2000 39) u40 40) u55 55),(R Z6764 u80 80),(R (R (R u39 Z2000 39) u40 40) u55 55),(R (R (R u39 Z2000 39) u40 40) u55 55)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R Z510 u78 78),Z4736,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,Z5532,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7191 u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3506⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4923,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1493 93),Z5719,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7401 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩⟩,⟨⟨⟨Z139,Z4212,Z139,Z139⟩,⟨Z992,Z5217,Z992,Z992⟩,⟨(R u108 Z1849 108),(R Z6378 u52 52),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2970 u60 60),(R Z7733 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5411,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2133,(R Z6810 u40 40),Z2133,Z2133⟩,Z3319⟩,⟨⟨Z544,Z4778,Z544,Z544⟩,⟨Z1412,Z5576,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z7221 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3595⟩,⟨⟨(R u14 Z779 14),Z4951,(R u14 Z779 14),(R u14 Z779 14)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R Z7441 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1623 24),Z6050,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2605 113),(R Z7486 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z4276,Z185,Z185⟩,⟨(R Z1038 u88 88),Z5253,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),Z6562,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z3029 124),(R (R Z7810 u40 40) u54 54),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z380,Z4556,Z380,Z380⟩,⟨(R u93 Z1292 93),Z5457,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2204,(R (R Z6938 u40 40) u80 80),Z2204,Z2204⟩,Z3422⟩,⟨⟨Z571,Z4827,Z571,Z571⟩,⟨Z1444,Z5633,Z1444,Z1444⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7279 u52 52) u55 55),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5011,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6175 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7557 u54 54) u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4378,Z247,Z247⟩,⟨Z1127,Z5297,Z1127,Z1127⟩,⟨Z1963,(R Z6694 u55 55),Z1963,Z1963⟩,(R u124 Z3087 124)⟩,⟨⟨Z459,Z4654,Z459,Z459⟩,⟨Z1347,Z5510,Z1347,Z1347⟩,⟨Z2235,(R (R Z7159 u52 52) u55 55),Z2235,Z2235⟩,Z3469⟩,⟨⟨(R u108 Z606 108),Z4863,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1460,Z5679,Z1460,Z1460⟩,⟨(R u64 Z2451 64),(R Z7362 u40 40),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z971,Z5197,Z971,Z971⟩,⟨(R Z1812 u103 103),(R Z6314 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7695,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R Z1195 u88 88),Z5358,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2069,(R Z6779 u80 80),Z2069,Z2069⟩,Z3254⟩,⟨⟨Z518,Z4740,Z518,Z518⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨(R u108 Z2290 108),(R (R Z7196 u52 52) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3564⟩,⟨⟨(R Z746 u13 13),Z4927,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z7408 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3843⟩⟩,⟨⟨⟨Z160,Z4227,Z160,Z160⟩,⟨(R u24 Z1000 24),Z5225,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 Z1853 108),Z6410,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2979 126),(R (R Z7754 u52 52) u54 54),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4514,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1212 24),Z5430,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2157 u44 44),Z6836,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3328⟩,⟨⟨Z550,Z4785,Z550,Z550⟩,⟨Z1416,Z5593,Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z7240 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3632⟩,⟨⟨Z784,Z4955,Z784,Z784⟩,⟨(R u29 Z1566 29),Z5856,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R Z7450 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25643 ok25643)
