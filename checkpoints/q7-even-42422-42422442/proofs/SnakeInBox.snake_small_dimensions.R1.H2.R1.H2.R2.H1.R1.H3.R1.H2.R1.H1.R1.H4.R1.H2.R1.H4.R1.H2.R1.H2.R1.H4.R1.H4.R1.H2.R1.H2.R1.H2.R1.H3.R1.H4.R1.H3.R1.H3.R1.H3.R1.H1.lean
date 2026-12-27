import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s41475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753999134904) (lf 91268994875406) (lf 57349)) (node (lf 8191210140077751713934) (lf 783715955963707422) (lf 135255500439656) (lf 8191210140077751713934)) (node (lf 516157) (lf 9371846795140289593372) (lf 516157) (lf 516157)) (node (lf 103367511432038389123694614) (lf 936833944576983060) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 4899151881) (lf 3178789) (lf 6789194535126662774806) (lf 4899151881)) (node (lf 12416589989) (lf 963869282075697204) (lf 12416589989) (lf 12416589989)) (node (lf 9371810785588483047582) (lf 6641611587432091074604) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827031) (lf 1071953478740197424) (lf 1827031) (lf 1827031))) (node (node (lf 401421) (lf 3359063) (lf 8781587019075087368230) (lf 401421)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 7527136372163099492404) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1107999867945271376) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615985504407) (lf 734172511369134104) (lf 1153035866164822072) (lf 100615985504407)) (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730767) (lf 882790748243132424) (lf 16040730767) (lf 16040730767)) (node (lf 7449976937) (lf 7674728314962298044424) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1204363) (lf 1720444884563509310) (lf 9002893891570336563214) (lf 1204363)) (node (lf 794649) (lf 954849988058832926) (lf 1153052362329145452) (lf 794649)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 1130538756467507222) (lf 778323) (lf 778323))) (node (node (lf 11476787339) (lf 3359023) (lf 1153035863883120662) (lf 11476787339)) (node (lf 3154485291) (lf 1008906383028650038) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1130537659237564472) (lf 843877) (lf 843877))) (node (node (lf 1220629) (lf 3490145) (lf 9002839867066505691184) (lf 1220629)) (node (lf 8781442908838841073806) (lf 9371648634557661675544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 8265006136212335362102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1130537662458789992) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 878307490654584856) (lf 8560181070686570725444) (lf 1253401)) (node (lf 65424767508503) (lf 7526983236581629083676) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 1130538755527983112) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1153052355618258952) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 6789077440436839301140) (lf 9463472261)) (node (lf 11611185285) (lf 864785690951942188) (lf 11611185285) (lf 11611185285)) (node (lf 499765) (lf 7527082316872943042590) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 792724804284579878) (lf 1728667) (lf 1728667))) (node (node (lf 112711552966797) (lf 3391803) (lf 107763145932836) (lf 112711552966797)) (node (lf 26941055082509) (lf 963875884313002048) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 8265105209906579554348) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283))) (node (node (lf 117110136283283) (lf 3285391) (lf 114361021104176) (lf 117110136283283)) (node (lf 106114751783085) (lf 7895981166252251250712) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122707067016) (lf 711654507528044572) (lf 1153049061109858372) (lf 84122707067016)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309199059) (lf 1044920335097200652) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1153012773467504652) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764852231) (lf 3408145) (lf 108861583835156) (lf 4764852231)) (node (lf 11745419399) (lf 864786790463569966) (lf 11745419399) (lf 11745419399)) (node (lf 4228309039) (lf 8265006123018195828766) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1130538757541249062) (lf 15101304989) (lf 15101304989))) (node (node (lf 10671480967) (lf 3375433) (lf 96768163708966) (lf 10671480967)) (node (lf 103915728511117) (lf 954875276826345539) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 7822284274044454305838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 9003074054247129382960) (lf 7822230220957885309060)) (node (lf 64325255864371) (lf 9371756720948718764056) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323533) (lf 9371954907919625748556) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 7231862342004387381256) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 121506572181645) (lf 918823944650850332) (lf 130855843250256) (lf 121506572181645)) (node (lf 12953526455) (lf 7379517370382741323804) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206597) (lf 1130511268139532302) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 1153029266142167052) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 548871) (lf 2089211) (lf 7674638246268285353998) (lf 548871)) (node (lf 6509813789) (lf 878300893987373086) (lf 135255768875116) (lf 6509813789)) (node (lf 516139) (lf 9371864809538799108124) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 1130538756333289492) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 13490004103) (lf 3309861) (lf 1153018271696814102) (lf 13490004103)) (node (lf 15637880997) (lf 1144013272338382900) (lf 15637880997) (lf 15637880997)) (node (lf 141300197744825) (lf 7895990184446622285868) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 1130538758212337712) (lf 1826975) (lf 1826975))) (node (node (lf 663561) (lf 3490135) (lf 130853024677926) (lf 663561)) (node (lf 91277957943850287122169894) (lf 1144037463741677664) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455614661) (lf 9371810779537410097204) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 16846225512) (lf 6912794663) (lf 6912794663))) (node (node (lf 118209782161559) (lf 711652308504789016) (lf 134152767569976) (lf 118209782161559)) (node (lf 134702322458773) (lf 9371864807339775852568) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040845511) (lf 936833943771676680) (lf 16040845511) (lf 16040845511)) (node (lf 7449944113) (lf 1153030365385375752) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 1597587) (lf 140204310388927) (lf 8707800029585975410702) (lf 1597587)) (node (lf 1351843) (lf 1008893184392323102) (lf 1351843) (lf 1351843)) (node (lf 2056371) (lf 9371720695450234617886) (lf 2056371) (lf 2056371)) (node (lf 12765570287955020955674) (lf 1130494776941264932) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 3020005387) (lf 3506479) (lf 17181098006) (lf 3020005387)) (node (lf 7181033515) (lf 1144014369366499382) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 891820483057057819) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46731190542357) (lf 3228003) (lf 7674728336952530599984) (lf 46731190542357)) (node (lf 1450033) (lf 6715326495137909162008) (lf 1450033) (lf 1450033)) (node (lf 1679563) (lf 9371846809433940754486) (lf 1679563) (lf 1679563)) (node (lf 1908967) (lf 1130534364192292972) (lf 1908967) (lf 1908967))) (node (node (lf 1677910025) (lf 918841536568459288) (lf 114362363281476) (lf 1677910025)) (node (lf 93694038668630720082395158) (lf 9371657643955939688476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 698139315498287116) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 78074720927756) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7231916391796985692180) (lf 10000375941)) (node (lf 15369281669) (lf 918841537910636588) (lf 15369281669) (lf 15369281669)) (node (lf 12953559221) (lf 9371756724247253647390) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707914) (lf 3375425) (lf 129753378816036) (lf 918828892453707914)) (node (lf 90671650296583557193433100) (lf 1008911876090257472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 7527082325669036064814) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1130537660042870852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190661) (lf 3482023) (lf 9002947953457562779696) (lf 99516071190661)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 9371900858127027437632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893029) (lf 9002650693891923230728) (lf 893029) (lf 893029))) (node (node (lf 101165338624136) (lf 783715955829489692) (lf 8707800060372300988486) (lf 101165338624136)) (node (lf 35737953558581) (lf 7822203199355556839452) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929188018558074372242) (lf 1071941932861472780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 8707655913298387664908) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 127553281785876) (lf 9597689991)) (node (lf 127005875364007) (lf 954870335063883822) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341871) (lf 8265042151815214858270) (lf 8523341871) (lf 8523341871)) (node (lf 1008927826794610844) (lf 882802294390292528) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1006739465) (lf 3293515) (lf 9076590809066900946982) (lf 1006739465)) (node (lf 130304812884133) (lf 1008918473160097859) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503909063) (lf 8265042160611307880494) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 140750776483867) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836387863) (lf 3473789) (lf 1153056756349190192) (lf 47830836387863)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 91268592222216) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282651873420) (lf 954848888547205148) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 1515703) (lf 8264961085922410414108) (lf 1515703) (lf 1515703)) (node (lf 990909030104334484) (lf 1130531059349127182) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372058511608756486326) (lf 114358605185036) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138821) (lf 208914994790492) (lf 8781442890692871716878) (lf 1138821)) (node (lf 532511) (lf 864777994370547742) (lf 17181818990) (lf 532511)) (node (lf 11584834534455200006170) (lf 8265105201110486532124) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 999917328870719638) (lf 1130512368188047382) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13490135177) (lf 3227943) (lf 8560117995003019984918) (lf 13490135177)) (node (lf 15637880969) (lf 864791188510081078) (lf 15637880969) (lf 15637880969)) (node (lf 141300197695665) (lf 7527082324569524437036) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 1130512370469748792) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 8707908129171172032550) (lf 82814444134824463330082835)) (node (lf 97318524510375) (lf 6641530511643681980440) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 8265060178308352278580) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 16846323828) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 878296495538143256) (lf 8781695115361749106744) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 9371909843336049639448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999913480043151502) (lf 1044920334828765192) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315529777) (lf 127552476479496) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 129751902421006) (lf 1409359877)) (node (lf 1351717) (lf 1144003926154002462) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 7379481342685233922078) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3408183) (lf 91270471270436) (lf 42334217805837)) (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 936856485035114564) (lf 1876163) (lf 1876163))) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 8781532981377116962864) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 7822131139562495524888) (lf 4362477615) (lf 4362477615)) (node (lf 1663115) (lf 9371954895824997842998) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 1130538762373087342) (lf 1925227) (lf 1925227))) (node (node (lf 3825410069) (lf 963853888912908312) (lf 9076734940747651481668) (lf 3825410069)) (node (lf 135802102669491) (lf 7084324429206577840156) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432137) (lf 792718755963994124) (lf 14027432137) (lf 14027432137)) (node (lf 7852679253) (lf 82472767504396) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 1153018271562596372) (lf 13221666949)) (node (lf 1368103) (lf 1008900880973979692) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 7822239229252087496734) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 11141341222) (lf 6241820749) (lf 6241820749))) (node (node (lf 2080497671) (lf 3547567) (lf 17181212708) (lf 2080497671)) (node (lf 90673421238059478307602444) (lf 1144021520621748288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 7084369475098456277038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 936857584546742342) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670533) (lf 3162487) (lf 130853695766576) (lf 117108525670533)) (node (lf 12148170899) (lf 7822203197156533583896) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 8265060189303468556360) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 81372987424776) (lf 7315497005) (lf 7315497005))) (node (node (lf 1286299) (lf 819744752848519196) (lf 130855172161606) (lf 1286299)) (node (lf 1405158271937331252) (lf 6715425576528734748700) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390070) (lf 7674674273965792755724) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 1153049057888632852) (lf 10134610055)) (node (lf 11208532105) (lf 1008913530592428078) (lf 11208532105) (lf 11208532105)) (node (lf 12953575583) (lf 8265060166213724373022) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 936845489918836784) (lf 6510338079) (lf 6510338079))) (node (node (lf 122889) (lf 3440973) (lf 7305793449980110340134) (lf 122889)) (node (lf 8707655931444491223180) (lf 963886874261880899) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 9371900848231422787630) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1044949473161969744) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 3383707) (lf 9076680890955053170744) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 7822284261949826400280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027415751) (lf 1130485978969063432) (lf 14027415751) (lf 14027415751)) (node (lf 17114718443) (lf 8707655911099364409352) (lf 17114718443) (lf 17114718443))) (node (node (lf 6375596055) (lf 1008892084880695324) (lf 1153051260938453072) (lf 6375596055)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653250196) (lf 1130534357884059662) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001705) (lf 129751768203276) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1138823) (lf 1711431637323710524) (lf 7305793436785970806798) (lf 1138823)) (node (lf 532509) (lf 900827138461597726) (lf 8781713156148537688168) (lf 532509)) (node (lf 1548443) (lf 6641602572536254922782) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 5033271307) (lf 3375405) (lf 107762206408726) (lf 5033271307)) (node (lf 1044936279761125512) (lf 918834390481076278) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1153027620231151792) (lf 7084369473998944649260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 16845832248) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 12013723795) (lf 3375457) (lf 101166881374256) (lf 12013723795)) (node (lf 131403384971407) (lf 7526974227183351070744) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 2097403) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 810731500307120152) (lf 1153052358839484472) (lf 7896026205551489900690)) (node (lf 31339772796967) (lf 6641539521041959993372) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071978770662473870) (lf 1071941932593037320) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657385143260282928) (lf 135249057988616) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 4630618117) (lf 17248821441) (lf 8707908115977032499214) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 878297596391964716) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575901) (lf 8264925058224903012382) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415))) (node (node (lf 112711552835723) (lf 3211577) (lf 1153018272636338212) (lf 112711552835723)) (node (lf 1417261) (lf 918841539252813888) (lf 1417261) (lf 1417261)) (node (lf 46734143692805) (lf 8265060173910305767468) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 16845930564) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190675) (lf 3342697) (lf 108863462883376) (lf 99516071190675)) (node (lf 4362477613) (lf 6420241640352802766872) (lf 4362477613) (lf 4362477613)) (node (lf 59928551710733) (lf 8265042170506912530496) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164705535279146) (lf 6493884492663606050824) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 101715094462613) (lf 1144003925751349272) (lf 130855037943876) (lf 101715094462613)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159329734856) (lf 936833944040112140) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 8707601870102859120652) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1543577607) (lf 3326217) (lf 1153022669609173012) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 1144021519279570988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592311) (lf 7379562407478526738462) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911371) (lf 3162439) (lf 6789194543922755797030) (lf 96217938911371)) (node (lf 130303739125925) (lf 1008916274136809539) (lf 130303739125925) (lf 130303739125925)) (node (lf 56630687899719) (lf 8264961095818015064110) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 16845946950) (lf 7852564549) (lf 7852564549))) (node (node (lf 7822122132367603810436) (lf 3342711) (lf 8707908134668730171440) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 7084360455804573614104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 9371954905720602493000) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233580) (lf 6789077433839769534472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1286173) (lf 864776894858919964) (lf 1153051260267364422) (lf 1286173)) (node (lf 106115288719541) (lf 7896017197248293535772) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726246480931749908) (lf 1130494775464869902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880247) (lf 7674728317161321299980) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 90170020102166) (lf 13355901063)) (node (lf 15637815463) (lf 900818892459933748) (lf 15637815463) (lf 15637815463)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 1130531061630828592) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436219407) (lf 3375445) (lf 108862791794726) (lf 5436219407)) (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 7379517383576880857140) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1071971070926241872) (lf 7986815079) (lf 7986815079))) (node (node (lf 87421443301523) (lf 3506559) (lf 114361557975096) (lf 87421443301523)) (node (lf 134702322573477) (lf 7527172385566955733016) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040730823) (lf 1130494775062216712) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 7674674271766769500168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 855771350710796430) (lf 1144003926019784732) (lf 1153056758496673872) (lf 855771350710796430)) (node (lf 12953526425) (lf 7527172387765978988572) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672326) (lf 1130494775867523092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985273) (lf 1153051256375050252) (lf 17248985273) (lf 17248985273)))))) (node (node (node (node (node (lf 155653) (lf 135256306679992) (lf 6789194530728616263694) (lf 155653)) (node (lf 2080612377) (lf 878297595452440606) (lf 17181769832) (lf 2080612377)) (node (lf 499755) (lf 7822338307344378200092) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 16845537300) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9740205143286557491204) (lf 3195173) (lf 96767089967126) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 1008905283517022260) (lf 11879620745) (lf 11879620745)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130534360165761072) (lf 17114587351) (lf 17114587351))) (node (node (lf 663565) (lf 3408215) (lf 1153035864956862502) (lf 663565)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 7822284277342989189172) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1130538760359821392) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171548823) (lf 702645109250031640) (lf 127555697705016) (lf 118208171548823)) (node (lf 134702591025301) (lf 7822338305145354944536) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681671) (lf 1130511267736879112) (lf 16040681671) (lf 16040681671)) (node (lf 7449976913) (lf 107761266884616) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1335435) (lf 1720444884026638398) (lf 1153029266276384782) (lf 1335435)) (node (lf 794689) (lf 954870333990141982) (lf 794689) (lf 794689)) (node (lf 2056383) (lf 7822194193255813709854) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 140747891458070) (lf 778315) (lf 778315))) (node (node (lf 13624270987) (lf 3408175) (lf 127553416003606) (lf 13624270987)) (node (lf 3020251147) (lf 1008906378532118582) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1107986673805738040) (lf 942181) (lf 942181))) (node (node (lf 29139004465171) (lf 3514795) (lf 9076626843361478115376) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 6346391613663047041048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 9371810780636921724982) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274569) (lf 1130538761970434152) (lf 7047274569) (lf 7047274569))) (node (node (lf 1677910037) (lf 900827138058944536) (lf 9002902928456405270596) (lf 1677910037)) (node (lf 30239992635415) (lf 7822131141761518780444) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 140747891343368) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1153055654153191432) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 82473304375316) (lf 10000343173)) (node (lf 15369347237) (lf 878307491996762156) (lf 15369347237) (lf 15369347237)) (node (lf 4094009373) (lf 7822230222052832739358) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130500274633703462) (lf 2056395) (lf 2056395))) (node (node (lf 774704907278172292) (lf 3473723) (lf 108862657576996) (lf 774704907278172292)) (node (lf 59926672416805) (lf 963875879145463872) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657349) (lf 3375473) (lf 8560226095687728234544) (lf 86321931657349)) (node (lf 12953460911) (lf 8264916047727113371672) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114947140) (lf 9371864829330008408128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1152998479547695112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101165338640532) (lf 878288799225069596) (lf 9003074065242245660740) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1130531059214909452) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 6789194529629104635916) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 1153030366190682132) (lf 2617434119)) (node (lf 15503581351) (lf 900827139535339566) (lf 15503581351) (lf 15503581351)) (node (lf 4228309023) (lf 9371810767442782191646) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 140754334040102) (lf 14832804045) (lf 14832804045))) (node (node (lf 11745222791) (lf 3408201) (lf 8560081975002093977638) (lf 11745222791)) (node (lf 130304812916909) (lf 963882476215304259) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504384708614) (lf 7896071250339426730030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237015) (lf 3391869) (lf 1153051258790969392) (lf 1237015)) (node (lf 64324987412517) (lf 7084369463003828371480) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629957) (lf 9371954912317672259668) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 846763051944411276) (lf 918820090991370268) (lf 134154378182736) (lf 846763051944411276)) (node (lf 106115288719513) (lf 7527091322972686172188) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510330671253) (lf 1130512367651176462) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7674737324360576057356) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155659) (lf 2056435) (lf 96766553096206) (lf 155659)) (node (lf 253977) (lf 819744752982736926) (lf 17181802604) (lf 253977)) (node (lf 516123) (lf 7896161312436369653788) (lf 516123) (lf 516123)) (node (lf 135804653068439) (lf 1130494776001740822) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 10268778629) (lf 3326245) (lf 7231952421693516349462) (lf 10268778629)) (node (lf 15637717129) (lf 1144013269854871604) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744817) (lf 8264925065921484406828) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587295) (lf 140749299908635) (lf 17114587295) (lf 17114587295))) (node (node (lf 5436219401) (lf 3539287) (lf 134151559610406) (lf 5436219401)) (node (lf 91277957880799342247591950) (lf 5829873772398985314328) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147973) (lf 7822320306140008218676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 15838961772) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488019) (lf 878288798956634136) (lf 135252279214136) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 8265096191712208519192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966907023) (lf 9127026696) (lf 14966907023) (lf 14966907023)) (node (lf 7449747505) (lf 114358336749576) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106334) (lf 8781587005880947834894) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008895937332641822) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 6641611579735509680158) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 792723704772952100) (lf 1827037) (lf 1827037))) (node (node (lf 3020136461) (lf 3391797) (lf 8781713111068560949270) (lf 3020136461)) (node (lf 11745468587) (lf 900825483422728227) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3260771) (lf 107763951239216) (lf 46732801155093)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 7896125297933001785398) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 1130537662727225452) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410071) (lf 954852741401444376) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 6420241642551826022428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 1130484879725854732) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 8707502790911056789516) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 96766955749396) (lf 11074117765)) (node (lf 99517413499013) (lf 954870334929666092) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 7084369466302363254814) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3408193) (lf 130852890460196) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 1008913531800387648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377182341) (lf 7822230230848925761582) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1107993270875504708) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235077) (lf 3539313) (lf 1153035865627951152) (lf 117108257235077)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 8265105220901695832128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893005) (lf 1152999579059339272) (lf 893005) (lf 893005))) (node (node (lf 237595) (lf 878297595318222876) (lf 1153035867104346182) (lf 237595)) (node (lf 31339772813337) (lf 7895990175650529263644) (lf 31339772813337) (lf 31339772813337)) (node (lf 1744981) (lf 1130534357749841932) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 8781442889593360089100) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 10134560903) (lf 3277079) (lf 129752305074196) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1008901980485435427) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 9371846796239801221150) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911))) (node (node (lf 122893) (lf 3342667) (lf 1153018272770555942) (lf 122893)) (node (lf 130303739076749) (lf 1008918479804039244) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430036103) (lf 9371846805035894243374) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447000599) (lf 3506557) (lf 7305793459875714990136) (lf 47832447000599)) (node (lf 64325255864341) (lf 9371765728147973521432) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 1153012773199069192) (lf 7449927727) (lf 7449927727))) (node (node (lf 8117414155484147122316) (lf 963859940924637212) (lf 8781695128555888640080) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 9371765730346996776988) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364884) (lf 1062934733740933134) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001717) (lf 8707800028486463782924) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1204357) (lf 208914994790460) (lf 1153018271159943182) (lf 1204357)) (node (lf 794655) (lf 878307491057238046) (lf 135256305746036) (lf 794655)) (node (lf 1564861) (lf 9371909845535072895004) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 936833944711200790) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 900803497552822404) (lf 3260711) (lf 8707691947592964833302) (lf 900803497552822404)) (node (lf 828759099600830600) (lf 878307492667850806) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 869299194305118384) (lf 7822230229749414133804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345474257) (lf 936849887965347896) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10134659219) (lf 3473755) (lf 1153051258119880742) (lf 10134659219)) (node (lf 97318524477583) (lf 6715317487938654404632) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 9371864822732938641460) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 16509747227) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 783715955561054232) (lf 1153049060304551992) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 9371954879332323426328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071971074081079438) (lf 1130531058946473992) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047094321) (lf 129751499767816) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2483101701) (lf 17249067233) (lf 130851414065166) (lf 2483101701)) (node (lf 29140078338053) (lf 1144001175226966046) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548349) (lf 7527055295275178770462) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 6789194542823244169252) (lf 81000834017453136196747268)) (node (lf 15772016811) (lf 918839882200645667) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 9371846803936382615596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1130517868833275972) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840616371656237074) (lf 3211625) (lf 9002893910262034235440) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 7895918115857467949080) (lf 4362477615) (lf 4362477615)) (node (lf 15772246155) (lf 7527172407557188288576) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 140754334629998) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 1008895936929988632) (lf 1153035866970128452) (lf 31337759285257)) (node (lf 135802505339063) (lf 7379472334386467536924) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 882790748511567884) (lf 15101206733) (lf 15101206733)) (node (lf 7852679221) (lf 9002686724887965515788) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 7674674278363839266836) (lf 13221798021)) (node (lf 30239724199943) (lf 1008913530458210348) (lf 30239724199943) (lf 30239724199943)) (node (lf 12684992669) (lf 7896026205547059920926) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 16845684774) (lf 761941) (lf 761941))) (node (node (lf 3154239495) (lf 3195205) (lf 8707908128071660404772) (lf 3154239495)) (node (lf 97318390292645) (lf 918844288233209928) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1130517868967493702) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136348821) (lf 3211639) (lf 134152230699056) (lf 117110136348821)) (node (lf 16308936883) (lf 7895990173451506008088) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 8707529810309797806088) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1302683) (lf 819740898585133084) (lf 134153707094086) (lf 1302683)) (node (lf 1405154423445291032) (lf 7084360458003596869660) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12544308438262509879364) (lf 140747891376140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798700558169410289718) (lf 8707691942095406694412) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 9003074038853966594068) (lf 11208351879)) (node (lf 15637733541) (lf 819754099167117364) (lf 15637733541) (lf 15637733541)) (node (lf 17114341567) (lf 9371864810638310735902) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 1130517867491098672) (lf 8523604055) (lf 8523604055))) (node (node (lf 3288457225) (lf 3457357) (lf 7674728331454972461094) (lf 3288457225)) (node (lf 8707709976289488486540) (lf 963886881576763476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1130531063778312272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47832446984199) (lf 3408255) (lf 1153029269094957112) (lf 47832446984199)) (node (lf 93091568025196665124454420) (lf 7896071238244798824472) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040730827) (lf 738675560167014408) (lf 16040730827) (lf 16040730827)) (node (lf 140203773485231) (lf 8781442887394336833544) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6375596047) (lf 1008895937198424092) (lf 9003083079038570184784) (lf 6375596047)) (node (lf 12416622745) (lf 7896071240443822080028) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1130538755930636302) (lf 1761367) (lf 1761367)) (node (lf 17249001657) (lf 130851279847436) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 7674728318260832927758) (lf 1204359)) (node (lf 794653) (lf 918823944785068062) (lf 9003074085033454960744) (lf 794653)) (node (lf 2056381) (lf 6715389548831227346974) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130533258909286422) (lf 778333) (lf 778333))) (node (node (lf 9597722763) (lf 3391789) (lf 108861718052886) (lf 9597722763)) (node (lf 1044936280432230536) (lf 918834384642531382) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1153027620231119024) (lf 7379517379178834346028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 1130531062167699512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161207443) (lf 3408225) (lf 8560118009296671146032) (lf 14161207443)) (node (lf 131403384938639) (lf 7822122132363240767512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 7379562420672666271798) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1062977065811017832) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 819738699561877528) (lf 1153055657374416952) (lf 7896026202252887867526)) (node (lf 31339772796951) (lf 6715326497336932417564) (lf 31339772796951) (lf 31339772796951)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 17180983304) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 2483200005) (lf 141304291655872) (lf 8781713106670514438158) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 810742501865848876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532541) (lf 9371729702649489375262) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049477) (lf 3277113) (lf 101166076067876) (lf 95118293049477)) (node (lf 26941055131661) (lf 954868685058244672) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1044942876092203076) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235091) (lf 3457387) (lf 8707755012281399296048) (lf 117108257235091)) (node (lf 401453) (lf 7084324427007554584600) (lf 401453) (lf 401453)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462601) (lf 1143997876692082712) (lf 134153572876356) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 1130517865075179532) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 1153011673955860492) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 7305793440084505690132) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 810743601377476654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 761885) (lf 1071947981182058534) (lf 761885) (lf 761885))) (node (node (lf 10671480971) (lf 3211591) (lf 7231916401692590342182) (lf 10671480971)) (node (lf 103915728511141) (lf 1008916280780783688) (lf 103915728511141) (lf 103915728511141)) (node (lf 47833655336967) (lf 9371765740242601426990) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 1044943975603830854) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 8781695110963702595632) (lf 7822230220957885309074)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7305586267904576503816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946329101) (lf 878307490923020316) (lf 1153052359779008582) (lf 1946329101)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 792718756098211854) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783975) (lf 107761535320076) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 6494001593950499291158) (lf 13356032135)) (node (lf 12416508041) (lf 900827139937992756) (lf 12416508041) (lf 12416508041)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 1062946276330831899) (lf 1843423) (lf 1843423))) (node (node (lf 106505) (lf 3391829) (lf 8781541983078813581350) (lf 106505)) (node (lf 26941189316623) (lf 1144030866671910996) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130534362313244752) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 3539327) (lf 8560226100085774745656) (lf 100615582834835)) (node (lf 134702322573461) (lf 7822320290746845429784) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027382927) (lf 792718755695558664) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 101164197019656) (lf 16040911023) (lf 16040911023))) (node (node (lf 999886538786652302) (lf 1144000075715338268) (lf 129757942218856) (lf 999886538786652302)) (node (lf 1581241) (lf 7822320292945868685340) (lf 1581241) (lf 1581241)) (node (lf 12617996332616565440534) (lf 792714901499109396) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443580601) (lf 1153055654421626892) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 90119) (lf 140753999036600) (lf 7231916388498450808846) (lf 90119)) (node (lf 253981) (lf 810737553727979550) (lf 130857722298476) (lf 253981)) (node (lf 499739) (lf 7896125283639350624284) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 1071941933398343700) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 10268778631) (lf 3227941) (lf 8707655918795945803798) (lf 10268778631)) (node (lf 15637815461) (lf 1008905279020490804) (lf 15637815461) (lf 15637815461)) (node (lf 4362543153) (lf 7379481350381815316524) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 1098975073886666779) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219405) (lf 3424599) (lf 127554489745446) (lf 5436219405)) (node (lf 61026049777679) (lf 1144037461594194016) (lf 61026049777679) (lf 61026049777679)) (node (lf 12101424440460528091144) (lf 7896071253637961613364) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798663) (lf 140751448268880) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834823) (lf 878287699444989976) (lf 129754720993336) (lf 100615582834823)) (node (lf 103915996881045) (lf 7896125281440327368728) (lf 103915996881045) (lf 103915996881045)) (node (lf 13624729743) (lf 891797947497889800) (lf 13624729743) (lf 13624729743)) (node (lf 7449976881) (lf 1153029265873731592) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 1597579) (lf 14093884494345342271550) (lf 108861181181966) (lf 1597579)) (node (lf 303139) (lf 963857187447791646) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 140754333909014) (lf 778267) (lf 778267))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 129752439291926) (lf 7453250302387237781643)) (node (lf 7181017131) (lf 1008913531129298998) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1130538758749208632) (lf 827427) (lf 827427))) (node (node (lf 46732801122323) (lf 3162467) (lf 1153022671488221232) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 6420178589958019465240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 7527172402059630149686) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 1071986461069115419) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13745439023113) (lf 918823944382414872) (lf 9076689904751377694788) (lf 13745439023113)) (node (lf 65424633258023) (lf 7895918118056491204636) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510223437) (lf 140754333794312) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1153056753664835592) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8707538824106122330132) (lf 11074084997)) (node (lf 12148056197) (lf 900827139401121836) (lf 12148056197) (lf 12148056197)) (node (lf 499757) (lf 7896017198347805163550) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 1130504672680280102) (lf 1663131) (lf 1663131))) (node (node (lf 918820095354028164) (lf 3522875) (lf 114360215797796) (lf 918820095354028164)) (node (lf 59926672416781) (lf 963877535526600768) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111478853765) (lf 6715425586424339398702) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1130534361507938372) (lf 1990819) (lf 1990819))) (node (node (lf 99516339658901) (lf 3408241) (lf 8707800048277673082928) (lf 99516339658901)) (node (lf 12953460909) (lf 9371720692151699734552) (lf 12953460909) (lf 12953460909)) (node (lf 100344237589254090412032012) (lf 7896161332227578953792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613))) (node (node (lf 828746454143238280) (lf 774708756574732316) (lf 1153052359644790852) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 7379481341585722294300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 1062934733606715404) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 7674638245168773726220) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 3522833) (lf 114359142055956) (lf 4764917767)) (node (lf 12282290311) (lf 918829986596020270) (lf 12282290311) (lf 12282290311)) (node (lf 8523341879) (lf 7527172388865490616350) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 828759092217905179) (lf 14832803997) (lf 14832803997))) (node (node (lf 11745353871) (lf 3457353) (lf 8707655927592038826022) (lf 11745353871)) (node (lf 130304007577741) (lf 963882483530252364) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 8265006131814288850990) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445))) (node (node (lf 47830433718291) (lf 3416479) (lf 1153052358302613552) (lf 47830433718291)) (node (lf 64324987412501) (lf 7379517368183718068248) (lf 64324987412501) (lf 64324987412501)) (node (lf 121509793800333) (lf 9371954913417183887446) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735147) (lf 1153011673687425032) (lf 8523735147) (lf 8523735147))) (node (node (lf 990878240020267148) (lf 918841536836894748) (lf 135253889826896) (lf 990878240020267148)) (node (lf 12953526455) (lf 7822239228152575868956) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 1130517865209397262) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 108861046964236) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 8560081961807954444302) (lf 77978150488493595035746308)) (node (lf 4362330137) (lf 819741998096760862) (lf 134156391448686) (lf 4362330137)) (node (lf 417835) (lf 8265096193911231774748) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 1130500273559961622) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187370117) (lf 3162407) (lf 7674674279463350894614) (lf 110511187370117)) (node (lf 12416589961) (lf 1144021519816441908) (lf 12416589961) (lf 12416589961)) (node (lf 106115557171377) (lf 7084360466799689891884) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297))) (node (node (lf 663601) (lf 3359067) (lf 135251071254566) (lf 663601)) (node (lf 91277957943850287122169870) (lf 6346382606463792283672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 9371846808334429126708) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 16846258284) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532435) (lf 774708756306296856) (lf 17181376568) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 9371900836136794882072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040648847) (lf 10402988040) (lf 16040648847) (lf 16040648847)) (node (lf 7315726417) (lf 8707800026287440527368) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 1153035863346249742) (lf 1089541)) (node (lf 1400995) (lf 1008893184392585246) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 6715398556030482104350) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130500274499485732) (lf 1810643) (lf 1810643))) (node (node (lf 5167620109) (lf 3424565) (lf 1153051257046138902) (lf 5167620109)) (node (lf 11611234443) (lf 900825489529700416) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465157) (lf 3309923) (lf 8560172052492199690288) (lf 29139004465157)) (node (lf 3288719405) (lf 7379409281792660979736) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 8265060179407863906358) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 140753326931995) (lf 1908965) (lf 1908965))) (node (node (lf 31337759301641) (lf 954846689523949592) (lf 8707800059272789360708) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 6641602571436743295004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 663625) (lf 738675560435449868) (lf 663625) (lf 663625)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8707655917696434176020) (lf 13221601413)) (node (lf 125906229502117) (lf 963864884029186092) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 7379517371482252951582) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 936839992360697894) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707908) (lf 3473729) (lf 134151425392676) (lf 918828892453707908)) (node (lf 90673421184014633310388236) (lf 1144019869408149568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670172896167502018) (lf 8264952088618760306734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136316053) (lf 3195253) (lf 127555160834096) (lf 117110136316053)) (node (lf 7717969971) (lf 7379481339386699038744) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114897932) (lf 9371909865326282195008) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892973) (lf 6789068426640514777096) (lf 892973) (lf 892973))) (node (node (lf 253979) (lf 810737553593761820) (lf 127556637229126) (lf 253979)) (node (lf 35737953558553) (lf 8264925057125391384604) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135158341) (lf 1098963530625744908) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975162455) (lf 9002803818478277361676) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 17181081620) (lf 11208302727)) (node (lf 11879637157) (lf 1008901984982138926) (lf 11879637157) (lf 11879637157)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 891809493645049904) (lf 6510338135) (lf 6510338135))) (node (node (lf 3288457229) (lf 3375437) (lf 7231952430489609371686) (lf 3288457229)) (node (lf 6936768500368374268044) (lf 1144026463994478659) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 8265060175009817395246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 13959913552) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836371475) (lf 3539325) (lf 7674728341350577111096) (lf 47830836371475)) (node (lf 64324987297813) (lf 7379562404179991855128) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 698139315229851656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 7674638242969750470664) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302559) (lf 963856087936163868) (lf 1153049061915164752) (lf 1302559)) (node (lf 12953526453) (lf 7379562406379015110684) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 1130533258372415502) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 1153035863212032012) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1335429) (lf 208914994659388) (lf 101164599672846) (lf 1335429)) (node (lf 6510092319) (lf 900809546275553310) (lf 17181868148) (lf 6510092319)) (node (lf 1548467) (lf 9371954881531346681884) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 10403102742) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1138699) (lf 3309863) (lf 7305793441184017317910) (lf 1138699)) (node (lf 1044936280432230564) (lf 900819991971561526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 9445602264933595545776) (lf 8264952087519248678956) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942032) (lf 1130517868027969592) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 12013707411) (lf 3490139) (lf 1153052357631524902) (lf 12013707411)) (node (lf 131403519221927) (lf 7084252369413516525592) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 8265096207105371308084) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 16846340214) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 878297595049787416) (lf 8781713129760258621496) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 6346391615862070296604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065159822) (lf 1062934733338279944) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260479568) (lf 130851011411976) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4630585349) (lf 17249067201) (lf 135249460641806) (lf 4630585349)) (node (lf 55528894341157) (lf 1144021518340046878) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 7822203200455068467230) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 16845668388) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049483) (lf 3522871) (lf 96768029491236) (lf 95118293049483)) (node (lf 15771984011) (lf 918839888039215168) (lf 15771984011) (lf 15771984011)) (node (lf 55530505183301) (lf 7822338316140471222316) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 13153894427) (lf 1925351) (lf 1925351))) (node (node (lf 83418980840616371656237060) (lf 3260777) (lf 9076680886557006659632) (lf 83418980840616371656237060)) (node (lf 401455) (lf 8264852997332330070040) (lf 401455) (lf 401455)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1130538762775740532) (lf 7315742795) (lf 7315742795))) (node (node (lf 3825410057) (lf 1008889885857701912) (lf 127556503011396) (lf 3825410057)) (node (lf 135802102669463) (lf 7527046286976412385308) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 891797947766325260) (lf 15101206729) (lf 15101206729)) (node (lf 7852564533) (lf 6789140486433576091660) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 7231862348606289805445) (lf 3260681) (lf 101165002326036) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 1144008874291871788) (lf 56628540203047) (lf 56628540203047)) (node (lf 864795044384964764) (lf 8264961087021922041886) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701))) (node (node (lf 3154370575) (lf 3293509) (lf 1153051257985663012) (lf 3154370575)) (node (lf 97318390292621) (lf 954873085252239432) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 7527091332868290822190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 13288128539) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136283269) (lf 3252619) (lf 135251742343216) (lf 117110136283269)) (node (lf 12282388627) (lf 8264925054926368129048) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153002877594271752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269907) (lf 864776894657355804) (lf 135253218738246) (lf 1269907)) (node (lf 1405158271937331224) (lf 7379508363183486566428) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12544200348022960848916) (lf 738675560569667598) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 8781478918390379118604) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 1153052356423565332) (lf 13355835527)) (node (lf 12416589991) (lf 864790095440904244) (lf 12416589991) (lf 12416589991)) (node (lf 12819292335) (lf 7896161313535881281566) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 11812429872) (lf 6376054815) (lf 6376054815))) (node (node (lf 401423) (lf 3490125) (lf 107763280150566) (lf 401423)) (node (lf 8707709974640019669132) (lf 1008922871206674499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 9371954891426951331886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1062963871671484496) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 108863999754296) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 8265006119719660945432) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415695) (lf 1130493675550572552) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 9002803816279254106120) (lf 16040943791) (lf 16040943791))) (node (node (lf 86441664369572064459407374) (lf 1008892084880957468) (lf 1153052360450097232) (lf 86441664369572064459407374)) (node (lf 1515701) (lf 8265006121918684200988) (lf 1515701) (lf 1515701)) (node (lf 65427317907527) (lf 140747891392526) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577798329) (lf 17181016076) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1335431) (lf 1720444884563640414) (lf 107761669537806) (lf 1335431)) (node (lf 6510092317) (lf 918821190502998046) (lf 1153051262549065832) (lf 6510092317)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 1130534358420930582) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3457325) (lf 114359276273686) (lf 11476770955)) (node (lf 1044936280432214152) (lf 918841538581725238) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1153027620096901296) (lf 7822239236948668891180) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668560) (lf 1130533261190987832) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 14161436819) (lf 3440993) (lf 8707691961886615994416) (lf 14161436819)) (node (lf 7010555477762724118670) (lf 7895909108658213191704) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936859236700815496) (lf 7527136373262611120182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 1130533264412213352) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 864780748853870616) (lf 7674737355146901635140) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 7084261378811794538524) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 1098963530357309448) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657384043480219696) (lf 1153049057083326472) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1153051256509267982) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 819749701120606252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 7084360459103108497438) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093893) (lf 3326265) (lf 8707691955289546227748) (lf 112710479093893)) (node (lf 24741897609229) (lf 954868679756505152) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 8265096202707324796972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 3211631) (lf 8781541988576371720240) (lf 99516339626131)) (node (lf 532529) (lf 7379472332187444281368) (lf 532529) (lf 532529)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7674476113383164837896) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094446217) (lf 1144021517937393688) (lf 135253084520516) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 10403020812) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 8707610877302113878028) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 107762072190996) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 819750800632234030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 7822284265248361283614) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045))) (node (node (lf 11745222795) (lf 3293511) (lf 7305703377987562766374) (lf 11745222795)) (node (lf 97318390243469) (lf 1144024269602144328) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504451858498) (lf 7379562416274619760686) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 1130531063107223622) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 1153049059767681072) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 7527082313574408159256) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960662733) (lf 9371900864724097204300) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833036972) (lf 82472499068936) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 85837127663780156267462668) (lf 900805692213452828) (lf 127557308317776) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 9371756723147742019612) (lf 101717107974297) (lf 101717107974297)) (node (lf 117112149942421) (lf 1130504671069667342) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 8707745985290935238668) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 7305658333195195957270) (lf 7305658333200028598407)) (node (lf 15637880999) (lf 918833290969448500) (lf 15637880999) (lf 15637880999)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1062946279485440048) (lf 17114603743) (lf 17114603743))) (node (node (lf 3288440841) (lf 3424597) (lf 114360350015526) (lf 3288440841)) (node (lf 61026184060967) (lf 1008923970718318659) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 9371765743541136310324) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1098992668690514000) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 107212852977692) (lf 8707800052675719594040) (lf 118207768879251)) (node (lf 134702859493557) (lf 7896107267041817853976) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040845521) (lf 828747552714588168) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 8707691939896383438856) (lf 17114718383) (lf 17114718383))) (node (node (lf 999903581552459926) (lf 774708756708950046) (lf 130857453863016) (lf 999903581552459926)) (node (lf 12953526425) (lf 7896107269240841109532) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 792718756500865044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248886969) (lf 82472901722126) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 155655) (lf 140753864818872) (lf 7305703364793423233038) (lf 155655)) (node (lf 4362330141) (lf 810734798842003486) (lf 134156257230956) (lf 4362330141)) (node (lf 516147) (lf 8265060165114212745244) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 1098963531162615828) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110511187370119) (lf 3260709) (lf 9076590800270807924758) (lf 110511187370119)) (node (lf 12416491657) (lf 1008913530995081268) (lf 12416491657) (lf 12416491657)) (node (lf 11806208975238779568176) (lf 7527055302971760164908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 1130537658700693552) (lf 2089183) (lf 2089183))) (node (node (lf 401417) (lf 3473751) (lf 129753513033766) (lf 401417)) (node (lf 91276186993368266130636814) (lf 1144037459110920259) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 99135754491495030974873608) (lf 8265006135112823734324) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7986798631) (lf 15570526312) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879239) (lf 734173610880778264) (lf 130854232637496) (lf 118207768879239)) (node (lf 134702859460757) (lf 8265060162915189489688) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040681615) (lf 1130512367248523272) (lf 16040681615) (lf 16040681615)) (node (lf 7449944145) (lf 108860778528776) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1335443) (lf 141304358953199) (lf 114358739402766) (lf 1335443)) (node (lf 319523) (lf 963877533244899358) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 8264916051025648255006) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 747687708499165220) (lf 680011) (lf 680011))) (node (node (lf 1155085) (lf 3457327) (lf 134150485868566) (lf 1155085)) (node (lf 3154468875) (lf 1144014371850010678) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 942183) (lf 140754334187576) (lf 942183) (lf 942183))) (node (node (lf 29139004497941) (lf 3195235) (lf 7305793455477668479024) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 6641539518842936737816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12175328511995280900106) (lf 8265042165009354391606) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257865) (lf 1071986464089030764) (lf 15638257865) (lf 15638257865))) (node (node (lf 31337759301653) (lf 918817891968114712) (lf 1153030369411907652) (lf 31337759301653)) (node (lf 65424633159703) (lf 8264852999531353325596) (lf 65424633159703) (lf 65424633159703)) (node (lf 663629) (lf 698136016963354636) (lf 663629) (lf 663629)) (node (lf 16577880275) (lf 6493893502061884063756) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 6789194534027151147028) (lf 13221568645)) (node (lf 15369412773) (lf 918828892922937388) (lf 15369412773) (lf 15369412773)) (node (lf 499741) (lf 8264952079822667284510) (lf 499741) (lf 499741)) (node (lf 9224371956932425629850) (lf 882796796832153638) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891447050372) (lf 3350935) (lf 127554355527716) (lf 918828891447050372)) (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 7084360467899201519662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 1098986071620747332) (lf 1597603) (lf 1597603))) (node (node (lf 117108525703317) (lf 3457393) (lf 8781587024572645507120) (lf 117108525703317)) (node (lf 105564995961004) (lf 6641611576436974796824) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827885064449117683724) (lf 8265096213702441074752) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893035) (lf 8707502788712033533960) (lf 893035) (lf 893035))) (node (node (lf 101165338640520) (lf 878296495806578716) (lf 114362497499206) (lf 101165338640520)) (node (lf 1515577) (lf 7527055294175667142684) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 96766418878476) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3358995) (lf 1153035863748902932) (lf 4765048839)) (node (lf 100617059360903) (lf 918841538044854318) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 7822320294045380313118) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1130504673351368752) (lf 14832738461) (lf 14832738461))) (node (node (lf 783713206178758790) (lf 3244363) (lf 8781442903887011250214) (lf 783713206178758790)) (node (lf 103915460010125) (lf 1008918477656555596) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512007) (lf 9371810776238875213870) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650343447) (lf 3441021) (lf 1153055656837546032) (lf 30238650343447)) (node (lf 31339638464533) (lf 7527091320773662916632) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 2056219) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 7305658325498614562824) (lf 7449960495) (lf 7449960495))) (node (node (lf 990895282651873428) (lf 954852741669879836) (lf 17181573200) (lf 990895282651873428)) (node (lf 12416639129) (lf 7896026204447548293148) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 16845488142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310192311) (lf 1153030365653811212) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1106053) (lf 7852630077) (lf 8707655914397899292686) (lf 1106053)) (node (lf 6509813785) (lf 864780749256523806) (lf 135255903092846) (lf 6509813785)) (node (lf 417819) (lf 9371900838335818137628) (lf 417819) (lf 417819)) (node (lf 1108007568553951430) (lf 1130511268676403222) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 13490004101) (lf 3211559) (lf 101165136543766) (lf 13490004101)) (node (lf 15637815433) (lf 864791194952532022) (lf 15637815433) (lf 15637815433)) (node (lf 141300197728433) (lf 7379508371979579588652) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457348688) (lf 1130511270958104632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457404407816) (lf 3391835) (lf 17181229094) (lf 10035389090457404407816)) (node (lf 91277957943850287122137102) (lf 6420169582758764707864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035271) (lf 7822338320538517733428) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 16846274670) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 774702703288090648) (lf 8707908139066776682552) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 8265105198911463276568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159878) (lf 16845438984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726385) (lf 1153035862943596552) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 872488965) (lf 9445881521099197104318) (lf 127552879132686) (lf 872488965)) (node (lf 1466531) (lf 1008913529518686238) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 7084333437505344225310) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635))) (node (node (lf 5167751181) (lf 3359031) (lf 1153052356557783062) (lf 5167751181)) (node (lf 15772000427) (lf 900825483422752832) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 7896107278036934131756) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 936856480001851419) (lf 1990885) (lf 1990885))) (node (node (lf 46732801187861) (lf 3342691) (lf 8707746005082144538672) (lf 46732801187861)) (node (lf 3288719405) (lf 7526983234382605828120) (lf 3288719405) (lf 3288719405)) (node (lf 1925323) (lf 8265096208204882935862) (lf 1925323) (lf 1925323)) (node (lf 1908937) (lf 140754334613612) (lf 1908937) (lf 1908937))) (node (node (lf 1677893641) (lf 954870333587488792) (lf 8781587035567761784900) (lf 1677893641)) (node (lf 93696104730988573316399126) (lf 6715389547731715719196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794705) (lf 747682759690207244) (lf 794705) (lf 794705)) (node (lf 2007157) (lf 1153002877862707212) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 9002803822876323872788) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 1008900885470511148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 1130517866820010022) (lf 794717) (lf 794717))) (node (node (lf 1171471) (lf 3522881) (lf 135250937036836) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 1144019866924638272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 9371756733043346669614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626117) (lf 3277173) (lf 129754184122416) (lf 99516339626117)) (node (lf 12282405043) (lf 7527055291976643887128) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 9371954901322555981888) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7674512142180183867400) (lf 7315497005) (lf 7315497005))) (node (node (lf 221203) (lf 810733699330375708) (lf 129755660517446) (lf 221203)) (node (lf 35737953542169) (lf 9371729701549977747484) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327672045637) (lf 1130537656284774412) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 1153018271025725452) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 8707908119275567382548) (lf 13355786375)) (node (lf 12416508069) (lf 1008901980485607470) (lf 12416508069) (lf 12416508069)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 1130512369932877872) (lf 8523620447) (lf 8523620447))) (node (node (lf 5435940877) (lf 3391821) (lf 101166210285606) (lf 5435940877)) (node (lf 8707709976289488486564) (lf 1144026468625399884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 8265096203806836424750) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 16846028880) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836371463) (lf 3359103) (lf 107764488110136) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 7527136356769936703512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 96766150443016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2080563215) (lf 963877533110681628) (lf 8781713142954398154832) (lf 2080563215)) (node (lf 106115288703129) (lf 7527136358968959959068) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002017000365523092) (lf 1071941932995690510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 127552744914956) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1597573) (lf 208914457788476) (lf 1153022669206519822) (lf 1597573)) (node (lf 237593) (lf 900806791725080606) (lf 17181884534) (lf 237593)) (node (lf 1548459) (lf 6420241643651337650206) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 16845553686) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1006739467) (lf 3326247) (lf 7674728322658879438870) (lf 1006739467)) (node (lf 1044931881714614408) (lf 900827140072210486) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620231151800) (lf 9371756731943835041836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095056) (lf 12349300792) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 14161191059) (lf 3318163) (lf 7674674293757002055728) (lf 14161191059)) (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 2097307) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 810737553325326360) (lf 1153051259327840312) (lf 7895918115861830975622)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 1071978771065127054) (lf 1130533257969762312) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260479536) (lf 134149546344456) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 17181032462) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 783720904101576748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 7895990176750040891422) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1044925283906158628) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093899) (lf 3178809) (lf 8707655926492527198244) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 918839882200670272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336097181701) (lf 7896125292435443646508) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 13154607172) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657363) (lf 3309929) (lf 1153029268558086192) (lf 86321931657363)) (node (lf 4362477613) (lf 9371657641756916432920) (lf 4362477613) (lf 4362477613)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 140753864188020) (lf 7449960523) (lf 7449960523))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 129755526299716) (lf 84122774184073)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556937) (lf 1130512367516958732) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 3293449) (lf 8707691946493453205524) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1144008871808360492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 1062940781927301158) (lf 761933) (lf 761933))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 1153052357497307172) (lf 9961448981879698046982)) (node (lf 95119232770189) (lf 963880284506996808) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 13288824902) (lf 7315693605) (lf 7315693605))) (node (node (lf 6641530511650192507012) (lf 3277175) (lf 17181311024) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 9371729699350954491928) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 9371909869724328706120) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 6124994647185017716744) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1269899) (lf 864780749122306076) (lf 17181491270) (lf 1269899)) (node (lf 1405158271937314840) (lf 7527082315773431414812) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12544308438262509879316) (lf 747682759824424974) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 1153022669072302092) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 1153055654958497812) (lf 11208417415)) (node (lf 11879637129) (lf 864790088998453300) (lf 11879637129) (lf 11879637129)) (node (lf 12819292319) (lf 8265096195010743402526) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 16845766704) (lf 8523603999) (lf 8523603999))) (node (node (lf 663567) (lf 3539277) (lf 1153029267886997542) (lf 663567)) (node (lf 8707709976289488437388) (lf 1008922877850550356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130533262801600592) (lf 7449944167) (lf 7449944167))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 1153030368606601272) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 9371810764144247308312) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966988999) (lf 747682759421771784) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 1153018270757289992) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014031999119) (lf 1008913529384468508) (lf 1153055658985029712) (lf 105014031999119)) (node (lf 12416622745) (lf 9371810766343270563868) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 140754333843470) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 8781713105571002810380) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1597575) (lf 1720444884563640382) (lf 8707745986390446866446) (lf 1597575)) (node (lf 532505) (lf 918841536971112478) (lf 1153052362060709992) (lf 532505)) (node (lf 1564843) (lf 7379472335485979164702) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1130537656955863062) (lf 761883) (lf 761883))) (node (node (lf 13624254603) (lf 3506477) (lf 8707800033984021921814) (lf 13624254603)) (node (lf 1400875) (lf 954870335600754742) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 140752589652176) (lf 1130534360702631992) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 8781478938181588418608) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 8264843990133075312664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 7822284278442500816950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 1130534363923857512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 864774695835664408) (lf 108864805060676) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 7379409283991684235292) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 1130537656016338952) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 1153051256106614792) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 1153052356020912142) (lf 4630814725)) (node (lf 12148121765) (lf 864785697394393132) (lf 12148121765) (lf 12148121765)) (node (lf 4094074909) (lf 7379508364282998194206) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 140754334023716) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 3359035) (lf 7305793448880598712356) (lf 112711552835717)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 9371900847131911159852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1062957274601717828) (lf 1925315) (lf 1925315))) (node (node (lf 117108525670547) (lf 3244399) (lf 1153030368069730352) (lf 117108525670547)) (node (lf 11879702701) (lf 7527046284777389129752) (lf 11879702701) (lf 11879702701)) (node (lf 59928820162573) (lf 7896125303430559924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 828746454143238280) (lf 734173611149213724) (lf 17181474884) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 16845471756) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 9002758782482003574796) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617368583) (lf 3375377) (lf 1153029266679037972) (lf 2617368583)) (node (lf 12282355879) (lf 864786796906020910) (lf 12282355879) (lf 12282355879)) (node (lf 8523358271) (lf 7896071241543333707806) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 1130537658029604902) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911367) (lf 3342663) (lf 7674638259462424887334) (lf 96217938911367)) (node (lf 130304007577765) (lf 954875282128011340) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 7527136368864564609070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 8781713125362212110384) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 8264952076524132401176) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510062301325) (lf 8265105227498765598796) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 8707538817509052563464) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 103914386137229) (lf 900827138327379996) (lf 129756331606096) (lf 103914386137229)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319253) (lf 882790748645785614) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114783927) (lf 9002893890470824935436) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1122313) (lf 3522847) (lf 91269531746326) (lf 1122313)) (node (lf 15637733513) (lf 918833285130903604) (lf 15637733513) (lf 15637733513)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1130533260654116912) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435924489) (lf 3473749) (lf 8707800042780114944038) (lf 5435924489)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1130537660848177232) (lf 7986864231) (lf 7986864231))) (node (node (lf 87421443301511) (lf 117660831105059) (lf 8781587028970692018232) (lf 87421443301511)) (node (lf 101716973625493) (lf 8265042148516679974936) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966988943) (lf 1130504670667014152) (lf 14966988943) (lf 14966988943)) (node (lf 1144045712696983726) (lf 1153022668803866632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 999903581552459918) (lf 878296495940796446) (lf 134155988795496) (lf 999903581552459918)) (node (lf 1515673) (lf 8265042150715703230492) (lf 1515673) (lf 1515673)) (node (lf 12618104419007622332438) (lf 1130500273425743892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999134952) (lf 90169483231246) (lf 140753999134952) (lf 140753999134952)))))))
set_option maxRecDepth 524288 in
private def p41475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191a4b1c2a10eda0c344b1896511454ea639d877ea74f026c06141ff8832104c33f81fea74b036c015426b88ee11ec13553a38e9a48f24c3d3a3133a08444c353a38416087c50753a186d24c6a594cb2b164e0f24594539f88ea0eea9cec113032d4e6e35586ad0efd4e6641c869ca72f45ec8bf878122f94e569ca820b044230e29cacb5526ff084c59251e1a3c247743c091dea497492c186489ba6fe226a9c9c6fd00ce4e46392938f907a24c211dc225006e0b1c11d538d822605729c5c0f522814e2604d80e6a70f1a0432353858136031a9c1d27f08621ea41ac53819686082c6135143a28a451c3c09142a66b104499a8960a6ff25944b9527383a649cc3235367827e4d9a9bec22b26f71c6c135454d88de15329bbc62b26ed4de633d869726ef18bc2c7537587f6126a9b5c49d26d51a7e1a284988d3b1a7c315869ca6e7198498f537192f6231620888d111894dbe1d6936d92ea22ce4ad88b2a6d74da458f820516694da61058217174d4d9e3329226a6cb4d8c9b2822304262caa9b2d363166a08445ba53638416088410f8c60a6c320cc3bf92b388f64aca0f4c1d103d14d7e1fd8492a6bb11bc3bf416182c24d6e111822104362c529acc67f0d2d4d5e9ab821f042208645855357a6ae2c541028b2aa6af082c10b8b9c9f4f3e9c81380f501d63f129aac09b01894d4e0eb81d1018925364af894c9f4f03dc081810d1f4d4d4611682ad00554d3e1cf825ca69b11bc249483d907a236426f534b803a1b229a4c70909bf128c26f5347910e253e4a0894ea68b0d3c218534384561c5c3644851a49a21429a0d24d12614cfe155831ca67b174c99dc96711fb256c47e5339808e134a99bc6c910161e9c323533592e222fa999c45b090d4cc621d8812a65f193c40844bb894212ea7d6c037007e3eb2996c95d11b14cae112823aa65301ac049532781f604240838fc4a08306bc0d481b520814c96034806f0b214c8e22088128f47202c3d153218a5215aa98fc67b0d2d1e8e3d18646a63b0d9c369803b04794c6e1138063073a096c98cc3d3262f22344ae88b6a62b0aac05080e6a627044c0ac40cd8d1611fc41740c981920044066525388ee494a988c663098215aa987c4450ea2205a0fec1d303f94c2633e93088a9b0aac1a083228a8f151c30e854ca61b192c347530b8cae1d2c91e5309901220dc983c473105d1276110821b04262c2a0b0c161163e08645ba4161842e087c5fa415b82b6004c0b0449b893a104c24d530580a2133a981c5c7108315ec308483f801a210441f4551813e15440635301a46a2462944c34125114bfe23e8830a5fb1b8c26652fb8da608ea97cc3eb10094bde1df8613069e16fc0af45e18bb6178432346a38fa61a8c39252f586ae10c2979c4ab0a1e1c3c27652f1869e0ef2977c05102b94bb644188b8a5d7257449852e985720d1a96ac1d125a94b9e089819a9063202441848bb928222ea972c4a90452014c01552e38b7e191a970c6b90d5613542d884d2a5bf1ba42b184cca5bb1ba42b184d4a5b7198c32352d98ae215dc3028646a5af37c46f7864691ab1bc402984d09117245c46a488392be220a422c845111502960eb80a4a5ab191c20d81eaa5a7197c29485b30ad54b461bc86ef0f4a1f12967c24100554b362bd857906454b2e404826b0e2e1c6c41852c9845609aa963c11903294b160898194a58716dc34b48738cc221ca960c2ab067e0c8a95fc45303cd4af60a8813f00554aee09d814b00554ae6155832283cf19940f352b78cc617a295ac3f908960d1424952b38d12074c07281fea553074495452b190121a1c3be882ea55f08ac38e826a90b7255442d52ad8da21b543ce52a783a24a9a434c94110d14aae32f856a91a7257c469490192e22402484c9651135241649189089093212448252a98cce4a9e22681e8a54b0d0c24a52a391aa245c44452a18e5e148a914c66724514a7e1ff81c8a53b0fec39788048013002400086d109761c9494dc8d312be24ca94cc73b0eb14a5e1a19286a52b251c3cc5293915a256c4b3529185560c7a947c84d12d5211e4b1874d108e25143ce496f8f36251e4b789711285212e4258946a4d7110c935528da46a2582945c20518d54a262258492a50f0fe4249528587de48b21e2c3c5250710941935281817a07a293fc22d045e10c293ec2ab05e549ee0c481c0a4af116492b486f92ca21ba93cd263090d49de22782ab067e08fc93a856105dd49d611f844f05d949ce08d81fc915725944555271895a12bc323526f8b7a17f291dd23b0f3949b63a682cea4d7196c934c74d102d499e1a792658556113c2185263a472232a930cb9f165a30fc92fc451028a489a92ec44f047e0bd292dc21f04322c5a92cc1e903ca11440ae525786960eb292ac65b1029494e0e9818103f9494637684d2a49f2204926c95d1119233e4bd8487109f213c4674925907a2494354524ba48e208a924c085030a071a923c977114f25244535245861a250c450c9711141490e089802aa483074c0ff523f8b7e17aa91ec799102e48ee4a2923992ca258a43bc97110ed48de4bc887d924621f291ac97112dd48ce2499231882a0ef2917c3ed245b1124249522b889e0bba914c1d1018221ce22981e8909b213443941e783a2051c0f3522783a2079a912c0910391488e3a1842b0c8d) (q (ReplayFast.packedGroup 6 0x50a602f9428a8bf1bf412d545d8e2a13b2918d23109291e8640387a11009516e030941491bf237c9a454598dd21342a2bc11326d1514641c849aa89319fc920543b90661a72a16c66103c950569a4870905f6237e46f940d912e096aa03d31f0cf651229e9d0c309e243029e8c67b27754ede344847f24814da60cb819b08ee4bee3449240a5d71fdc24d52cb840a2ffa940c71d09d949b638784eca4b3431407b8ffea4af4c7c33d92eaa44749c4a1644d38952134a0bac6fd02e9214602d885092e313ec9e8496583a249624adc6fd2875255e02d941292ab11149db494984564b2a4a0c80d244524ee222926c925f12a4a28492d873e501a495c05b28291a8603186a09253128c9e9492380ce5032490c22525f5245e1109368922b199c9404239844a08e211bc225046d08f6112823c83bb072c0ee44bf894212fa468c3c924ad07d60e681f484af089c12b44e18946138212dc22704b50966113825889c7128c27148b591a222d243fc8d110fd21d6468887490cb234443248e79246239a47ac9231241231e49188f4917b231c45e4867922e219a006c9170019237648b88dc8e73252439c48f3929223ca472c94911c9218e4a48862915b256c45648c392ca230a421c965108523be4b288ee91d325c4474411192e20442457c971115d244e4a0895691832554460473992761ce2354c92f0d51244649686a8921f24ac354490d92521aa2314c9110c5123ae489862891d3243431448e7922a18a2461c90f0c51149e47585269183239c293486791d2149a208c8c30821210e46084108223219c088400d90860032a2ac6bd0eb150060e89400a8a719849ac53e780ce4f9a1e1c4ab078509ae115826aa75f08a49d7423b8dae08ea9a4c06726913eb601d8faca60b12a4982528988de4a22983c809260d4b7e25492dea5bb12a496e52fd89524bf2439c1d110e5047e0ea811e8f5b202c3d642b7845a0ada415c809105520b6404882c905f202441741e383a2078a0f2c1d103c907ae0e881ea849f08a412744cf8952133a26ac4a909a91d0e406874289db12ac2764359845e0d622e4c4af0b9107ee0e981fa8403074c10041f983a607e292ac44724a9134625484d0899b12a426654218d0e5082a0ec7192839033640480cca55f01ec95748d589522352a28c55b09a14f6e212841f0779137637d84a327b61372a27c5bf0c1d51360bc802aa68306ec401425d8dfa089c9a0825ca8970dec21842f78a62191a178c2f1082e0bdaa24c62f0b29511e3f28612a88b18ac975c62f0b21223637d888d25d64eca9a7c6e9269d499e23a9266912f231c44b544387ea057246cc62d0c1d223611384a3111a236412e84e1072e17cc0cd54418a5215b2435c6fb10d550fe34192fea87b120c1eb538f8df64e3aa1dc3b326834d0439253918da21bec9c854398d02184aa1bc689286b14a42c7475d8cce1d72a19c91b11f7259447d543184560a62a17c52f0ead50b63d18647023617229d5c1170c8d178e2f193aaa7fb089c182825a897b128425e537b844e097249cc2270dfa4ff21dcc07704560ee49bd46a38dfa089c12e8897118e24e44ac86a2a857037401553d7844e4f5aa14c6fd27c9509e04f8646a84b1cf432354238e761d5aa10c77d25fd4fde30493f6a83f225c35488c7125d162e2c58646a83b12ac03c860d09d9506e33185eaa8334c5c1ea541792ae250444983b289a7014426984d10bc6165aa03c05b280d50560d9836b2825165e29486468b27164c31b8596a8270e7c98c83b2927f255449f54118cfa1a6a45fc971117e1042a07c72d0d914f9611393e4a81b0e749f3540b8e5e024a9f1c06727c64f9aa04c0430125501e38383b30f3e25763e9895d112d17c63f283c08bdb17b431685f0a7c74f8c44b54058fca1852a01c4a909a5500633281e4a7ff18f431b860e8d4b105c18e46a18d4a1a849fec39d04b94fe631e860ea69f12a402693f890b3017442c80828767089c9a743b187620ecc17053fb8d721aec01553f98ace13429fbc6030c8d4fd60c481c6a7e71f54364495f8d0e20c24aec8c712b1249e4af89270d5125464ae8950a7e3089c02d934f8e0e4d3a9f7c73b0eb54fb6250803509794b9e0dc92e6a7d70acc21853e9844e1c1c1d3825ca7cf089c384825ca7cb0bec12d485990b24f8e46388df26914f8623f868b03f94ce63cf87d285c30b8416a843090d74ce444b4175844e06ac1ce817510d609729efc6bd0efd4f763668724a7b71c949ecd32d12614f5e17e825aa673231c46f84de8c2f12ac28693388c2b185431a8616a7ab16fc3095251895249420bbc05902ee000c04153c9874e4f229e9c7050bee13829e8d3b300ba24dc0418857922e215a1e1c71900de13b21e0c3c1083a0f0a9e7c04127094c76112931ca793089c9e4485d92aa21729e6c013001e06529e5c00f032d2146113825b10a2020a9e4c6fd00c60972435c893072b25044354391872a10541c853c78d02139430753c58cba4f0e33c8696a783060c3428612a77f051c33285eaa77b19ec34d52b188fa4ac20cec43b088a32320ccc19d003606629ddc5290b214ee608981568ec3197434b475d804202dc92c46ad8ec21ab43ae53b78cae02bc9878751059e4ed64b4889d929222729d9c6fb0e494ec6150830ca75f1bc412753ad87720ed414a53ab8bba) (ReplayFast.packedGroup 6 0x2cb61ba95e1173e316410b8b2d2bd257b61fe9450abd30dd4af08b9f088e57a46358c5906520d04618876d10721a742cd930b0b663192af4c3752bc22e7c62c844b08e657a46348837092e085c1fe8b2cabd30dd4af0821b173d57861ba8c592bc22cb4af48661044231a2af5c4410f6e2052af4c3752bc22cb4110958d18d1579e48285fcab034a543cc86232b022512af2c3e1092557861fe9289186248a46328a151432578461f844b068a1104249847318d6169c19a95e38eda4c2aaf0c44b07de05140e481e30386010405a806b0056573611f835107150dd610583752b9a08445b695c72bc24afc69a922908a62ac455686612b86489c0a28cff2bc634dc0c395bcabc71edc2208d330ca219d4ac38833102a34ec4b0846b246a208c41087630eda1f3c66e8d1b0556038c23a8267064d57861028becabbf08fc1c555dd8eda208aaedc34f071d57664b0887703e9575e3749402abab239c4b555d3a4f22052ae8c26507755736ae683ff2afd573e2439263102d57361ba820b07fe2db2ae5d5510a854db69b68820ab9305342f555c7842634e2ae1c6612b8557163a58542ab8721cc9138049016a04dc015437188820dc440a55ab8dda1342ad1c661244d4a2e2e1811e86eb0dd4ad195ab089620e494584732b614a2e1ba95a32b5620e49458c012b831984ac355bf87f256f604281c6ab5756ac23988352b7156ee91d8810ab73112cad8c3fd092d56ae1098d58ab47568cad595b0a597084c96555b1a51256c2adbc187259156d63a28816ab6705141c755b18cee11ac102821317fe33a4914876d066a3544ad7c5a72b0556b611f838cab570ff41ba556b88960d04ab555a98b7e1842ad3c4e90d9156961fe849aab470dd441c95a187fa567e1a2849aab3b05341c7559b80e600aaaccc76d2529565e03b81c6ab2b021414e559389d6061c30a55918b925502aa4c6af2a91563e330958d9072561e33d86988763169c98543758896082cac38341169a081410980d5162e2dfc0e8922920fa198491382e506ea2e043b6883916f2169c3a591f12442160481e437588962024239867d106e0b8441684970f5204541ba83b106b1561e10595872b17084c5bf558992d623d4347558790724dd2ac2c473106a1262ac1c74b252b4a54411558191de1522abfc211043e2cb2abec67f24a555ee3a58d32aaf31d2c632557788da0f9424b529388d211ac6184371a5260dc2abac41f05dd55ce0a99226aae34a3440a556f91ce25e2ab6c8fd0ba555ae2378498aad311bc19155678cc251faab2c7cf1041558e41c9556aac30d2c45f555f8cf21a62aaec58b0a85556e21e86510162556609781dcaaaf197434c555583ba554e4798870920b24144bc5551918e25aaaa7c2ed2a9b0abc3ab554b80a25162aa4c6bd0ead48b623683d92459551e12f831ca0fb19849534f678cc207a27adc46d07c6125a7abd07d1eb6019c0328f569eb741f47b380631eb541f602c805b00ba41f2aa2c1b7273951a62899468aa8754141b494fca44718b42ef9222aa8301240af81d103c2191a269c6e309a554fe453830ca48701c4921553d8e12096aa9dc11506b154e63a08430863701cc18d55378d0a07f2a9ac46108230c344538410aa6719f4416548b8ba2522aa98c03512e154be491839d263154b642b89372a571bf43925529917e226416755278af215b2a92c8bf12c2204aa91c501292554862458430aa1f1bc4a87551f8d0a49023d2c7a506b1547648185f8aa37013426755198da653daa8bc6f100a613523a0c741056d545601a8082aa27045c2e4551182260dfc0ae550f80a6500aa86c30528bd542e284892eaa131b8c28a892ea4a30144928492f809a24ba2c5c8f311d516162c2858aa7af1c0c9eb550586d25412a83c6dd0975541636d823caa0714ac3a15501869e0efaa7fc23d29fb4bb41e954fb822607f2a7cc50b09a153de01b82c1265553d601e8367047953ce031839d26f553c647e8628a9df0684a76c48507ad538e01f84f329c608f2a75c34f08ea0efaa74c62b0c25539e0be811ea9cb11bc91754e3910624cc9d954e18b7e4e1aa1cc5bf2871537e31a8696a9bb0d9c98e92ed07ad536e02282f0a9b3112c24994d7883e0bcaa6ad371103d534e340860ea9a31a240fe548f873a523aa67c14508a253363339226a9970514228855f244d5326384806705fa237a18dc31b298f1c5c964547ba8f641e2a62c02b0316039aa61c477077d53061f18492a97f11b424a54bd913a1042a5dc34f071552e631d86450b2152de36f9422a96b179426a54b38d6a1d5aa58c741013a0adaa57c17b005552b62398498a95711c424c54a98c6a17a2a53c5e702b9529623892faa947199ca3f54a188f210c2a4fc6e90ead5276a2293bc9273018c49c549b8cba17a2a4cc4830d1a20eaa4bd32d269152563459240a9271b4439254918cbe15a2a47c6d104b952363678724a9171b6425e54898f264312a43d24d26f5521602394838dc61342a40c04700de024aa3fc44d244d51f623881f8a8f717dc8675479873a4f8aa3bc351023d51d633381e4a8e718dc34b547187d60f02a37c4d1099e1bb42f5546d8cfe07eaa35c6e9288149462f29250a8d301bc93654678d160802296c52d014938c67188e330c8d0f1623a83c4a8cb1a240fd5463801a2252a30c06b26d1))) (q (ReplayFast.packedGroup 6 0x13bc41e55278b021e446dc4ef583aa075c5238a49005537ae6f5853f0a7636ca6f5cdb90a823ac26cac41908560bcc0ea81d71b2a00ac6e282291c720b040e889c51bd63b7e0568a469bd7371432286330ada16040768dea9d7f19143198ebf2a4e134275fc50d0a160a5a6cac41908560bccb368e571b8a191431984a9095615bc75f8edf00721c240338d951c720b0436e8a49265614f44408ef5249a4f942c08dea9b2b59bc78d828b1b2959be72b84ab1dbe019c38484a91d7e13ccb3788dd09bd59be033870903ae074c44a942904b637ac17c80e6acdb19140ea863303ae08ac01584a90ade59b46e2966f1c7209c46cac0fd1b2959be0e882c1149202b44e3566d8c661914254856f2cda18cc32284a90ade0b0c3a58a48acdb12a4b3682c51492150471782730f1e3aeab36cdad04e61e3c6e04a3983aa075c51c8a37005559ae1618dacaaff088cabf566984be0f9c14d5667895e12ac30856658dd21b9c2f356638d0a1f940c98612acc308b4115831c81471994051809b0c8e597e20d81e8acbb06340c8802aacb70e24b24565988ee1a140c981fcacaf19b43378d4cacab11dc0c081f8aca71a140c181faab8f1a140c181fc85a318f431b8612859b0b4420182ccaaff086c1098b9c983f086c4eb48a98a5215ba1bac3752afe22a2132c265078122a6454837516da082c60f45d78ca61edc40c933b0b7a175a91bc46b246d0dd64548c1f06ea0844ae356518fbe11e4343882cac9f05141c84935886e0cac49a564d8dce1d64b25c6bd0f895926377824eac8f1a042758598864b1f74341882c86430c9420f8320ac871a040be8612ac67051ca00561188a25842987c7dd28412aae3269589261d24d615082ce86eb0ffc4548c1f06ea58ccb218661263e1984af98d3b194258dc67f843d0cc2068449a96470f5e1edc69a814703ca17b42ad95ef1a6524d62cd867708d632845558aaf12c225a491a88f310962084b0b86ff0e9a0cec3b2879d0b6634cc35680af0a8e4ab43928933126a249c45d87cb07aa4612b23c74d1025591612f83c0abab575440b56438422307ab20c25f08ea0f049ed832702c658fe06781f4ac7b051c2f4563b830e071ab1cc6e5049d58de330925eac6b25d44105633840a08445f65631819e501ab17c473106e5872b16c0a703c558a6150832d12a9354e09b8bb38b8e047a454c8a9183e0dd45d98d52a5970d24218529788de4a5a6a9c3fd259611340f382131962354c32996292c5a33a42378c9aac5b11143a6960518c958ae4b48816ac53029c05792a91aa1589e632830d11422262ac6c8392abd2ece1ba8c1f11522ecc3a696272b19588e2379622ac4f198432f80c90d5a08145fc80af2c4b20e47fc5623889a32be1fe8caeac4311bca9fc3fd2a7d32be41c849699370d0c2494c85865257b25d9c20517661134330961f196620e47ad95b1193611bc64280d50eda562caaf8caeab1719dc23587cf2b15587e33088372c29587622483ef092d586ea0e9281077955e6abc8966ac331db4b0bc46b0cee208ab0ac67d0d31584e29880a4ac2305140f1560f8e96168c94a555b8886556c3db887512da57d29efc6b727bd58362368492ac17195c40b5609854254a2b03c7a70b9158169da8816ac070cbcacc56018892125aac5c171104a48de91b81f4a82320dca0848a9983e22a441c958aabff22fc44c82caab17082cac548a9983e082c45455fd921224eaafdc46f2bef0fc424b4b3d8d0e4c1a454d5f7183e0dd4ac5844d2aee2d942318b3d0cc2557c5be867502e20fec24d849706520d0c2398b4d17020354150876d11520c32afbd5f7183d57e63ef882cabef082c1028b16915307d443e88a8abd34a3c0ee4c4d8cba557a60fcc4d18b20fec60f5293906a4ac2930c5490c461a3a618c44d0242078a60fc375183e313462c8c312bd24984249846f08e64a4aaf4cc4d18b230c424d844d173e20e4af4553f889a125a618c329189a31641a18c312a7e4a4e9498c6aabe3227c42681dcaa7f313462c847306ea307c3a684452a7e125c2268b9f24d602ac4b4889d18c954fe626883518b14a4e1ba8c1f18620a843a684450eda4a4ca9f861b102e48f44b080f711420c32a9fc76d10464a544bb80f72a7d4986194832f092611bc618449986861262632c2a1065e0b3a626c375183e55fc10c81a104462e7c634866124c257c41e383c918ca3132afac7510cae2062632c6612be631ac19b8437263e166c3a685b318ca02bc98589550cae1d8c3b6829f102e30c44b4825f08ea218c44e884b064e0b443ce80cf04621c84087807f053157c63308c1f066e57cc63595f1263d57ce33e88330d3157c621b845f090e232c91c85b318ca57be32b930eabc314a42b4559786961edc1b84b2d84c200aa1bacb2d2afe0ffc1ba557991fa175a633c267273d28660068910942b117c4104375965a0dd450a822318d128561ba8a1518d62cb433e88330d32198410c8b9e942b2cb450a821906ea286463481a1165a2e7c91492bf0cc2319c930843518ca194419485a72af248f43b6833f186128661118b2c942b0684596837514322854af08b9f08a648a495f8c6518ce194419e82230b4e31a433095c324c210d4abc923d0ec61db461882ab01c60c840369596abc30864596c3752bc22e7c59695e9843631a2a60c46d2981) (q (ReplayFast.packedGroup 6 0x75c2548047005536463c98dc09b03320473a80f91b4d35de20c842b1aee0bb46408e75016204146c04d8581621cec20c842b1aee0bb46e24d8189ae191431d87931b82290c2c74d7d8d821d7a6bbc1d703aa4b9432286330ad6272c05881d703aa08a4022802b0d7e35ce37587569adb10ac21081d703a6039c2c6831e990336e40808e7494871b7c94c4a398fca0efa4e5ca431ad239d451c89ca948739d472b8a39948636446b6842b1472106464082ed199608a40ea81d709564b3a6b6c419085632041768a39084209cc18f8dea990302c473a89c7020e32026b5c4190842124a665c6450c761662640ce75147202c436f8d690d5a1d6439881d703aa1b0435f802b19021fdc6d14c819b0236642158421199635b46b5832305fe32026b6c5350af6361438082731b3a1b6401c84a11ae60894a7b88811112249444587b1097d32066ce8419084e09cc13e8d731afa0e3416083691901332e6c08d9d0db236642158419084218cc21386411aee0c7c17e8deb1ad6017c720804f051235b42f7838f199635f2720cd771ae653dc92793d6999717441b58cca9b2b0f7c1c74a3981621cec51c8dc51486364673a8dc101fa364253dc04f2cb528e65218e751b2a28e407e8dc094731c2c058873b083210ac1768e410c76108453d8a39105a09cc72d4a398c821c2c0eb81d5083210ac17692e501621bac114873b0c66109c3fb85e70f5a1b2400b87f7085628e272dc42b08421dfc56ac581063929ee20c842b05da39040eb81d525ca08a431986410fda179c120802b147349d40ea81d102be1cbc56a8a7b1472277a6caca43083210ac1768e411b221cbc6ca4e4183ae075497285791b133634533ceb709ea3b5a521c0b10856075420c81d7148639045338d8925ca0bb472d4d898af2362428084fb1ce136266c284f31b01299e7208a431cea39f46b48d8909ee36142c68a669cfb395c73a4e419c82290c73a8e7d0a063bd2720ca431cea3afc27d80fd1b6a15ec7614a439cea39043c48f1b1486372272dc6e91cb53c6e73a80fd1c813bd63c48ef89d8703cc07e8da69d7f36643c48e749d03191431d858e9c8339d47208e7d8f123662720ce411b0239d473e87931b1139f62bc8d850b024e440308d6a9c8335a473a81d503ae4b946b995190f12220c6cc893303ae07549728d730da64ecc7204e718af23aaa736c0512771396e2ac93ee9caf03ec0858db89c8336143c985791b1138ee39d93429c7308a411582949c0f12a4255851e9c0b263405589809bfb1ba46e94dd78df21c926e9c55909a1373636f87569b8b1b7c3ac4daf83aa075c9fd4dad8d6a1d7a6d4c8450d51271e2ac86ac816302c44e38db11b5239a40238dac9b53271c6d88e7d016236a41638e2b008a36b26d4c6330c8a12c42b789c71b6239f42a080b1083210ac1798da91b5b03ec6bd4da983a22ed402181db1bf9271e4e38f0a9b2b074c1ba4a6781da35aa4e5c1051b11271e20c842b05e602c44e381011ad2011c02280431c721e3c6e089cb0fee374a4e5cda91b5a36cc20c8633084e19046e683930bde272a4e3c0fd138e290e52180f31b4d290e08585811b7128e63db812f1c0d272e2e8836d1925271e058841908560bcc4e387851c7238ec36b8dc90476222444589cb008e03f46cc483d83a220f24e5cdc9005a19140e886330ade3b0c2a08bb5097e03f46cc8043011638140948b3e938f02c420c842b05e619140ea81d10c66075c972804f0ade1e147618dc91c0a1504162883d83b62ed2058c1d503ae20f451c822925ca365401589c701620b1472d40b18c6619142b7842b03a210846e28f2714860c7c72b82fd14ce02c44e54a4384e61e2478d49c7883210ac1798a3903ae0754114802b0d62093c0e8842103a627fc4e3922f040e290a51cc83d083210ac17981d50842075c6d78e411c723bd451c831f045600ac6eb8e5b0a8239b26ebce3903a2271c0568dc4947338e451c8deb0c8a075431d81d71bae08ac01584ab0b3139b625487851d85396e3c28dc89c7338e4b358dc49c8336bc41e841908560bcc32281d5084218cc0eb856f095200ac115831f1bd6375c51c8e392a4e371271cc2c1058a38e26ebcdd705fe0bec72d4dd78c8a18ec31986411bae0bf496b4deb83ae074c0734daf907a106421582f30c8a0754210863303ae074c73e8db11d0238ac6d782c70ade12a4015822b063e390451c830501ce376a41ec41908560bcc32281d50c66075c41e8e7d1b62365471582c71b5e15b42b784a9005608ac3598e411d7e08ec73688810e12019c926825b03a627f42c080d51bb536be71582c703aa075c77a853f0a8239c473484a9005608ac35984d10a2e145414b4d959b6239f420c842b05e619140ea81d10c66075c11492e5005615bc7348541149202ac4f2483d883210ac179864503aa108431981d72cda365441e831d1bd608a4972802b0ade12acb378daf1b4e36cc6da805f282a13cc27a8dc1051635a2b37c2c52cde28e26f5c421083210ac179966d107a0c746ca8deb2a4d59be77a85411c8e0bec6ef55279b5e369c6d682fb058628e26f5c421083210ac179966d107a0c746ca82c5066a28e241ecd95083210ac179966d0c8a18cc2c0856d0b1a16040ea81d72a4e0b1477a8deb0a7e12a49728e4d1da200ac862870900ce1acc11d84d11102) (ReplayFast.packedGroup 6 0x551623495dca54714a49514e158cda49ba6bdcd7b1c2954f63678dd69b731b6c6dc4d77888235daa93c5c72c8554362df963caa0f1144ad954f9889e56b29f2c05b2a19073e02f93e48223073c08848c1894a2302293c4a50a4d219e2528866a74319dc9d0534b88ca4d2a793c67b1e4d1f6e34387da8adb197c2b654f5807e541aa5cc0672a7952d632995eaa91700f4a45548980d65512a42c4452be924a6332957280cb0194494546b88e25122a33d279264524560e88914a50311340f34e578d124b921bdc6eb1cad04561bd81149c571bb47154d7b895635ea28cc519290901ee03d9280a75f014c9d7545f88e2571aa0ac67f0d314fee46a934f05d94fce91381e901364af29f7c15103d536561a781531b294e862358820a6a7097c9cf534b8ce65592992c67d08f220b2972c47b01ca080296bc7190c0613b2951d46b0ad5496622995c29b7f11dc1a7818107ba1f7c1df4dbd9b7e36f43234f278cbe16cc34a4f1ba46a208c40f8625074a22fa780c37508fe3afa77ec5950c5e1a5277cc4752a8d3bd622f876d06664a52778c68b08fe20b2768c7c32b913b0e0c0847707753afe92083749d77109420a823f05dd3ac618f83230136566a3edc7770fb620aa2b6c5290b6615b2755cbed015a34ca751c07326f939f673e85949d2711fc1ba4e818ee21b2273ed38900ea163a738c7db27e539a623f94669caf012c175824e8ac714a432385570b29154e2a985630c8d394613581fc9c6f00cc3698970822b04543d24e3180b6517a715c0512969389ea3486810a261b8c30b94850cc616fc2cb4e158dc6142ca7c807b280649b46efc6630a5253826eac06b022606dc0cd4db986da08f26dac4c10a4536662d893ba9adb0e7412e4ccb8ab21d5a656c071033d20f60f78c2c8c8b2fe40558cac8c7739c46c68e931e1607540eb8645016236d49a985670c7608ac01584ab04fe366231dce9303ae074432280b101860ae478593530ace14d4761863b09de074c41e93891ada0be47138a951c6120f632280b11d263c2c761863b09de4d4c2b38e2b03ae074406182b90a6a36d47788a951ba91916044863b907a3a4c7858db51d864d3c31d8daf00de01b403492590c8a36043858cca8c8b075c0e880c305724d4c29a8f0b1d8638ac54a8dde8c773c2c749934f1d8636d431d8645012636642558d7b07fe0a526ccd3531e16075c0e880c3057214d47618d811c5639f471b8ebb152b1b7473446459d263c2c6da8d988c773a4c9a98f0b03ae074406187531b6a191431d8e571d0118ee7858e931b6a3b0c9a7935303ae074406187530c8a0a4413f81d5083218ec2108633084e19040e9809303422a540158db90fee1fc42f3838d0c1e0ef40af8e13833e070a6dcc419084212546e04a95883218ec2108633152a1a5424a8db8952b3c2c76181d50c761084213864103a61fdc3f8860f077a067ca5c938905f2384c54a8e151d46394254ac5ad15293a8e1ce83a71d451916749827f0c8a10ac0ea863b0842075c255806f09da00ac6b6831d0b2a1dfc3ee882d106620d46dccdb91b653a4e00780410161377e7558e4728b6377a73ec1d103ae031429a80c3057239f43688e69291139f63c98eb09c633aac46f8e469c4f191431d86330c8238c471388df80ce237a734c03f1cf938ae7158e69007e3afa726c93311063b6a709ce4d218a3c047498e131da23bf438293a09de33ac407c8dde9bab431407c8dd49db700fc36e932a9d8707440eb82eb018539d600f934a9caf007400f86df0856108439d870b0d923b0c3bf8e750b02395a761c63b0842109c32087d5105a1fdc3d64e758c8a18ec73a877e9d7f3c2c0e881d7018a030c29a82b905d638ac36e8e7d89764a8c9954e7581c616426fec5151bf939c60838e7491bf1c2446f4e5b8dba53d272bc261063939062848dfc9c0314246edc55911a9374e1728561019137260c481c284130824103821513ed08264ed8209159537060e881d31b81371650989c3043a28ba6e0cdc1142608644e14dc1840a08444ed4db983a2074cabf4db58ac24d4a6d9c1d103a636c64f982051455369e0e981d126d532060ea81d719013666322863b264936461ce95429b0b10ac20c81d103ae0314064804b05dd35ee0ea81d7045601ec0154d698cb6111c40b49cb913a233241ec0b1107a36c407d80eb1af601a46ed483d820e040407a8d6900d2369a058c9cb0162024420c81d10842074c41e849326ad20f64e580b1012207440e983fb26ad02c673a81011cea074c1ba80b11bd603d46d340b18162272c41e8517085610846c88323063e15ec6c24d918162272c41e8517085610842c08579063a361613f8db31b8213cc6da4d819d6e3c1c2798ed699031ac4359802a8a2f1ba402385171ba520f64e58c81045636646c88db90162361439d86450c6615ac73a842b03aa10640eb827b04e20bb46c0883d00561ac43ad483da18a3a4c20c81d1084e010c700838b107a0d9c0568bac9b2339d408289cb190239d413f8d909b0b39d46c28dc51b821e246e44dc59cea36140828ef90f123bc26d1c4ab0b1d36164e5827f190136066dc82c1218928e61f58189147135de09585d6990310ac21081d703a63604640831f01cd32066c08e75190235dc6c2858d0f263b6a6cec6b30d821d626c0cc811cea04146c04d9983aa)))) (q (q (ReplayFast.packedGroup 6 0x16b43ce57d1867a0cec65457cf8e9a5e4a95bc5bf0983130495b57cd90764492be5c6e70eb15f2603b8320af8f0ac4b0957c5845a08ac18f57c38a5e5382be0c44506761d3449d97bfa76a204abdec68310615eee88e90b3058e3f0abdcc6eb0eb15ede3e7882484d30d3c3e087bd04d14fae40693eaaf6b1dd43bd86c8af6716fc33184c10bcd5ec60c7818b00554b8e33192e28e8302843a057af8b8e191ab71c451029e5b8ab7ac68924e25bd2bd6c0af0e9e5eae3289580af5309441dd57a78b6201eab47c92908a2074433394cf122a1d74b47959aaf4b1d34bd1c76d1e51569e2ca85930a5e569abd0cae715d600aabcfc6730f9e4d2c2de816b2bcd5e760e892710cce2baab6fc7af2dbd5e6eaf793b52f1557e623c95f8af330e2c377838eadef1a24b7b579788a2053c1c8804b03c55e563b6979527364592bcac74d0eda458c94c9164af27111416793b51031574623b95d0abeb0d3cafa5791a90a3582bc7c7af1032194c3e18ceeaf1b029c954578b815e1d441665789aa0e1074b0e5787852a0a7403692c8af0b0a84a4257838cb202b4ac0578184a20ef2bb9c72d05315b86bb988169e3711a44508f1a94330524b70425384aa094c50c577f80e20652181c461246a22bc18188be828305041c7577d85420b22bbdc8352e055a7e343882f0ee21ddcb4f5779906a5872bbbc4690eda0c32bbac47124815dce30d8822a90b1114a4293b52b595dc623084691a615dbe3449252aedb0e6445f576b92c248d4b80576988e24a12bb3c46708d231fabb2cc150156330ab5cc0b505ca5ae401557638b8e1842bb0c2ab067e0bbaac0c5a7066a11a43b69580aebf05fca324c67830a319abaec471092d5d6e38b877eaeb3107424b57578eda2f32baad2291a8118de31b9753816a0292ba8d3a528c95d3e2e287d70f7a1eb2ba6c0cd0fe659daba5c58d0c295d261a783baae8f12cc8d457458b4e1522ba1c6892e8307f40389240ae7f113c0a780bb03c55cf64b0973ba46a4d2ab9cc62b0c5e1662b9bc5290b315cd603581949f4b0e647d2573389ca5cc6340858eae5f1094176572d8082024ab95c12107155ca600880e6ae4f17243234e818ec62cf23edc6870fb63a044175725a7be5bb2b7cc76d2dd71d2c2d3929526161e6433584031286490445096f8a9ab0ddc2184fa588c20e7c18094d4855f0abcb4c4f898d1207f4b7592409b53113c125814f07151f2e7ce8fa11eca3e247d286d30e2e1dfc37d87cb04721cc46d45723a31a42a4b90c1ad1f355c7e3978298ae3b01ac0cd571b80820bb2b8cc473092d4c56218807126295c5e009819aae2b11c42495713868a48bab88c34508e248bab87d151229a1e048a7570d89de1c92b85c29d052a5c26036937ca98f01b4a63570780860e42b82c7210f3557460c795d0ad2711f4b4957038fbe3bc2b80c6732a895bfe05d82ecade70d3c126926710165bcab7ed6fb03354d1e9a387b8a92b1a2c23f9494adf70d44089838aadf3033c18647e78fce20c2a57c185295d18963128820adef10741a896f5a74a4902181c303103d5bce1a7926708ea203413456f18306070ab77c68100f505363e1814d07215bb638987e8ad271de43b99692add705e49d256e98f82091c1c856e785665a62b72c4e50a395b8e122838aadc309141c856df84620e32b6ec41f05e95b6e0a4838aadb301a403881c0826b16842598546826704d40018132adaf08bcb4a56d58306395aadad2392b695b4e20e838aada30514aef56cf901a0abc218424d889e09343e0838c87470e8c1834f1b9e360c22a26c17f28995b363a682a105955a460609690ad972e9c06a8bccad9309343e08390ad8f08c414c56c582f24a2a9d2c0e127495b0e2df93bead83196c40b4303881a0c0c1d556bfa472205aa15c0e3285549960ea835124c95a9e06f96a6ad7b092c0a48390a143440c850839d23015aee11f8298ad730a54036829cad6f336406a8c54ad6b4e240079384ad671a2c92956b1827a053c015567b8cc659eab57c45b08ba30e2b56c2990772071aa4ac94900e65252b46d5c9197259d4b4656ab8e5e200ab54c425082e0e32b53c0d900555a96048829cad47098419356a183fa49cc0cd47ad86a61eb2b4fca4f14a61b22b4ec74d19715a6e32b865b180d50fe3ee943ead3314bc3a15697ab9231c2b4ac35100555a4e227926524fe0d4c36455dd8cc61304aee85e6ad23199c0f5568f827a00aab46cd5b2bde32f2b44d2272d1207a2b45c45d08b23152b42c45b2d095a2602480c6ad0f07a4913804927095a1622c8cd8a57311f495c55b3ab660e4ab41c43124fe0abc3644da3895a368ab40c04d09a959fe010819aacfb1e9c364567b898215a2b3cc4c10bd959de345847f106159d63299268ace71de436453f38cca4fcaad6c7512b5959c68da966f8f0246e2b36c7df284159ae2d89310acb716c4a205643819e4902b05c7732a05580e3b180ccabeb11dc2184935913a24d2494c451125157ae3a585a724765722aeec63d0ad157263a5960aab8705342f642698d921f6413483bcab67109417a47e38e5e201a3ecc7d90fc61b22ad6c0af059d530e1a794c2ab37114491355738d021652ab2c4e50c29551e2349602a44718f491140a383a2028aa71c6dd29c54e46279939082eb018c0ba475d80221d726cac7c31b29) (q (ReplayFast.packedGroup 6 0x5f44c328347043e2d0cbca8b54a4c70514b9f96f72bbd1a7e21d83c9296a498c99942c9ab3a0b24ab5869f07c2605cad7922907fa6274acf876d066a169c32b874b2c8756041d8879901d6100c92255af87fa4daaacfcc7104162e1a34fc2c9089611c434f559dab3e0b229c0c7c32b394a7666c97f31a591a8e33b95ae85934e041fe849b0652590c9c082c9184e08142358677177611349408497197a11bc645876d01aa55144b989772472229ca5a830d192a100ca67968c8593590c9c086a305924a74237961d092e311c226989aa53b1d34222849b06524a742269281092e1074be99801199a0514b0897890716029cbc78231312d5f4e67d8cd91a5e533cbd68d2ca53b1114b82980112c72fa41028c5485931a8c3a6844509360ca4b2193810686605c164928112c6600461c8cef296a25844b4923510964e843e3929d100a5f4c1ba496398aa3364c1a80d512c50b2622282c930025c12351d643270211b47ad961d089a1a8cc50cc47313708145ed5897a76a0b32351d3811eb611341cb874d09360ca4b2183432e0a11a4c4b986912e6228c4a286a2ae0b30e41028bccac874e041fe8471092e1134b2193812c3a517cb828cfb1a2e3254c4d8bdaae0b126c1948471092e113421996432702517c1a198a11776322c660876d2e0225cc4bb9239109649543d787e31962201c2d69704b1430b24c008bcd19e6626eb9e926a85931d34c0b8be919b202ac32d82a10592625ab21d76f2703590cc4d9380b13f05c49b7589b8676627c222936b089a0f84c4d980109326272c4fc44526d6113424b849b08da11bc194989b3002627661c820b16a9626e62a820b16d1590e23896432c023254c4c844506761134a55975d06860f84666980119f558061f69600b1332d7c10b8bdaac87618cb2158018eda1d341508f1b1132250c63281030f31590eb21989107f6625419d874d0882126c1a198930eda625c15083cb1e362c7c4b0926aac8762543a6847107c2600424d9893065211a4150989730d225cc4519642b12f0c3cc359196b12b2d0c10b8bbab1272f3410b8b54b1232fa410b8b6890e3061c03481c68593072c43882c903b95a462299690b11f4acc67a588da45234429f7c66508a602ec9f755b188e256c2c45c47129a15ede23297b6aa4b112cabb42a3887a0af41b4835d2a4902a615180a9059d622637e87030f2d621e05e81e4b0e70d54c39541f844e507c12c5885999a0f2466c462588760ec2181d2350c4a0c0a351c2a10d45620e21d8816b10301349c2587f8fae1714307587d8cca5382c3dd7e32e595d7e9d2975f00554cde38c9336b0f316f425985d2b0ef0a8421e8842a9571134a55587588822062c39c3e926a55fb634097ed2ae561c6008802102b961be3bf872905295f4e39097d2b0db48e440983639212210c1b182ca8d471db4b80881f06120c343cc879701a616b435158698e9a111491c98690c3e205ac35d2990e76608ac34c2a1088a2424421835d2d995e0643c887b1086229c1a49781060d619e3d187c4b0cb32a46a78ce5068e5e52c31c44d08e261861fd8496ad3b1d2cb4e585f8d12074493f8667122a14a493996f4b0870904c21585d84be0f9c761585b8b025102c2cc3e90779615e08d8646b0ab16049db585384860a526b9c2ed0e7635cac28c023003a039abd4c40d06925ea4183584f8fbe20c2c26c9130fa1612e239844b0d3d61261e583acb08f20d4abb584588960d14ac245ef8cc6191c2aa85eeaac31184ab05843817e0bb2c20c7ab0b8e0d621abc35707790dbe1a5836eb07f0cfc12f8475252160f62888092820b60f4082810b1e85598623d80e52cc1502ea058292b07b3fb407e8f8eb077008400980c4b073008406258378f6e194c0958370b06b52d46975833867e0aac0728ef8a6bf11bc225833f26bd579623695e4af6f19ccbdb560d87d2112c1a2960cb063139429057fda4aa1f1cbfe582f88825722c16c7e5100960ae19e833519c960a612080bf05e1609e02080c4b04b1d2cac058238d561dfa943c471250d60861a2847108964d7ac0fc16b26dd5e9e1aa83bea8c7128ca3157378a520c54b9b97a70b29601614a9805053560760668317276d606e15f9370893311bc24c47e788f21f9aa5ec70f0d910d7e344841324810b261b3835f297a0b22438c43d10e1606622d84691a9d590e3b69545061a19acb215817aee233642328cf4a8c7019ca3194b8b02b1cbc14d581388f21f7c41a882cb023311c1e48c54b01f0944067831cb01b327c1e48ca8b0170f2469858098f5e201ac03c08b2c91600e1aa93528e830c643a0487190da21c445f889d300548ce12f834308e248cac02c0452c91600e206835d05914dbe23287cf26de4d2ac00c34309354666133831c86230c449ed430f8eda4662185c30f08120c2abffc6e505e15ff63d78800aff70624a1c57f98f7e1eecb3957f78dc21f1224ac46f06821252bfac7bf0d915fce2d395e2afe312bc25485e6afdf012c024838aace71dccb395717afc65c5c06357ed8b3213942dc57eb886e0b3abf4c73d0b315f9e0078158afcb0e3c027838cafc7006400780c6afc3009400b80c2adb70914b6d57df8a8e5544af757dda58a489abedc68b01ca395c294877d28421654b9b85b128395f6615880b70a595f5e15f8812afab1b943708390afa7) (ReplayFast.packedGroup 6 0x3a9c77a82a12c4233d2753c3fd1d4d3bd6bc8978d2f253a9e9408d630f5e1edcbc48d189c770b245c9820b18fe618c44fc2c9182a081410b8c7f172611c4adc82c9182a085c5c9820518fe330cbb2833b2566330c3a6865b088e33d463282a1113e5e4c42687af03ba04841fe81c909360a3c4034e3781c60c82573c43f15cd2cb6959834695cf1954aac481f825e41d2351c2a1069610f420880eb2a510c2e0e581cd174d0c0e5dd8205184d0b26164830b06060ffc9b2430f888257aa185d2b305920c0c1e3830b0432117c21d833d090e232446592352472572418783ff05925674914959e861f05845e697572e02207c3448c110f8e060c9ea8c0d07ee52d45ed430b85920c0c67283353032619418592291a825be423b83ff2c850c2e164830307fe0582181d5af05922cb4181979524520c2c1878211067a28ac5178c710b4e1a8a187c2c9165a0c0cbca922906160c3cad747cb8dce1f12187d795245235043a586570b4e4afc6a38c61158e2b2c351810101ea041c18787892c2e25cc47792390a8e204425987af0fc60dd2187d229061e3e3c8f680910a320dd425991b2861f48a42dc80911e960c3c7a146a3867e48a48a585b901223ddc07880fb20263f3c187c0bb285604dc912430b8616084421d833d18e25fcc61c430b99ca31846a0833530321db43514303a5660c2c19e843b04323a9cc0b8b2d2b5e0c0c94e830f08a61f2c1d895c90eda25844b69235109e4d2c2438cf3310a571c0a2823f2da51f2e95f845315ce2bac6768d5b0d3e498c688430f980e5d5c1d8430386160cf410c8ea7165a56bc164922917d227dc4f9975706065f348b283c927be2f6c227823f061e1d543a98e3b30dd0c3ec1482ef083e3e22181c30b04322cb49149757179a0cf4ad78303061e16b4081810917fe02447cf82e51e850c3e21d8ef50c3648f2181c30b04322cb491495af060616b43c681091f3a2ffa181c7490e8a0c2c10c8b2d24525d5c4f989f713e227d47538be9179a1a2419e9817057256bc181835b089e08fc18787cb2482519420e841f2db6497405c944c8f971f2c9ef85810636440c850839f03063f5a3e5d0ad01c206848fa857b1f42476c9be827904ee1f2c71b921e860727cc4fb8be9179a10ecc0b8bdb06960f247aa93332ca6232460887cf06050c2ead782c919ca0cd43b6830b1a82195c3a583b12b025e0c22080a717ea5844683430b85922cb49148bf519ca1db419a8ea71a422b1c56598172b5e0c2c3a2906730525f348b28f890826107c17980b9289a5194844831b073a43aa185c65b088e1db4b60923d12c216b407b8109246a228469c881f061602441cf8f7ea15b435c2c090c4861f1a24187924128ca405c20e80f1071606dc7bf50678e920b2467283351d4e56bc83385ad0f1a042469c8f9d81221cbc7ce50679a4233943b68ac715963d54b298d4b269625cc4bb9239109649543cd872130113d563b6981701c20c3c7aa8fa1220642848fa839f03064f7c7ebd6ed23f13e860d085810af6476c88a839d073e42bc40f817912ee4e94425802d01161e6c4b88fa09eab4df413c8804861f0c3c2c091809d4f5dbcad74b2dab5e0b24aef978f2f2a3d545968211184e1d3475386ad18e2465c2d3981123e2051491285b89d4f08445178a2b2f2a533cc088ea6965b0b24ad795df2f1e3d54be88ca91a4211143a68b2d0d5a350405785a72bde57ac8f8896112d216e491a88f3109613bc9a58547255a13746a584e523b12cb6bca94cf1a0e199c654874d18c23d546908ac715965f447538b2d22c63f5c0a38d472c9a1edc8b34fd783ca41441bd836721712cb675384651fae2cb42d680f702120dd40488f4a965b533c33b92950ec6482c596837b0ac243141b4836723ee419c0a3964c965b5f64a0c866703d207942098417026e2cb41934fd79d4e5064189942b026e3f5c2d6922506e93f5e3339419285604dc913841b03ca14a4a6781d11fae597c1bd906706ce43127ebd11323e20e742bf985721593d56bca97d11eaa084421d8c270e9a52bc3568c712d2e169c7eb54af945e28aca0c935328565f64924802aa833199c0a19886a6a705ecc014f55afa232a4222874d1eaa1ab46a085a72bde3f5eaf591f112d21c8412f85b9113a0244b63978a9eab5f44630846b195219dc5638acb2f2a533c68394cf0e9a3a9c7eb85ad01ee040c084837501223d0c7cf8f4b017a02dc1bd80e300563d9409b83671ea93f5e12f874d08ea0e5c94a87630ed23f5cbec8327084a105c9a98915295d3f5e17c81a12832597c7eb9102acbf199c2b0965f2fa550663a691131faf506412c4ea79d4e465cc0091810ac25f4c7eb80eb202d60062d6810906ea02447bf57d38a52199c0e8857f0ac2191c0f28117028650aabcad795043208445d3579597ea0814630578f85925f44c3283470422309cbca8c38abbf4accaef48cf919e4d2aaefc2c92fa256bcc328347043210ecbe6868924a6577cb4691630d5a61aca6791650eda6212b46c74d2d3a6034a678c94abbf2eec5f49801179956be16493652b5e590c19a92b32bbd590e16481612b3a48a4acf936525661d2c32b85a72bbe605c3b69642ab5f0b240b0959d2452567c9b2847725664d94aef83352b5d577e672821f16a956bec0c96f8ab3f350410f8b86ab3b0b249b292b30592))) (q (ReplayFast.packedGroup 6 0x446487782fd230d47663469364a39718f42cc51b38cda17e28cbc0192cfd460659d9167969658a45b749a18442268289fc67502e207d23ddc7bb2fe944562ca86470b825ed244dcc651136551286bc441211142be0fa81632f5142b695d81c89e873d0ca5550a1aa8a422694695c8a0cf4a3440b502d8dce0c0eb25875685930844623411982320ca418182c9256260ac22694aca02711ccb004fed88820ec27dcc6652a193cee22697189d770f841f683589d03614474086c88b0f01a4b94809282330b24958811888ab0fa412f93db1df10e660388196823304641648303073211549b283ff0b0e1a1cafc882b224a45a47dc901301e25adc7bb839f298e43aa2c3c11905920c0c1cc845526ca0ffc2c381d110121f7c3ee91251d76404c07580f101ee5adc79d8fcf0d0e3ddc8a580850122022cb8485b921d6199c29480b7073a191c015811b21113f5e03b92c89f7345a4164868710560c6c2c0858d21d6452c89f839f0b5a4f8a75dc1191d4632b475d90eb073a42227bcc72910091156226958487330b24958839908aa3de408c936507fe0d1c1819229100a1cbc1ba85b91f1f16b48f34f79868e0c0c914811926ca0b243ee8fd701d603c407b8f790e5e0a3c2dc8f8e9ef34afc9148fb90b723fb47c791ed017609dc1e184cf2206472c7bc91b29faf0b243ee811926ca0ffc1a3830324523f5c7dc83750b723aec2d6902d1d4632b48504fd787fe1cbc14783750b72071c2d68cad204d3ee61ff87e3012248940e381371c56067c03c851e9eff0edc2184f3b945603545364cad9d4e32b275dcd2104223152452cea72efd161e51782111595115618182c9089a11ccc30431980420d54a9c4119859211fc34581fd276e0c0c22a94ab019a3bc40e888090b0e60acbe887730632114c914927f08620edc08c973f1d764e943a0c6b10ead161e164880906061a2c066876308aa52ac7dc93b71efe0c6c23f81fd03a2161c79d84550b0e0ffc89282c910120c0c34580cd0ec652ac7dc93b71efe0c6c23f81fd1de207441db874108a6229439692992d1a458a2c3c45505923bc43ea847f064a2024181868b019a1d8ca558fb91efe07f4ba093b70336009c08d81132562161c3ed8f9f87ea5ba279dd61108a21a8c04d927f28991d069db847f019a202493f84311e761d027bfd70305913db612096fe913f19942f44411854210422c3c1d10b02161c8a586470b4e19943338f7f1a5911567b68329059203343b1847f0d160c0c0e8880908aa227c9db81fd08a63e7c93f8fb9274a3f4605d814303c53ee6bce862515951156164847f0d160c0c40484552e8207f47cf8fa188fe5c0c192819a9f3f114c0e8811902260b840f14f7f99da3504688869f1ab53de602f939088ab3db444f82c8876f0edc22a4f6d85920c0c226975d07e23d0e778844d2eba11fc34581fd076a5d049db80cd03a2202422a84310e820b840f1832525cd0c0e7a18f9d1eaa5e540b082c91e760c0a79ed3271e7a04047b64f3b88fe3e241208f7e82133de408181091e753de67e880fb1ef13dfe77887d507fe1a2c92980cd276e0c6c23f8f891efe1f6a7cec9f304322b1a7bfc08b2ee53d564fb821915953d0e181984b05913a9e010801b01cd3a2e938967d0c8d3a0673a802501cd38ee2c685810a35258e3438579260d22961ff9805100d227ec0e834688ab046440c4399aca20b22181c303113e0b24404979503a63bc4066868b08fe4edc92981fd02f21d0422a83f3114a0e64654821917752296bca847f0d1607f40bc9253019a4edc18d981d0d46229410c89f713e65a9a452cacb158e5a9a351c3f3048a022c14943998e9a11141649795019a4edc18d80cf0ec65f441a386a317ea2f345f4968505423a2c89290eb07321042351c219015634843518ce488ab11549c148198f520d62181c89f059211ccb0e8303192a62845ed833b0e9a1114066868b276e02ac3b19253019e0fe467d849b06863334351c2a108c2589a181c2c90d460c0c778889f07f2126c1a1868b24a64edc75184731de21f545278a531c765a7a351c89f10320fe424d83432e0a0a8418582c908e6125c20a832908820c9435196cb18222e9c33a8467114a258c1a5817130ee21e40fa48a588ce1f7cbc083bf02c607d2351c3f909360d0cb8282a106161d3419482c90cb602ac74097930d461ebc4b187df1001206644f874d07f2126c1a18329059211cc77880cd0d164edc3e3876324a607f4067816310324edc75187130faa3a9a40cc74d08822f345f482a108c20d2c351830d0c3e228c4528909247222ccb66881906d20eb2753c1cb1d4d3bd67dc836906ce57a4c3a4ea78ec61dc477a86a314e229b475346a388c21a8a77acaa515423a9e3648e3b9f120926396808b04920a6244fc16126d6625416484730d1607f40b193b7019e5804c4c889f312660749ba489f8676111406687631de21f1c150970331220d2c2308411061a072c4528b1f11666122164c2c9113e353c10c821f04220cf460a8b9318fe38ecc47843b24523584ae4896d109e4afc6b18453160a2c2499983c70d12494c698869f24c6346271dc2c9113e353c1088c7f043e2e4c10c8c15067a4acc661874d1a9e0d1c8b186ad299e346434483ff24a6602cbe6489f913e568471d489f913e0b24661833b0e9a38ec9408d630ca6) (q (ReplayFast.packedGroup 6 0x4f9c4918397215214ac2f5923f0b8653bcb8e452b8a5637522a9c23929ee0b0c7fa934f241514ae3f887ed242a0a2c868988f06d20a3c2e5852b0c1642a40d585768a57177428c855330de482a269c7f11e2e1fc43f685631bee485429584ef283a42a4c478e271f36479c86881ad2a1e0a142e591570aee0dac83685dd09a616243c592108aef0e741e988b70aee4934350452bb11e1fc46fb84ef283a42a41ce872d06d21b6c29584191c4e38fca0185cb0aee5c841e94577917222dc4a6924d0d4d14ae3f8870d0fda1fd439684ef1bee0944118988f0aee14ac1ce86028a5712a49b683912da60e348fc940309a2177421387a90cc61b2429586470c121f6c3f44603b11e0da4277941d1bee158c39687f50fe2180ca348e3f280613442948f271c46479c68b8e630bc6109c21083ba9cc762740e285a916bd345e2d48689188e345c0b481c716bd388e67d85a923cd180ec4783691bee158c25484ef0e5a1fb438687f10fae1f9430186090d92388c7138e3f28061344a0d852b0bc538fe0168051313a550a711c6331e0a1a542d48cfa8aef08c4a0e822f003a0054276940309a21f946ef84191e6e388c1c683690aed37de3f88f188aef0e745394563895213bc396870d0fe254247dd857b1f82158c211841b101610b44068df70af21b24b008f33045208ac2ac82f51c7e398c1938f2f058e0c1451b45638fe23c5c2778fbb0ac615da6fec76d1f4915de6bd8dfc8ac73eec27785770af61fb4386800f00a215e427686030ac64bf4c0c85b89f8354243f88ff49bfb15dca0e872d0fea1fb438687f1280613446fe85570a9e178c91f92f3003a15e4a814fbbaa12623c3f687f1314a62b4145828f0a2e62bc7fd8fe71f763f3c7fc8fc106d21b6c16182391102493419a94b8b15f62b414787f10202455aa76c3692a0a221c45d94ecb15b629c3f8950901f63fd2c55d0373153160490858a78fe23e6a98cd31927cd6296a84827f04f2628e7cd915701fa3fd2c50cf9b23ae13e48f3589d9f3606cc8365895b12a475a83bc36706d241dac4dc0f322ad62667cd84f5237d62568df84f123cd624e9278922aa07198ca0d923f0c6a18fc2e08e8b2a06109420f83bb105e1fa2c48c0690125623e3fa87f12319621e1b482c304711a9e3dc86a729e561be3c89156b0d743248c29207007e5412c32c3692375414e1b69052b0af13d47bd585192e648e46b4584b8cbe57ca2b7c6630add61262098415283a01ec1dd58358cf256a2c15d75d06e95f9e00d97e6b03f13d40d691d7283a42a299cd0cf28f64ce2a33c43506721d34a33581d8cc207aac0cc65d247d605e008800f011a42b2a12d6650eae2034a1258118696607ac06c5b5263d602e1a2844b2981602623d868b276e07f40bc96a6b0070ce42435801a56655fabfac3c9090d4dc615093712a8955e6a5a87b72af15f4e23581f4a4670f84919563d8cca58f23aec1d10eb944fe231913ea6a70f9c9a94a1987e62862b62c44d2eb9582e09d96c485670accb05569b8c9e5a6a6cac4511b295f4632e94149b7300ec6dc57c781ba5f1ab73c7752dcd10ae215863b0e8a106417957c580664312446c06711193ac6be28eb0abab10ecaea54c580e25312b0dc0792c355b5e22896b12dae0e4aba4c46519a147e6978941d2e91336e22f845b08b2336a884cf8309fa3e42800d109200240cc17e900aa21344248fc90e0af9b111440a540583125012bc8c413077d5e3e3f48802af13312c9a58c62af0310ecb5f414d87ee0532a73c13929cd5dfe33786710cda31f2bb9c6ed09a95d962408430aeaf1a0430857299c565aa28e5c63523955c6603c84ecae071c7436456ff809a1342ac2c5672b090ad615a8742a64f4c9c26756f99196121ab4bd6951f065a5c7c856ed8d5613b2b74c41d24815b4e20e841307194fe69fc8598ad97008400980c6ad6f08a4b5b49a1844626829a6c6390c86163a0aac449269905062278141071a0e4411781552ded050622780e101b608a412593a52dae0502b63c501235157d60e995f4ad835ac49135695ad2a46d427a91ccad6f08b4177569fad2a3e0cb4bc4f31f0d5a5627d8501233d5a36326864b1a795a0e9c281e2ad031d1431d54e78b8e539ab3fd67f17620cc45d5567f866e0cb45e1567d85860b047f5565f91aa133498286ed0721053e0a784ceaca31b8ca01536d848a01441c843af88ca4db41d7564b97ee02b46a154ada55e0a62993c0532959053e228814f1e7b01340f14f399e7a4c9c081810d1e71590e22896d7071e0e3411496b0ac4f199c2b45431845250c2728c71b07723942ad7c2292b5d58860568b94ac03134400a86c89afb1acc6be54e786a2539a6d6c6ab1b5957e602384d0abd3004400780e6abbf088c10d8becab731a1cb3b847f283a07f2ad9c44f2d0556be1158292ab3f471c8ee84fb1f15567637484ccab0b1ba4b4040b19b0a02c2aacc0af01562e826c8c0371b215286404834f294154e610d8bdeaa1b06dc0fe54af829204e49d254ad889e013402895b2a95713b435b85c8a60f0d4498353838c061612983c139023d4ab603880732e914a760568bb0a4c711440e8925da4fe5a54218510985fe0bec88451f9860a45428fbd2392bdd47d619b8331182d47b67e382c72169476eb148c5a93ff287caf789fea30f43841ce9082a1df) (ReplayFast.packedGroup 6 0x366e72a8e0b1c9639240d686d12a6135c672986f500123d5c12c82851ae21c4c7918da11c423b9c27d8939035a22549268857126203ec041948d1ba200c479a82dd14f638226b8c6f500123d5c12c82850852108c1dd871f1b360e746b88e191c2213ec9c78e1e9b371bd49bd924d1262224c45d86ab050a00244068ed91c3e397c17c833f0eb238947998d931b361e046cb4e258dea00247128d9327ba365a712c6ab0dea06b44288e2507a5397e37a937b249a24c414280091cbe387a799c009035a13ec1e98f3706b64eba712c35b005a093a70fcd711c3213eca468e250fd6387a72fce5f09de51e272fc6390846397c7998d9b1e3e13ec3044f3390121db430c8d289cbf334c30ccf0909f6363a12cc00905361ca4114842908460eec004829b0dca0964406880b1f821b242558de10e5e18e431f84ab0c3210a421183bb10122a5c56b8add0f9e3a94730839d1c4137866c78ed909ea3ae212cc80d101618e4404870d0fd2599c364400984e20a0c14380091f76378412c8e5f0e323f0478185791c9d3c0e75c84fd1ddd397e21484230776202c31c88090c7e18443f487131c9d09667dd80090506397c12c4ee3aafe5e5274ac5791d65378600484ef1bc2507472fc4ab1f760a1c141828b101a202c11488030dde1b2438a8e4f9cee37e63c48f0e9be71e2477d4de18506002412c8fba9bbb1f8430744df8f263b4a12cc2571db213dc73b878f1ed5095e76c84f31d7103e63c48f3280130a2c004825701f23b7212bc00905163f3c13894971ca903e6004828b1f9e49341438e9b04e239541418e7901f23864405880904b237a417d805f039e095c1d986f5072e37e47914259851609c41418287001239e42558fcf249a3a6c72a880d0c8610bc31c86310452163478f870305fa096426f839f266e3c8a26fcf1f1cf21bac3c28f1c81f3018c491839d27ae3b7412b8fa51e3d00267e7924d050e00246f086fd1c2e53cc74c400984e20a0c1438e771f0a24cc46980090dea1bf407c8fb680130a0c7e78e77249a202c404800909be50a49bd83971bba37cc38c8df98c1a1fa26f9d32d249a4f5c9bd8397101620246f987e90e264d247714df38be6138476c4ddd9f9e49349eb82871be6377474f858d292e3a426f9cfcf249a4f5c99683b31be63cc42c68de5a6923b9a26fc00904e23f3c9968de509be392a6f2c271050e0a0c73b8f851266234c07c87151bc903e613884ab008a203440586310c7e08a47e086c91c921bbc1238e5f291637e40db8113294d0026145827105063f3c73b924d1016202400480f90e321834a0e8fc10fd214441cb8e532852096417e8de71c76043477d40f981f237861388e52801309c40048e5301f3019c76c400984e20a1c1418e770012378407c4de58f1239726f0c57b1f4615ec6f087931d2937861cf8dd98f263c0a07cc00904e20a0c1438fcf1cee493407c94291be60e7c6ee40f98c72108c3c98e4f0a223afa004c4ab0852108c1388287077a0a0c7e78e77249a2034216880b04523fec18e80f91bb250a417e8df10e2a3f043648de10dd615e40048ded0a7637926ecc4ab101a202c1148dd905fe397438a8fc10d92392437585790012396429d8e4e81f309646698dd90a2203e47274ffb84e23f3c9268ffb04b2394a7fdc2711ca60a0c73b82fd0b1a3c3a7e7c2831f9e39da7f3c7871cde1c547414fcf84e20a0c14389311f0a3eea7e0c80d101608a425486f10d913eee1458f089f4b0bec2c68de89f1f0bf4399941e9f0b0114406880b04523e142558f8f0de21b2438a878f0f121e4c7948e411df53e3e255880d101608a47c786c90dea1c54a4987891d893e3e37586ef1f1e1bf43c78e589f1f1e3ca468f2a9f0b10b42118f851f1e3e9417c831d1f761e4c2c08e4e9f77237c76c4fa59f4a3a4472287931d2a1604a2d8ddc9f6f1bec37e8e4a9f4b20344048fa50e261dfa7d2cfa51e2a0e7ca9586d127c63ab27d2ce4b0f5239227d1c7931c9d3e3e3c787931ed53e167c287891dc53e163c4878f1e521ea476285171eef1e4c77d4f6b9e1a145c7774f659ca639dca148de69e6f3b7475e84f51b253b2636886cf1d913c1638481cf249e3b6a731c2c3265538fe7f284f31fb5389e1618fb69c471bb4c0c4d1782b258740af47a98da213cc9d946a7889a078a350c70b0e2e0a5a1bbc3772a75182e40496928c1307f41ba460388fe5de22c4c67f08e207f2269c52925b504163f884d3020a14ae13f910e820b0414277988f0fe214ac8df981f1f3514ae3f881050aa6134c295857784f2443a2a9d89923ad14ae3f887ed311e041426998991f1e154c2bd85770a563e8c7bb8f65007e53b22bbd89b206d154e87b8f85234e09e42bd913701e6408a269c7f10fda623c08284d309de46fc90a91e70aa662647cd91d7006a607ca0e857b2152158e81b839d3136550c14290d08aa70a2c14790d122ae00fca828881249a154ca0e91d70e12019c0e793d73155154ea828881249a42a4491839d00c6475c12b857b05f640da269c59b1f1d04163f885631bee134c082910f04fe09e47cd810b22ad14ae14582731ed50416881827f04f262848a58d7b009a0412269c5630fe2479c3f8856309a63c5cc5085190e5a13bc02394030cc60a3c1458df7311e1fb490a91d721a2455c1b486db0aa62204443924d1176))))) (q (q (q (ReplayFast.packedGroup 6 0x42c73f405d80ba0024018826d045201943c98e6e80cb203440584ab2e050176004803104e6203440582291dba3c74255871d0dd61b22004c0091b1e0174018826d04e603fa02ec03104da203440586fb09f6017425486f12686019440693dd01fa05dc3c48efb19963ca20bbc80d1cfe332c73940fd8f261e1c741405d80ba4e4475c40f9809e5442018c0f900620a047218009020e35e207cc0091b1e05dc07e80f909f6016c43540f981fa4934498888f11a605dc018828101f20e041448fc081f303e41c0c3811cee3b24a9585010f1235b21c0c80b07021bbc3e285cb0ff23b3c368850127d903e62cd84b1072a03e421743958962166c1ca80f99cee1fe407c43958dfa1b941ca84df0a1239ba372d70d1bb5137e1ca85090f1e3b821cac6f1085a106c318863f2a1e24bc2f582f307290a2614487931fcd0a267398ed30e2a37ca07ec05b02ee00c414080fd0a0213ec14440f981f235c4775442f8d9a1b3c7958eff1c023b92144ce7727ae35b207ec031050205dc07e81070dfa016c73580350da20a2474387250da224cc49b88d310ae4fb4a4584e10b9637fc0d0804f06fe057408981a91c190a26368880b07021bbc3e285cb097a4a6ca9540fd80620a0473b805b02ee4f5c1448f77051205dc7e080310e2603f46ec842f0f1e54f426f86e506f61e4c6dd46e58f263bda26fc6f1101a0e0411f8f2b1b9e159c3af442f82ee016c144938f1f821c5426f428980b64f5c7e0817700620a24140842f0e263c3a217c78f00b64f5c7e086e50e2a10ba372cfc10e3e3804794442f9f821c7c2c08f64872b0dfc9d74177801200c414082891b2603fe0838e78806303fc0188f0881ff1ca411486e504b20a1407f880d10163f0436481771db1097633b923682ef18e42118809085218fc75c84f51bee0ef40bb872f15ba2a5c3e7860f15ad05de7308e89085a108c3978177063e3cc417e8a6281ff00c407f80090452364c37287291f82360c12c825d1b421fc46d2425d9b0e35e41cf93e30962378212cc80d101612aca5e403180621ea2029c04b05ba4e12018c03100121c8414d805300ba4e4427d86fb072a019627d805d271d014e01880090e420a6c07f8065045209647248ead00b6014c9f8924d126210bc2818eb30af23b143c0825c885f1bf41cad3dd04bb0e5476040539d5a202c4048ecd00a6183438c941d0d961fa4277839704b9096628086d104b2215c49b952b1ca5096607f8e5300b606d42704053901a190c21786390c623b3475684ab266d00c607f80090e420a6c12c87a900a6019401881131ca61bd442886cd0d9e0e547954851805e13ec4b881a1111a03a40388de680a700c42f280528deb0024390829b0dea3f0436686cf1b9e3cac16e85671b591bd612c87a91ca613ec9c940319ca6215442c80311c05014e27d805d09ae3f0437a86f100a61c84004880b09aa543c3e2852106b608fc1c4855b12b6394c42888558366380a428c08310a2215417c88bb287a0d1a42cc4fb10b1256e01780311b550966004872105360e542588d6d0f023c3207fc00901fe3a3c7e0895b1d221c3c38a829b04b23a6a4adc0ff1d1e3f044ad87291d35256e07f8e8f1f8200246bf8e4500b61c8427d829b0dea0e5474e938f27b903fe72280ff1d22256c74d80091afe016c9c8495b801235fc07f8e9109ea39141428e671b361c2c4ad4d9b9cce39140bb895ba9923a7a0bbc80d10121dfc17c88de81ff20344058229095603fc74d86e5297903fe722822900ca00246bf805b01fe3a942558721053605dc38a82599d3e1e041ca8e9c82ef1b4438380091afe128402d8227101a202c40482290d921bac3778e9d1d42548c3cf89331262249c926873304b63a7c17c877e81ff12ac4068643101610bc31c8631101250743068719266e13bc3f486cb0e5a0e5c12e8e9a80cb3a6412c828500122034405822902ee1f1c3d480651caa386402d93f1035a223c44a885712b63af4250803501063cdc27f84ab1de6255c1ad8d9b1b86090c07f86c89b871c1c1139649049e3c8436586eb0f3e3c7449387330af23c7a6cdc04b1b8603a42bd8de892b70a1472a81ad0f8e3f0407f93af06b6255a07fc28505ba370c07480ff1bd23bcc2bd85810e3d019612c817700ca0e544ad87811cb1256e1ca87a900b64fc444a88570f02386c0d6895706b6256c2708ec092b70e549d782dd01f6371a032c17704b21ea437c839512b639647058e5d0d9a1e3402c81ad1ba21c944988937265a215c03284e11b35374628084fb1b3735c4725495b872a1be402d83b3249a24c44ad8e1d1c364f743c6850109f635c47084395901a0e524adc05b07664934498889510ae1be40d6895706b6366c4ad808301f64f74365802d049e0b7c16e8dc69b3706b402d83b3112a215c27084fb1ad935c638a8fc11d2935b676c8eb91e1e1c547e047a98012363a1cac2df2f7105de12c8285001205dc6c78e53072a1c6478a44e18a0254521cac4ab101a202c1148fc10d921b2c1ca8f0900b635b470b43959e12140475c417784b20a142148423077600246b88fc11bc23d5c1ca81771b2635e4a478d8282ef0e540bb8d9a872b202c4048e191c4238447078fb70fd217cc27093d90f5105de1ce81ad02ee248c49c8edc82ef202c4048893112a0e5442b8177010617cc01a87e91d99) (q (ReplayFast.packedGroup 6 0x3b6476b84ad095e00948128829112e223c44189211cb60ae483097e1018e07842b08647239e1e042be91d0912f017c37e84ab0d7e1ae412d83b305f20c148ea91d10efe209c8eb48298956409402f801f0dfa1f4486186bf0d7200a444b888f1272096c9bd83b321360be4182839723aa47443bf93b71052209c192819e912f12ac7f284a9233e00fc35f86b11106248411d82b90eb2473a3e8c4ab0952467c002828b239a13f48e3828322721ea627784ab1db23b5c3c4878f23a2475c8e788570b7215f439bc55d24e11cd6279912a8d8f4504278912a8beb12ac25493d32189173e1608ff08b9b17348d484f323b9173627b84f1236909ce8e984f52375001625484ab000a5a542e685f50b9e1fdc3f8827310361b1c13c8107000a12ac25486d9a25613d489c46c7800a12ac25486d923aa474c87c879f27e20e7c38386c68db313d48de91bb21ea1c143cf93f1073e1b1ec26889284e712a425580052d2a173c3f887f70b9a17d454b86c70e6a00d427a91d523a61cdc87c82730db2430a39bc4ab23a64fc41cf892b1126418445d821d06b60f44241883a843b00a400b84a9095e087239ac4a909560014b4a87f10fee17d4014801f002e12bc8cf91bd23761cd4860827321ea24b449585f30bee417484c819b032e11dc978821d843a057239ac4a909560014b4a87f7237617d454b80330db354141b48887117620ec24181b507ad1b1e25484ab000a5a5427785cf0fee25c454b86c70f5216e2363c5cf152e20ec0d084a909560014b4a85cf0fe21fdc2e685f509061b1c1cb83d5117222dc441924d0db200d427a91d523a64fc4a8290f904e6430a36cc4ab0952467c8dd93e721ea09cc86080332a091b1e0d084a909560014b4a86b909de173c3f885cd0bea299c4b88a971bc21b1c014801f002e071c0e4873508e24accb7a85b92592199c0af835b0db213d48ea895721f11cd625484ab000a5a542e787f10052007c6c1819e8db346f44ab90f48beb001425584a922ea13d48b745cf895212ac2a945cd895212ac00296950ffa154a293c6830c8d08762f3866502ad001625584a9000a5a7c6c48f9081331d2c5754005800a1ae4255801f09525a7c7c880990a4e0e5c10e87a90aa604143fe8f7b1f321f3c1cf8afb1ed25084964452781321afc3588527153e1ea454e87570e963e4a293c4a909565a7c7c88105095212acb4f8f9107d23dec04c8d931f2e1b640028f8709b613647cc879f0a4e206c3e8895312b2253444b87b907660da47b482731ec5149e25583e910023e1c0028f990bea02644b8859b152e08743d48af715f620ec327846d0d1e246448d923524725c041ca8a691496097c1a1983f05562b5210ec4ef12e22a5c2dc409989de25c454b85b9095212ac2a980991f2e364c2e88f510b9e173425c85cb0d7212a4255969f1f221b640028f8709b613644b8859b1b162a5c35f849f0ffa1fc47bd8f990f3e17d410e930d123223a4293835b117a3d8c11295050e6a220493b89250efe1cdc7ca48bd850a09cc7b78f69073e0ecc44988bb090a0f4239ac6b1093e0894a828881124a1cdc39a8f9525323e4a293c6b10052005c0af815d034248a41278f6306d2550c3e78a8c843b3e643588f970052005c58487cf154a08740af8a8706d248a41278f62843b0d3ca7c8a5306763dbc13c82852da64bc204ccd93096612a42558a971bc20264343979d023220d47aa40999b263e5c2e785cd0ba212cc27784a909565a7c7c886d9000a3e1c26c89710b36362c4ad8a971bc219b42a98105261a1ff47bd8f9912321e7c47485b91ea2172c24f8029002e1a1c938855d0cce157c7c9815902be3cfc39a81a106b6026429388c1117a24341eb821d12f900166c98a97095212ac6f0895b1f2e35c46cd8aff15e612cc57280050d0e49c4333821b13dd00166c985cd09662a5c57f864b12fe12a4255969f1f221b644b8859b1f0e362c24f8b030cde04149868f991232247c382879f11d2212c00287370e6a1e52002c9271222236c433800509c5366e25484ab2d3e3e4425584af0d02366a6b8c6b1095212acb4f8f910d7e12bc3d485e70c561d5c7c98d71314e183a6cdc1050c1d364e2548f829b131fdc2a94d83895612bca694d718e962b926b6c39f2631332e2b087418d7e1d0256bc56105ca031a54bc4a9095637844ad897110ae154a4b8c4ab095225c47c18f8709e23e2a4b8c4ab095225c427c84ff233d25c625584a9235213d48e3495b895612a46c44937ae2a28ba435c7471249216633d8da290af12b425786910d26191a378c4a90de12156927950490a3196cae58d688f53198cbf8475f895612a437ac72f0122147a378ceb91d6e49c2372c72f0a35137e404867d24e104ce0ed81b10265020e8aa85f72105016602c8033035a020a25ec1bb2e3910be217810701ea3d12217d00b01e23dba1cac4450e9a193c40b4381889a4fca18ac5e92b5617aa144c6d71cc508261048dc485031cecc11875682ef00fc25e410b8d2e20ea07fc80d10120c54bad40fd9db2363c27c8eee80bb089ca3140319db23c2427b8f6a80130174004803104da39bc08387a880bb01743d4803104da09cc11480650dd603fc07e80f30f1e3bdc2bd8dec81fb39fc73987810af23a0a02ec7a9006209b4139805d0f1a042c73c405d8f5200c4136805d0dd6) (ReplayFast.packedGroup 6 0x2ac47e483fd08e220e41478d1703911b5e00283170b222b4c1ba874b0d7e1ac43ab92b314c6074c35c867b095a12bcaf9864715ba1dfcbd145918cbe16cc98f43178cf6106439086bf0d6212ac00f8017095a12a401285b5301a14742c888590cc2197c3b18757018a222407383170efa1e543a086d68f2b0a2c17847418bea1d042d387948e83250c4a2923524721d04b0b89fe91131afc2da869d10b21ae49b0486ba82a0dd242bc85701f6041c7e448579ee204047a0482981d603c47a047d19e8e03ec7d547b18b021a7226fc1d10cc2137a3a0caef2bde2962382d2290eb11b5e4f28205143d173678e8f290f1239fa20cc0050e0a173455886b90d62007c36183751b82087c10c86d70cfe268c4ef957d2c6e1984a2984df24e2106421181e7244e1824ae387c525ce5e3a382c4ab095216d428d46d7800a0dd410c867f03c2277a2e6c3fb0d621b0c41c85cd0cfe11c434c84970cba112436a45cd90721a742da85cc8dab1f1440346c788921f122fac74b0e9a292220cc4190836215a2e6c00506e9020e04191388aff11c4a8f457d830618422afc33b14a51576237933e8a5714d425f43d5b0164b2211dc67f03c3198434c400583c212a4002823b0b9a09fc29590f500ce0a441ea828b0bea12ac2ae989509521fdc3f891bb237a0da41d9839f262e0f422aec4a9000a078411d85cd05220f5414784850d8d14ae25481e1047600142e6829107aa0a2c2fa827f095613c401f90fd00ce625408287f723ca15fc8f1449f873e47921ead16f09e245e211dc3d5000a08ec14590d103c214ac033849f07aa157425491bf24161ec42be8881206e49349eb98a88a570f54002852b0475127e1ea800504760a3c8ab43d5800a08ec148827f05160a3c0f084a90fee1fc41ea912b223242d4870915322aa00fc033857e87ab08ec3f887f7000a0a4413f828b051e15740f084a90abe1c241ea80670e0a1d044478883093e43048b791bb0dae621a24fc00504760a3c13f82910fe207842ae828b0fee157c38483d500ce1d04447888309521c1424f86d50f623ffc85d90cd219e1e7c1cf85811f1e432a3d8c2c31db51d069eb825b0e820ecc877858120291d06907858120691c168db90c924124614903803f0aff21541d943d583c21574002823b051609fc14887f70fe2157c38484a9039e223c44183d530d646da1eac1e10aba001411d828b04fe0a443fb87f10abe1c240e7888f110612a41ea86d7058608e42be986522dd0f560f0855d000a08ec145827f05221fdc3f8855f0e12073c44989131176033c014801f21764334867839f26721e7c3e985f3090a0f549b4457d85863c122afc49f095243d485891072216443411286dd007e398c3cf870510d622021eac1a107a908ee11d81e1000a13bc35884ab003e005c2548025012615fc279901d0e820ae42af90c10506093c89580ed1c7e031ca6597e08abf1d0415c855d095207842bf84f3236e1f442558d81002e12b42578025058e38fc063855f0c8e15f4b37474183c212a411d857f09e64074030855d236e1bec00b84ef003e001404987b1218220a44908881265a138c440924d03c201842ae84a909e646dc0d080050be61d048de85f7213206ec0db916f20ba0ecca6e90f5090a2222414c4a9203a000c01d905d036e06f484c916f03de05d4414488984ee44aa3d8c1e109e6001425482830f611d062548741105343d413b87b18f1e44aa3a0c881249a018437d86b90d8612a412d93e7060a0e5c8dc87e9104e46fa2bfc23b0fa212a42558d810aba078400286b90052007c36191b5205e47ec03086d50afe4534146828304ee460c8639105007e1c243a0932b1102493499694f327ce0ecc27190a3072e48042f9819f276e1fa23a0c709095246d401f82250daa018424f8017095a12bc01282b9058e3fbc063855f0c8e15f48fe8733060a52e44478891112a220c493893f11ba54143b784e323fe1f2490187eb240115fe11d902f0afe12a42ae91fb09de1f442558d810f0a47f4901857d10ae49c42af85b88aff03b47f7423b8e8208ec2c091fc847712a43a091b50aba47ec36a80050fa212ac6c081e109de127c38087330f0a4534901828d050609dc42b9183218e44142dc8225007e019c2bf853524e2157c7f7823b11022224926892511160ecc25f92010f621fac8ff47a98fd603323a0c1e109e612a43a0858123711d062ae84a903c213cc3c091b68abb332c2ae46f18c56489a2aec4ad0e82157425787450f52001437888290c8e19ec2bf8689112e3fbc075902e912f0014148828b051e1afc3588759112e0bb420f81e90926082244bc45308963b8a414c6bf0d62106c21680091e121d6414782ec8de31d042ae81e1095612a42798e3f0de215fc075901c8fa312ac25482571e111ea600284ab09523604147863a83c3001425581e121f209dc89c827f239a12a48cf84fd0f52471a0f0c4ab0952467c3e890c3007e00140f091c709fa47341478291227245d424291d7020a1fdc8ea91d3073e0da4a8292ed07a11cde927931c83c312ac00281e1239a0a448ba87d1218613bc00f8017012606848eb84ab0952467c01f87f70fe2474c8ea839f2a8507862558ed91dae13bc0f0858123a21e048e791d710ae16e42bf873683c3005c00284ab0f5244e414691750952467c3e890c3007e))) (q (ReplayFast.packedGroup 6 0x157e9a5976f152500a601489a284130cf43ce4029800a268200fc44703b9001618b8099003e157c00f8005062e02640148221245208242d789bd062e026433789a9000a112c35f86b10eae1d2c3af85cd13291d7e19a86c388d2566200fc005089617d400f8317126d007e18b8099041200149148859003e12b436183170132256c2d7821312a6287c501833508d21db4ac146c3800a1ae622585f5868a4a1a2e6c6c325110096236802487ab19bcaa2401f800a112c94b80050d72007c1ea44ad88de0d04948419588964a5a002c005032a0c5c04c802984422612012c3d92a01005e1a1889e800b005c25683170132082404c800513dd005e00b83430b9a065418b8099041208844d48991135e26f4bd68994802f11342fa85cd089a0654014801f002e00944f286a702ba0fc40aa849308e2039a2e6c1950cca07442e69271062e0264344855e8daf0fbcb2745f590b212ac01297392d1106562568317032a1d7c2dc41958bea4a0422685cd062e0264a678667032a489c09086890d02193c10986d693bf11a49b845f5862e02643af80050436277a2b4d589072912b62fa86bf0d6212b4254856910b212ac9bb49f7889a53022fac6bf0d621d6c4fb85f523bd284e16382c12289282623792a493ff1d3caa349f7862e16bc04c45cd90b212ac9a68809062e001404c85cd13df166c2d88a4515ba19bc3a6954706ea4acc53145cd862e1afc358875913de216425584a90bea17347708ec11e3a16e470382772722019c72c49ef8e5e166c002841b084620245228add062e026433783fb0e9a551c64d8a6293cb005c01280c692e310b44b847058e0a1d5a4e1c6530b7a04acabc49b788ee07f24d1c3170131261610d89848d8711c40e980290d8625641558ebb0861262e47a930c921b1124486497fa0ce585a26fc8330d350ade26f82b692fb1d5cbb045698eb215a24b8c00905dd256e337867114692566004842d08360d041774953842628d242cc6b90d7e21643bf831701324acc4a9855f0e82255e22692968e83088c3a04937926e02624a9c859062e026435f86b90efe4acc49bc21b0426270a44fc44d0925216618b82b781320826014801f04122164345847f113e20d415b49138366410a45ec43b2b91227e10489a091130fa4b2248598412157e1098221131508262af822304120aec3a0c21314251b5e5138a23126e28222afc47f000a1d7c2af42bb88e60aea104c81b0d1a082441a83fd0426086c444455f8abe086c11189df2a7e2ac22afc83504462ac215dc8352a7d0ade7d081fc843b23cc48f419583a2199c93840998e822b2c15b89f701324a0457b86bf0d621b0c0ca8aeb2552533c91480a7150e1f14529855f0eb21edc3a697c122c20a8415d41958e822b2c15b89f701324a0457b86bf0d6212a429a874b0b4e1d5c0ca84ef096622f20cac6d7013321640ca8a870e822b2c15b89f7089a227c35f86b1095208742f6922715ee199c3db8757013241ca0cac7411596065442c82b713ee113435886c30f5e1f1433281e9014e0d141a18a5314e20a84be0419590b22a1c4db874115960adc4fb844d095212bcaf28aa506960f2c0ca983715ee19942f341958e822b2c9ba89b710b22a1c3a08acb056e27dc22695e5154a0f2c2558029003e20d43f587f91612124cc08847115fe065430a48598e822b2c15b89f712522bdc32983f1136e11344a988351612082c517847109260ca44ab92290cce294c42c84450e9a166c91e876d1225255e3a08acb07e20adc4fb844d136e082c5178471092600a400f8017004a5e843a08acb068a0d0c529962914e1254e3a08acb056e27dc226888b041628ba4a6c4770302540249fc7c32b851d063a0821f136d24de2de95788afb12ac25786850af915be12f83e905290aee1a18a70856f0fec15d8a71056e07642b789370d62005c529889f0d7e00a43ac832f0e9a41343a08156926f112c2b78205126d15be32d82bb14e20adc543843f113e12b42548329023220d45848217040a1db44db8a2f0762517c5758aff2e0225cc437923903ba205ca5a80a70e8a15bc57b42bb85762c24495c83502310aee08c82b7150e10fc0e5889f0d7e1ac400b834312562a941a5846507f64a243ac8a53049e196c935874d12c225ac45f884d03ba0af415d90b692570d0c23786b1002e0f8412f84932512105412783bd0fe20a5215bc44903b2072c35f8025042e08144db8a2f252e074c238928728be29c4194834515fe294cbf082b7088602ac150892b101252842188aa506921d34230952892571ae435f8a7116121dfc3b684690ce6372c965937092274acc538489f8e8226dc489812b113e2bda489c91313ee1d044db8121150e082c4958a2f0cce24fc10f8aca927f005c012844d03c65c44063489f922627dc090889e92571d044db8121043e489c2268aca92271d0410b89b6913f12a4257889e921b0f64a5f48938892224a46dc47f2b8d2306ae4874b12d223cc2a348bd8b7246b245cc43b2ba522de22092792969225e2fb90a691270d3c1ec838e911711c4afb488993863cec51a48598d7e1ac425684a90ad215ac17287588f2b48e4a5a4741800a1b5e3af8ada88334c0434743178832001435f86b10052005c01283170b222b4c1ba92b314c61d5c19a874b0dae198432e89df018a085c10c80ad1346) (q (ReplayFast.packedGroup 6 0x1386af58a1a810f0234043802a80b71b4402d952d09c12a4e04d804900092a36920841303d12a1e3ef932494e31e8c2f087c494d31f7c97c456b901211fc93944c3898602f42b54a678b66514a531c5bd0cda17ea52cc679289d00160029242870300141c04a53800a6022525c005302d292600296c0948b0014b214a35800a5b5a517c0052b6505060028140944f0014a574a23800a42b250fc00524b9280e002926293df0014b5849e5800a44523ddc0050f75276e00297b0938f0014baf49bd800a51324d7c0052ea109a6002826893530014bda49a1800a59ca4cac0052ff12646002968e930b0014ad347db800a1f6a4adc0052d7124b60028f88911b0014b7b4859800a50aa429c0052749203e00296a68c17001430547d9800a5bca3a0c00527e51c560028eb08d9300147384619800a4962304c0050fb110a6002965c87a3001495d439b800a4af212bc005298905de002935082170014364402b800a00aa07fc3df25e103f692d8b6d042e2fb2032c6532af1016602384ce8063016401883d101fa042c00486430c7218c431f8e351d321b4c0328ed9276624cc441931d1c06494478888592a0a08e401980371b1e36f413b934f1cee0b0c786406581fa002471a810b1d32359c02c803107a208ac390841b101210a4032807b0dd21bb4786838d1e222164686880f10061f943e3941d255e33e470b8e572ec211941cd8c3f191e606c9d0405980620f4411580fd0216002471a8e991d7205dc03280ff10a624cc12b941d1c2e01646c782771cee1e2478785790e81095e0048e350da6375c78a40ff801238d401f86d311a6220ca7a8edb047a03fc42c4177801238d4369880b1db2538c9d9835b10b224cc469888302ee53d476d85cb0f8a03fe37387511e1900c61e880fd0062095c78185791d7214046c782771c9d00c607e83d1045600c403286e91e1a03fc13b878f1ced03fe4ad85790c1100c63908ed90c3200c43c0878f1e1e03fc73b46098f023c3a1e8c0fd0e42042c004829901fa1c840858009052a03f40858f190c12265438a857d1d32394c701931d06ce221c45d83d1073e1fac78a43d19d320f4c10f83d08e2b26544068e991ca6385c49c888f11064c7470192511d723b6c15c97cb0e9a3c32304c0091c6a042c07e8f190c121c844048e9910b2200ca0e8ed929c63ae40239329034206dc49b8e0329ba120c2c8883a8c13042c07e8f19111a108c31c86090e2a15e421184290776002420d838d10123a647298e1710b23c3c37e81ab073a4c6c3b68cfc8e2b01bc4068631101224b438a877f28ba0d0c9e1883a925b3c0c03780090852106c1c68721101a190c4058639084618c440481fd0d2e20ec4018719078655cc1a2834327123a0495186e91e1a2164358488d82163a6442c8e531db2385c0d5952e81fb3c24446828f01f9216642c8e988d631d343a58c9081fb3c2478c888d021603f413c86b10fee367a358cd79001235d46bf880d1016106c21184290f5e0da41c686b10fe23682358c0050f8e0e7c1de8a730d6103f60048e351e12223478c810b04f203f449687f11e2a1fc4788842908460ef4004841b071a3a647298369073e33e2496cf090fee3c6207ecf09125a378407e95090c8618e4318863f01f636f2496cf09111a3c64085870f0fee09e4406880b0fe21cb473a926d0be63a647888f15125a394a446cf09111a202c085880d000a56bc358488d9e12042c78c8009083610a444687f70719223678c810b1e121fc444689851cee121474c49858846106c2498a751012342431c84290c7e26143078d051e2a1f3c67b827f30b126163968258926320346e6488d8fee002474c8e3510b30da478846f98012399c71683691d0d1ac6394940e8b9b624ca82410b9322223442c832900121ac4085807f052d042e42c810b0b9a15e46fc46bf80de0ffcb9645cd90b2042c2e68d8f0b361e3c7b582568b9b216444686b11e321fe43f989850df224c499685cd1bca39822e6c6bf00121be44998931110649344d08e331c965464a1493c91b6e378c708804100d217324d0d4971ca5223613d8d8f020e216673b8f190216265442c84910ff2268444689a9051a363a4d4c4fb0066140476c8eb90af23c3c4d493e50af6379a4d4c88f11064cac3c082b9138e3c32446c6fd0c72108c39289331262220c92689a91d7e1824038828d1b3e36e46b78113037222342bd8d86935300cc718892113470be497449a184ea394a4cac0091c6921663fc898482173c6442c810a93231ac4784410b821639da4c2c0090da61b3c71e46f9aa561c9437c8e6092b7363c2818eee92a747dc465410b8c7218c44048491021524de318863f28dd21663588f090e831e4c777452b8b9614aa35fc32900120a5a358c7fd1e3117360dd80928afb010c03581b70125157e08b92730826489a29fc5bf0bcd14ee00282f305de026c96744af800a11d4155834f24ce49940eb842b2fde00ac95691988957109420b838a895341047a681a31eb10c5e00993ca856f0adc18b8fe90a763f6a18bc53f0a8246a215bd1df1fe214f48db409987ba53aa002c3170132088c002402991fa23c2002c5cd000a00a425484af056e2b4418b80992c7a19bc3a084ab157e15f43258ac50d1e246491a855e8957001442c84ab0b361694a1b8ab88b9b00144ed821b1345) (ReplayFast.packedGroup 6 0x42a40d2906c955b058c2fd4a9d8cf21a5254bc30505fe437a53cc2a10eda3c6a539c80908fe49fa51eca3d0d821acc11487590e9a458485b83692239291e19e833b147d281617e8229311e041453c8aad20ee0cf485c42fd845e08a417e8413140a0fc41c692eb148d293e5278a73152e4202539c3a7153a4362527d123153a421a505c64f2f99281655d8a4f05fa11bc236847308e228145188a0b0cde280451889fd0d821aec35987590efe29cc3b6874d1e492aee1098a4f804e0bf4237846d08e611c45278b0514562a845368a83039a19dc539c34b0882277a17ec3fb05fa106c2494a4787da38e24cbc74d0e96291a42bc21b1b810bf61fd8493089a0bf424d89c51072086c52742fd8e9a0bf2160d0bd223a0b047e942fd8c7649fc22680150046030c224802705fa367442b899707f638e24cbc229216e0a4488e849b0fee45841b489cd04362a0a17ec63b24fe11242268027002a008c06186c10d661d6407a810d02023fac7d58581045604047de822d063e3fdc17e8a6d043627224c6c22d045e112cb5b9681086103161e4834b26dd009e06282bf0d661b1453987c51576009c4cb89ab0f6e194c1fd95af06520d0c1a28993131a0a843a694851ae25e4a55dc839002a00741fd87e30125009e06282bf0d661b1453987c5002a009c0ae883907f6126c403828f15312a9e2da939895332a647bd81b11ea12a660da81af20a92a2654481a9035e410a544cf5103463d7253ec3fb0fc529ce15f8a5d8cf6558a52dc1b50352423a50dc96912da227442797eb0812121a15fc0c5057e286c2848a3a9437267410c89810a131984c0642bf818a286c52d8833057e265c4ce89b9086a0cf42c889a507624acc3b68992857f031400a801d0126286c52d821f147629d4330945308821424ad7943106521c84af582be8a1320cc56683c70fe61fe41f48a8f30220d2c560983715762964284853e94b703144c349a5956a087c4d24a1b943619ec330955f03a2031400a80270d8a555c34d815d12ca1724913841b08a615443234a1b818a28ec50d899c9477087c10b89d6943708644c044e19b26372c50742bf8b222ad2062c0c50432031427082bf087628ec3309229074a57cc194833f0422280450d97f3146128ee10889be89c3031410c80c508760afc959957d1b6e28ec19484e10cc2514c91492bf2be6166c52d8a5d1532578c5534a5b99b610ec56f8d99090e0f2452d95e314f9138621d89d1139a11641e48487119648e4ae484e09477031421d82bf25660ffc71c8721074a272419895eb09c316444f043a58d821acc91484530eae5ada15fc0c507fe1b04359822908761d646e88e390e420cf410c84e10cfe55f415f8a73147a27443a681e1223a42dc3fb836922c10afe36086b30eb210ec35d82bf1b760f24b308a8914b628ec3bf876d0e9a457a15fc4590d821aec1158229311e447485990d9224a121c7329123106623241d29661117e1dfc15f911f14aa1db451b44e1867a13826e8c0c51b6e0ffc1158229068e374414c92b31bae164410880150046031c36086b30eb227f45028a1b0e9a0f240578fd29baf08ac00a822f004616440638dd7273e084410c81b7285a26fa6ebc211141537466db8347018a10ec39092b31ba136665448d99154e11642434dd1865213826e7d2d927f113862c8821109c1372e10c89be818b36dc53a83ff1b96373c50785910d821acc1148757156a169c3a580c50cc2114caf997612d6e2b3452f832908d619dcacc4dcf87fe4acc52f8591156a195c3a580c50cc221ccaf980a72b022b32062c9d70cb6110436086b3002a08a40118757156a03140568ef51fa5372e36086b3147e1d646e58a0f0b224acc55a962914bd372e51f874d0d6600540118d930cc21644c0684d1156a031c55680af2c663f742598aba9b6f0ffc35986c5107257b46db828f100e19ec6474dc59b8208146e1c74d13f937063a689c49b6f0ffc41c81c91b6e561a3e8c8290fa136f63a6876d244136de00a80270cba19840af4adf8876232c91c95c915be52d46db4adf8b222b7a6ddc833150e2a7c4e683c913a136de2c88a7c9b5b1974af94dab88b2116c52e4da58456005400e8229281638e2284c6b3002a3904284950b0ada13426d1c65d0d2936864e280af13c1367e0d590429b3751ec8614d99959a0f245534d93842208144eb45f1831217c26c4c67b0b6a1a526c3c50d0c1d360e2db94529b03005401180c3299a031a6bfc74d147535e6048971e9aeb104c1dd4d71814e381495489a49adf022c12082929a2f02bc0568bbc99f3006400780c499971a042728d98927f24fc46a814c99370d3c1ee838e991f558c3e24b6d8ca6230a569c47b289120ae419867d0fba20acaf9869d0c5a2b4a584c47b1571137e33e84de96070cac9994aff8baa0484acd4afb88de0d0c917401788de005a572c44d0cc23d9c572922695ef1a24579d2412e821d0200bc3fb002d2bbe2e3818d0c252bae010801b14892b962c48a9328d52b76272975695b70aac05a80dd2c252b561fb81c295a715e43074ad18cfa20dc239882c95971df495c4ac58bd639b42f34abf8966150a415c68310552ae633f9449000a07f2558c5b50d392a962c38ffc953f1984b0a47778eee1dc40854951aa0a1e7c44089510fa52a761d0839d21d12a5e843839f20f5)))) (q (q (ReplayFast.packedGroup 6 0x111c27092b30c73190c3b186388c8703344f5863987623c9c55a455d8186142c36086b303a2114c91487570aba04641118119156a1d2c7978a2b24fd157601396370476261a285c0c3068e142c95989d08a17142c011802708a235fa285c0c3068e0af695984e081871b0435982bd091e1124226844b0eb2030c285855d276e03342c08027023216bc42b91f08abb112c2268449004e046436086bb0efe1acc3ac88572442086c4e6450ba566030e15e844b089a123c1a186b30d821d6400a802301861aec3628e811b8a40f40758ff8857b1b0435d86b3146e27241a18a550aba49fc3bf8031068a1d6415e8a0114625e944fe42bd8c8618e43188015248207f428593852d0e0af44cb8dc68a1708ac00a801d0452008cb2d85b101863604b99858f2c4e1434285829907c24b9a52ac6c10d66295478583450eb129560e98a5513930d0c0f68a370d821aec35986c51d02272406a821314da2c1441b8df50ab92c1636086bb0efe03541028b0524fe07444e68dee960b18c4c06803094db035436286b30d8207b435d8e811b66157493f877f160a1db46f849c99392084c53649c99afa1b0435d88370efe08144e481d124fe18e432180310b6a16526bec4970426382408c4a37891611cc238846f146e046410985af146228044f98a55868a370a51bc6c50d661b0423886bb08de3a042398d7d09160d143ac8a37146228046de89fc946f00540118a55146e1d3481e80eb1e4e031c7fc4a5581aa40fc81e876d0e9a2952704c3f1004d381e22881451b025842702c22d0452114c17a4e0384865d826fbc7bb1bed32062f184cb190138061e892c49bff16fc34084e91bb937e61308e369bef19941cd923e9be7037c06c802b13b661ca6f4c29b008a0a52378c6f103f9379e6ef807a9bcb15ec1904de38b82134a6f0c7512fbd37664008105100d375e009800f03353746a5a8ba2942704840ee46bf94263f12134c3df04d115ae345856a8987199c26145118a221afa445c4491115372e1e5981093270cbc4c9498d8c6a263254ec65d1539370632e8d888be30fac2f84aef8d0a2bba24ac44b09292bae0098aea8a7f197429f40f9837203e26ddc6772fa52a1e4198a8692e3106c4b84363887a0d8a151c2c70545094e113825292b702ec4ad4db7ae825a82203c4072f5136c619798689b43074cb7a431983aa0c626ced1972e2d09a623a8268930b1a044c24d99ab3a4c9a524c45114910c4e189973695431114ad64993888a5b323ecc3df0fb126363209222829f24a40a7495987ee4e02446c3f32db508be117888c91bf16fc56e432588e620d419245678b8617a2256c33515420ca41d289590ace12b44e48217040a264c9438a00895b0e94256456791be159a4acc329074a112c2b38329074a237eb3084e08acf053452f455d845a08bc4048473086112b617c822b002a08b411484ad131a112c2ae895900620bb49aa84ef0a6a159c2c6822b0452366446f8e29152a39226ccce33152a3ab26c9c47d08612a8619482fd1541283e23e8a0e9aff19842c896889afb1b0435d847326b935c65638ac187ea009a550c3bb147d2a0e1a5989e945727444fcc5af08f611fc4fc4a0f8efa0c7a502cf9d0446307a4dfc9bf1b6126362378341131926fe10d8213137d27e65668a5f13e719bc3af49b9867a0cd452f49ab8906087c4d289b913265eac4d542bd857a36824f5ca5f0eda2b324f3c6730ebd2786547846114bd27464e88a0f044628aa4e8c21304222b1a4e6c9c90eda27e24e2c833159926ce3ef8ac093035d2cb3b42bd81563b7a0a6c2190197032c10f8980819726cc06584830d761b14114822313e60afc1fb84e10cfe05343f588332da6571c3f4414d8d821acc34c865f13c21d5c3a5920a819708a4065814d09060afc4e240cb9366274421d848313ce194c15e89f901961ebc40a8961246a4d2c4f58d93137e088c0c193c12ca627cc30a862d0af64f0a065c9e7136627440658a05139a0fdc4004a0587921edc1ff919a81970ffc15e848301960afc41d40cb857a27e44f386531366274422c843b0d821acc1178229071a5b4c227833d140a27cc06588030eb21c846e09883241225844b4896d2b8e21dc91a884b109e26fcb0b879d090e19dc3b1859b074258c40fa4a05a9320af62418a051de20af2502c833138b088c4f949b3890608ac1f5822f1d860af66c989be8197274422c89eb13ce194c4e2843b04560054114802307760ca44d98487140a258491a934b13f220ccaf9865f019635f44f087511ff2444c86a8f2d057a5db2502cdc1310526ce46488cb246a48e49a595ef13f2612c4f043bb85fa1acc1158015003a08bc1148023136606841ff8e392b5e1cbc5238a0506b60534a018a83148a5b4c1c881b7077635c452787f122ad2a0e11582290fee1fb487590b9224a45a489b839f147b1b7401f94fe940b0bf44d983ff1c720afc5418a050fee28f2541c7f1147b088c08c4a0585fa0afc4d983ff148e56bc1158a05036e0f0452782231541281617e82bf13660ffc71c8a470e5e281441d8ac11afe2a0c1e48a3c9507088c5414d7f8d821acc3ac82292242411c859911d06da35fa6b8c21913a128165028800936726cc1fa8da493670bf415f821f13652b7e1a598369367088c4d94ac1845608bc23c985894e7074c5394abb9f36) (q (ReplayFast.packedGroup 6 0x25a45bd881108821ebc4e7883907e237626e3c8411bde0c944fd8dc7040a517c5194def93b22b3c10b8205133e236c5084dd18e9655726e3cac113f52bde25384a315ed37169db858d2b71370e29494e10b7e075c0ea8dab030e13acad44dab845600ac26485e89afb1f9450248419b5621045248d7d043e269a6dec22d28d935f64208a671af936ce0188646908336ac5248841043216444f18aed106608ea532c47f0c11210619e8dab0432117c959867f24a629242c88a9b14ca278c3b694532c6e29fc21a83c90d3e121c57088c9108248d4bdb8ae29b5729242c8821114393696268853e9b43166c98f4d7f8b4235fa420d653030616fc420499d88a621cc05a9227017626726c1c4a1094e52d43db933c9b03280ca8e4d7f8942128c04085049afb086410f89829ae3133c266800f2dd9342e25084a7094a19442a180290ba5307e09b87d8960b129c25286732ade4d2a428c4a1094a214250bc4a1094a285c50e89c10b3e2142103c5b5040d2b1e330845310e62ae64d09226949310ec32b8b7a840f081c10c8ac6840f29245828207156a2b1c33c843b15722dee25084a50b4e1d2cae595c8840f1424a1d8ac70876081c4e089fb13da19fc5bd89832afa274c539934b2112278a5bdc21f158d2d6e1989332961318b4bab4b05840e196c32b865315c227a46c18a2095ef280c48185fa95e757bc3a8896911e6152a572c90311f61752563c5b527322b1a566d45f13052b1e1038a110b6a514c4ec8a75156e081c508867f14e52b0610b89ba8b17162c2a24a938cea073425384a516da2a4a300c4a709461f3c3004ab994e6278a55ac66127852a4e4818a3a94971f749e34207840e16445254a8f8e96152a52fca5313b1292e2da980d0d3a18b431786490cc22a3c33b86751496297c53a8aec94bf16d441b8a5f158529d622384a10b4e29d2547c1cd0942129c25288e911da2a3c2d395c4951f4e6455b4a75815a2302539c65f2585297eb998827278d081e10385b5039a129c252980d0b221a74324866113c620cc4fd874b14bd29b61ce90f894bf19dcaea4a558cb6195c4f14a538e9635a2525c9d9106e27ea428c74b10a1292632e980c948f02440e34a3f82420702314d56d0c5128ee25384a302d217ea51bc6852b51115622493448623097c1f4847508aa0c441934a35869e0f7cbcc82572a0128c616b80c694570d3c1ed96e32ba200aa513cdd11731288e2a793ab25dd14be6ff866503a213942974a059bfe1a0433281d10b7e183c9e3852f89d600c4a70852f0a620052501c4a5094e230a500c5b327a127f63cd89472c2d27e662582131a4127be03a926c8d7f59f435f4159809260e40ac49eb867e3be24f2c67f0fb607f24f0c5592b39276e21b980293af1a24294866707a2157c211841b03fa0014913455f83a2157c32349d1acee11e4bde8316939b114c0f449c9883a4a0a4e3c943128a48d491c96e0938b4acc1ba49bf8cf616cca1a49bd937a26fc58b812f16f526fe093812b17f526f65ea8b5b0252342a39dc73b2fd126e6020806926aa0534b9649b386da26be9a3823c802b00546fb49ab802a38024d4c0151be5269600a8af6934300545494087802a021a3bbc0150eed267600a8b08932f005455c4995802a2bca4c8c01515c912be00a84ae8a77005429d4005802a00121c0c0150701261e00a8a52930b00545254259802a09624adc0151491254e00a8a34925b00547454859802a289a42bc0151445214e00a89ee901f00544f247bb802a1eea3edc01513b51f6600a89c68eff00544de4759802a26ba134c01504d11d0600a89a88d9300544d046c5802a2652360c01513211ace00a89848c7300543ed4619802a256a304c0151259138600a8da08853005442c43d1802a214a1ddc015101d0e9600a87d8873700543a042fd802a1b2212bc0150c1108b600a8428845700541e84229802a0e6a0a6c0150c31042e00a825681870054085402b802a00aa031c06327d1009e0f181e50826008e31581fc803b1f74b3b4015802a0bf40a64015829a08ac01380c3074a08a451f92b314be0a8422283bb01861b043598015045a007401184e1101211fc4d98a030d8a2a3c53a875906961d341ca8e7b2669138611492b314be0a841dd8acd0cde13843a689f889c31a245668a5f2482033c4f584ad88d2492a1ddc229095a0ae45234027829a0eec0618027158258dc6d243bb84522b1c17ec0c3074a0eea115c14d045608a44c3422b829a08a406183a51c0e009c4e8422981860e9417e414d829a08a41fd814d0452030c17e844b0936124c2388839137d08a6061822b0452275c51d8c1f09c2111c4ce8ac70cfe1dfc14a8293004e215c3fb9661137218e242bd6d32a1a0e423bfcc1f1ae11b166d589e08d770a84bbb4643a46a58622aec953090d142e1ff8804857f193cac494b4857b0d2c42140cb889632ba061c55d0a16030c36086b3057a0864065845324521d5c70280a70d76190c15f46bb907629cc4e842bf8432032c15f8a73004e24a4b1b89a50e9626aa15ec55d0a16030c36086b3057a297c35d845324521d5c55a8e050e96195c0539581159a29cc41989d08d77030c15e8a5f0aba28142c889d70cb62ad43a580ad2b02271215ec0c3057a030c95989d10c874acc15fc9872c6e0afa2aec0c306521574502814d13ae) (ReplayFast.packedGroup 6 0x128425384a3035206bc57285fa8c2f141425088e11d6a141447085cb0be6128c4ee8ed50c2e258c6c549dd8a0a238425188eb12c7192c25084a7094606a40d78ae514c523ae76a850d1b15185e03796ed0c2d238632586730942129c0f9c9e915ee23e40f9486588e2008ca3f48418c96128425386a702421754a19868e8a0b1414420485184422c1a420c099044204622c5c88b1e85141604c8221160e20d404c8207843e2b220f9c1a30ba902661038505155e2a4404c858b03e627ec330907d28fe029c09089dd0bff128425384a51b8d07ce04c93090cfa081c5578a9109461a7454f86990cbe16044b189e3276e409476a8a1703e62702103c20710ca02642828b010b1619545578a910942129c2528f2715c61d2c2a188f1202623f4540812f0ba9081e28282070cea17fc428884102d226ea420c0990a0a081c2ff867510a205c4554846d02c6162c32a81cb155e0f8c7ad841510820efa428c58b0caa072c57b45ff8cea162c32a81cb0132210456845898f6251aa103c58b0caa14145578a910132128425384a3094a21441038a3315a21f1c7938a1d0e96150c68588ed0f6e240450385ff2c5e05ac4c442078a0a2abc54880990b1611c41038ac11e4e58745768a8b015a29d4aa98ae6840f0264a35858b094616240b1867f0caa081c25084a726122b446e287c70bfe240c47d85d50b022abc548858b0b96081c25084a30d36467432f81db2a363f8a428c58b0a0a2abc54880990b96081c25084a310a251ac4708aa926123714793858115364ef48ce874b015a4b7ca8d8fea91c3141404c957d2ef62b02428c505013228cc506867d3025141604c858b0942129c47586731476072c32a89e911f214146e889cf0baa174c0b187cf024204bc3d78589141a224c5034505840e07b41ba8a3b11d619cc2c586550396080c4f488f911c2076454880990942129c25185051ba2273c2ea807f02c605c43e3812110a20ff40df4a3b955e3c9c52f88eb0ce62abc04c858b155a278c33089911476287454989a6955b297c47586730132162c25084a7160a07346c088ed11e2240447e8aad0cc251fc09085d4955b026425384a313822ab42c44d819522128425295c4960b23ac3398a91142d297e55786492b0d23ae55780990b16219458289ed14be23ac3288d8091d7219404c8991144a073483e80a7155e2a4425084a7094a23ac47985451b033c9c5714b05960a072c5578a9110ca3c9c50b8ae2960b2194223858b0caa2abc54880990cee28944458f2715022b8c056812f2aaa29d2557c83901312a4604c88390b361a7251dc0990b16128425384a328fe11340908f5b0baa23e448089e90bf207343e78a0c90a302642c58983133604bc012899890831f1c4e7409990ca210425384a3158621444cf8a3b159e19cc04c8a112afa2a44530c4650f9e17e442496348133210451d8acf039a2194561867310a2267c2c584a7094a194c5b68d831ba2273c582897314ee058c3e38a912a8a02645304a3b9082081c2518a3b039a28446e28ed4947721041038aaf094628ec50893b71b8a16b441980cd0b02471a51dc58b0ca621944208ac30cea2bdc0b88a87152121464208851042e27624f4c4a7094a19cc47448518b16128425389e910a2240c47d89b78ca61752428c86510822b0c4288acf0ce6129c2518a3b0bf628440b1816b0cfe26da428c9e90b16210425084a710a228449f093b7158e290432984450baa23f44b3926893d319842c58841024204acacd8a7690a3162c432884115262b0a2c5c8511082162c5678dad1579214652e885093bb3c9c57649cf894e128c6c048518b162be4ac789e9106e4c2433e81cb10ca2bc49cc859b0d32197c5708a170cea28842c0946a8b17162c4208dd9157a27644208851142219ec0e6886510822b0c33987610b36285c2d98ab690a321044948a770cfe514c2cd89cf133e079cb198851082607fc04d8ab703fa50643bf49cfa8a6166c33f886510822b0c6e58a9108ee07f4a248ac714821d344e789dc9bb320e4ae0858b14ba27a252fc8650ce619dc4f689911449162e4328a5f0b1619ac339956315e1162e2c58a5f1bb20ff452e8a2108d620e40e584a7094a196c46188e712e625acbfe88208b17297c33f886510724e64ab194150b362bc432f86730b162b826ecca5f0396219452e8af1135a19cc1018a210b12058c32d8af694bf07640e588651082129c2528ac30ce6164455b865911ce25ac52f49b7936e2a4252fc84114bd37463398af69b8f19442a28b7b8052175253ac4a1094a02b432c854494ab13ac0494a3f8aea191a2c5c6590b15285e25084a7094a195c6e849dd8b222ada428c74b10a2273c4ec92bf148123de41c81e08b17128425384a5039602b42c548658cf221943308699107223da4e7c4a1094a195cae595ee91ef21044e7820b1422164455b886510824acc53086610cae2decb1488f70866290453b8f67244e5cfc05a813d045a1d624e7c59110822adc432899f2c6e29dc32b88f788822dea432c5911082081c25084a514aa371c4e789d9155e2adc10b82050b4202b44cf8a110a8a060cae3965311da23dc23d80cf1142219443a8a61066a5ddc087840300fe28fc0ee49cf8b22081c4e78217040a285c53a945f134d273e2c88a55040e128425289dd13c616843a5854311e6))) (q (q (ReplayFast.packedGroup 6 0x1514540840b15e2152c32792bf0c2e58ca2a2c66f094e2b8c4948af10c9e128425286290b4a1a3c48d88ef11f6151444988e68c53088c5614617814e18a452644a7894e152e11089b0894f084c51294cf1502102c2b58af0842b1014012809915fa152c4da82151592084451680991592571c23d8a6f0662104c0f38af52cb22a8c34f88651509085604c8405041e009457e80990a9626d4a2f8a2d0cee07349408af50942129c252865316da0854474887907de0514a67961111da2ba40538545038603dc0b18dba8a97026425084a5043e2b24226861714a2082c51686850afe11c428281fd15ea194c2a592270d4e199c0538af315d1152e32980990942129409089a111ce4aa447f8ae911e61d44057854a8c2f026410f8ac911c20264342857f08e214140fe8af5031a48a430b80991b06128c54248f183121f94b2248e78942129c4db4893814e30c2428c9a103f917fe4c784a3ae7e0f42051c0a311d5083e20280250132128c2ff820f15fa0c94564420f90a22b0c15d88351362083c2c58a2490a30c9432784a7094a214450881cd0ce223a448c89610d1e0e542d18a4124522ada428c3250442236c4cf45ff8132088c108821f15fa28b446d89b4894710142518aed01322c1c2d2864f0942129c2528851014e151447888f311fa25a41118acf089a17fc57c85d50ba604843d787b715160fc41c8838f083a124c16e95ef14ad214604c8b071126048435388509127026458385a50c9e128425384a50e96150c47888f311fa25a42ea8af90bfe620c56748658306051456a44a3880a128c04c8b070bfe21461118ace8bff4a044dd809910a1128e3338099160e193c25084a715f217fc3db8a8b0946259c47e8afe9083171c0c6813d28ed17fe57c8099160e193c25084a70ba623f44b384a381322c1c1ca922914ad101642089d9004a27b404c89f50426088456689c0804b128c202889313b2239c4e0802513f64f849db81630bfe20d4774858d0199009620288e713820094432976f13a5239e2028099042627d22ffc4050bfe02644fa866d15ed224e20288418132088c4fa45ff880a026432789f4880b009420285ff1082224c3368617094212941118ab70b4a1a3c555891b148223bc229962d0a89224e420809915d2292456448658ce6129c2518a60908317fc30b80990942129435380a710822ba4547809925022bd425084a711da23c491a88fd0ba61ebc3db82bb150a2c1c449934b154521062ff8617108216bc336886504262872432d47f0c561a9c25084a310ca11c4920974102c605e404d8af700560134757857b1d51210633686a7014e128425289068bff185c25084a50242051c0a288e71082029c2ff866d11f22b84483c5a5043923e62ff866d0c2e128425385d511f6246c6c1868f0b4a29fa2ffc09915ea2ba42d385fe91cf05140a3809911ce051c0a288f90242185c48382231579241e33684a1094e175447d891b0b4a1a3a420c145028e210447ccae1081629fa420c145028e026442088e791ce2bd2420c1470b4a23e4109866d1082288247cc1431169185e04c864f0c2d239e2058a848c5312842528af2842b026457a8215150910160128405042618a494084050ad6088c508456b828e079ca0c856a8c53101431488e71442506411188b51579239e2028629299e5064111840b14ee281c45ac4710c1118a61098405813210143148a2d039a22d457a8215299e2a1245ac0992502084456446298132533ca0c8a8508162bd40a381e70ad758cc20a80b72c161dfc01584132db207e2207c47b077607e2205c6531b05101633380990ce619d45838a2d276e14a4a0c856b07a1085625084a7094a194c3db862883e71dfc9f04025813207cc4da89830c9e02644da866d0be6129c25180250f8e46cc10a89bb094a129c48188c3039a262423f868b081e1014205890b116a48e44b1974111ce26b4282890691cf20543d781630f8e360c4cc87df1336465c6eb83ad078e291210ac099136a00943e388f8804b02644da84a3094e00948d989030cda129478988c2804b00944dd8215133624740b188e6923b02644da866d094e128c4b185fb02e2247210ac025137602644da88e7139e262410a899f089a611a4e7c16327c226ea4b1c4a7094a240c46181cd123b4f844c448e7813226d433684a7094617ec424891d077f16bc3474025813226d425084a709461f3c4cd88e7135a360c4cc845107be00940b18a63120623ec2ea85d302421ebcaed4025869e02644da83bf004a11dc4cf82151311239e4738907933e026411189b491cf02644da8d951332110433684a7094a11b44838989039a11ac47389e912f225ac48c8823102e1e0c3474907889a269247cc66d094e128c8d989cf1092102cb1a4207840e134a10ec68f043a15120f9c22103e5081e2e183d083e707cc04c89f5040e2bd2475c2292801239641d8118840f026410388e1841628b230bc65715d1081e3448099040e14162268471132907ce04c84a709462a4c28286730c2e27d451681f30ca6258c57488f90c56238410f8ac908e207f40b185fb15ee241c47588e51afe2b624b1c66711f3026432981d10ce6128425384a3043e2b24a3f84710242175447c890113d217ec0b1947d03fa3b546b386350b0907ce28289630ce61284253865303e5258e2508eb491c3) (ReplayFast.packedGroup 6 0x86c51292b3174928964f484830942255c24c49e98bea28cc4f48a249467088c2fa49e9a56627a22fac5f513d328cc53b89e9144b084463d49e994ee28cc24c8cf311ca11fc10c8c11144a3304b1489e894ef088c5194a7588fe2896304890f88a63f422facd4b04262892250ca330bea33cc2508c11040a31ec4878cc1054202ac537d26b14a34ed449d44a199e612642508c7b14a2330415080d50576359433b8a618eda12b2528ccf3094231ec06a849913a748a46af82bb14063592250ccf313a6128466049e99216357a250c471089a12822fac4990426086c4f485f51772086c1098ba5179616bc3a689f30492304a2fac499089617d45d249e9842629444f44a0d8a8a4aa24f4c4990576298450692a9014e27a2530c49914bf0ff423886090286295e04581c894a312644e98a49949230da526c345113d29269148c6f057631f4520c5a50e9627ca51dc3d5146f4a34a5a4a339a96086c5f9821318be12645198ce2946b02d431687d90efe047a519ca33194e58a44858d3e946716bc91484531a7e1d2c4f98d4d08fe3f443044911901214a4a1086872c0e191a433c867122128b60068910944b4acc62f490b8d125064333820f28ca242c5464181889e074c1a7818108ee5954b678859146909261fe84712d6620d4a4a87d50492182216dc2d305b610c2510c7f10e5a1ddcb3b4a1d8c565a1a50bc7b72f09284650880af015a2ee2508ccb7015630124e9c47113a61262506cc3718de58a461249d38b4218224dac2131749253e3a5874d196d243e35c84988b43050c05d86a6893324ac48784990b422e1410c8211163a299c59945a18b42084459945a18876086458e8661129e2d044398453105a02d405d922716a6265c198847f17221984c068b7d0b42578a4a7d6291369243e10f84988f731ee44a7890e9363202c97a499d88be117463e482d8cc22672129c82d280500960128252922300944884927804a249a354c0250d51243e012890e924b0094492400d804a003241fc025107d269e15687da893312644d38b73002e2c7410292b31665269e24c892b16e624745a98b85134e2c741028b3328d6033c2008a030ec64c245c849a793222cccb0f80d5172219dc19a876d080212b45c282a11361126624c89a713a5281e3a59744934f085c4d349fb8ca61edcc3a49a79256269c48e892a934f30144d3820b1749269ea3580cf13f6304c4d38a038eda10024fdd46b019e4c2441b876308024ac45e544018e96169c19a930b0f32100c200924493b30cb41508aa093a7126410b8bf28933274c4ec892b123a12624fac4452ce927a663e8c37184a11143a68c651136227430d962a8e0b1b7c3824499925627a42268839093127b61a2898093d3587c83e80a70416279663e8c6f186e195cc1249d993a627624f1d1df2b3a46a24eed51b260a50b24ecc20b18bd274e959892b1322338c4c889d3194e58a45338d3e93a726443308453245227349138d3f014e02d405d86570e96265cac0847f1a9924ae4e98b8f1256087c6a54363a472620c1b1933093af114c4d243638c3e0d8a4e9c92b0442088c5b949cf87765f624e0c5312ea526ee3f59676936b4acc5a949a7a5662f2a495c9b5125626d46b289bb136a269c2388cf308d22704226876d066a128466092292dd6357a250d6290942357a4e0cb8f042e30424dac9b513774acc4d349b5934e26d42c5822104362c724dbc2310de526d61108b53172211a433785af0eda0cd43af821b13361d3458e8b85136348a45a049adae861b024d3c9a718f6082c5c749a784260884599499f88e620d4afb499b8cde583a2c5c8350b15266633095f2931f11ec56981fd02f20eea4c4c6611ece489c024847713ca026ca24498387e2227a011d73f24be58440a2862d016a1dfc011841d023e1f624c0c46d07c2227a3eac6870fa920b600985c88fab20b43ea863892c70fdcb64491d90723c9a485c0b70efd241e41992b092070d04a7248ff907255da474c43b06664c2a473c47f289220cc3d8c7b101991eb63d680c281331bb42664025804a086c04c46018fc21f5c0614099813223a4012865b013200940e589071406240c47f89b512162bf41028a2d0132239c58384710d1207f492981630c022a8a485c099004a23fc4da945f040a28b2483c09911ce2c1c33b8a2d0ce62bf4a2f89b511ff085c01248f98a5259aa3d6c5c50f59239e04c88e711d32b2410c802491cf026449548e18cc6370a449c4e50a5216c4b984851826e1d62261c68503a216c42948ccb0c8e130c2e383d08c5311c434288510afd0e6e0c28544843b077c0a8821d13420e6c03a8a3684031a1411682008c2f16c4b3d45ff930239a2260c5bf199614a426089a12621152e2758545816e02f401544a789d65d5a252d33b0bb1128648a8689041e4902205c09b03825b64020802a880b021c0e4421d8d0a16fc33281d103f64904546822d0846509a10ac2a10959083e06d89d6804b0094202820f042a129c110821d0816084c4c4440b843a19bc3428223133e11c42bf85052e8207f44d6818d0816266436089a70b4a2aac2ff421d8cde084c2a2945f2b8e104c0f382230c9e12842528abd081629dcb0894cf014e152c10e8ab68a97169455b45458c9e1284252822314224a04510840b140e533cb088a1d014e241a253c4a715c6)) (q (ReplayFast.packedGroup 6 0xff49448b9707aa25e447a8973247219bc3278a4117422384513930d1745289e2df86631da123865138b99088220543d797b300620dce34088e086e3128c1b98371002e47621b9c371032a0dca551c4eb0c290dce111821309460dc41b9930f18c50dce22981e70946088c1098c5d06e630f42d78a92947705f401547e782fa04dc0e1437186e2128c11082130fce28ec1b9d73f06e52a86272851e8fcf084c110837109461f9c51dcb250442084c9148b2f064a290459b47e786e24a0419282132452128c3f38c3318e6310451d8c6c8fcf0dc494083250426128c3f38a9f98f2290461a47e789460dc419285a504261f9c6158c3b152719bc15f47e78c9e1f9a456c02b010e58ea3f3c5a506e20ff419282132452128c3468a4118921104a5a83350e9625a4af583b111e61d8c3f380a7016a152429297ed10e2039a3f3c72106e20ff4940922909461a3435389cd0c5a18bcbf687e70b7215ec9e39757077206dc28f9517068a0a4a3f3d73306ea4c14ba3437189464764487837106e70514a739611016a00ac0c38ad486e3084c11184a3187a47645498c630d0648a462d864d0b4a114c0f38c5d185e1a3422094b50f6e259c4b488ad11e61d2c19a930b2b761d8c39087e713f20d2c341922908a61f74418841f06e2489c0f1862d0c5e183c73e857b2fd90dc6a938441121e04841b88373078e08c44018a9f014e02d42a4802b0a4a21c4b234a9f88a6079c914902d05e92a4e10992290446262e62d8a41185d128e0e986852cb2262c2299229094611ec155924103fa036411680bb2e7e078c4e6804f0c620bd421895492a75292617682f10dbe5532251c221131629243278a93094529362d782be89471a1423881fd031a15fc282945f2cb20c945b58b8d09460f445b080bb06961edc353812106e20f1c5264a93844229244c5857f0946517c9148a9316ba29045a34a938cde1a14282945f24522a4c5a88b4f1537169415f4a938d0a1414a2f9229147629045c14a9188a619944e6821d244d29de1e58ade9493292411082231696262c9148b6f14ee29045bb484190825cfc3ac83d103222a3e1168177138129de9db87dd019e59dc3b18400894721042514a499492262a03ac90f2ca6060c30a8aef278201d4316802b01362732524c90f10a3060c1ff88512de128b622996d093174accc10898a93d32114354498ba6b6236c0c1822304362fdc5e1866f07fe071c04585af07aa274c4bc898b17e1274eae3841d0306582c3ac49b5a6020f524cec01b001e05723d3d03301e23e52270c68929f6138231bc0f11ee508d605d802a846708cc11a8a2c86270c4c19344998f4e0f6e08d85c8827b0f6c11f834f2bea12acae88da9055a04f4015441188220ca424c8637133a57b44da471b8e361fa24dac33b14ed267631b841106521264af6899d0c6e104424c833d07fe4acc1948c5f040a03d40838bf32c6e4afc0a68d051a8a098404287b70536071c5638f4b0fee3d224cec99d082118de4da84110c6e0cec66049b593d21264208863713a62924194846f07f2227c4da4a49882218dc95989d3866a0cec644463793d2104424c8637066a065467946378c6e27a4208849913a626d610d89b493a7112c19492868c6f12644f485a1116a18dc63d819519e603544e94637893227a42d088b50426065452443bb88f60aac229890f0de2103c1dd877f0c6e4902378c179026e1bc253bc33d194d267619a833d19c518e63df863909431ddc4dd4411933a104453b84a0950b1abca2a45b78cbe1a442db8db2942301ac0cf441188221644250494f8eda0a8478d89608823267425093990b3610444a78a11088e2a141028c372bc631ba542c20518f928464a7849908e619f4b178caf2ac6112c1028c6f18ea3114aad8c24929f20e424c83fd03b25d7422580c914221ab44a74a81a7321604984494f929e3fe2208c4a1133a104453bc499068657b2208c4a10b22104250bc65f10725052208c4a1093226742088a172b1e2f2c6098c05174a03545014a178cfe26442388bcb180a20e465795632c3a112c6058bd9142e2ee2208d3092c3e58bc5e58bd9088227945d281cd08ce0354b0f962f17b24c243b18473150e32bc5f3844b069610445dc49e5a8d616049cc499d893212844f28907150a164410c92b3133a29dc1088a8095170ffc0e14a81ac6e4acc21d8c6f188a0ec43a595c92bd61d8c4b4896d0e422274427848707fe2a041e48c2518a6255405782cd08ea097c9a9829f04620c9c14c808b08512a162c892b318be2a141028bf2950b58dc68284410cc234fc1d8874b0b4e57243b18969113a603469b83ff1502329c35680af059a230425991851a8a0d9c0a3906a9503053453fc33f1bf129de1088ba4944b19844878453029a489c00c8c1e93cb12844f28a2514ee086421d8c1317961db41d88591180929de51289e50942338c6a68bf30eda111c1d885911a7d28964f284a1144a20cc21d95f30cbe08641088c05174a580c1d84a25894227945f98447106657cc32f8d3f076208143b180cd18bd279651284a1093227941a385910d5a253c8a74a33938e1e624f2d6370cc2243c9148453029a27349138019014e28cc1088c1f13c928ce6718d051a9a34fc3b68fec944b2664250c9e9090612845198a25182208149598c7a946727a424184a10426) (ReplayFast.packedGroup 6 0x11fc9f093b7132a5d040678b8b08021d8cba6801d2cee1fac3ef80db16d2375c34f8a4516bd3a6e74a8e99a5664d9274acb55168658a45c34e9193de16525a9cb490f9e2d4a1abc67f2ac5095e23a825f07d2095c1ab4e8f882e0ac4b444e8b96165e0c5924e898ebe186cac04e878ae24fda741d51705e91c763bd871d1bc93a0658a8b71025e2d6273fc335067a2d2a73cc0af015a2c3215ec44105790e4e6c08425072539d695991669ce71a2c738c47f27c25d04b7e49b38db626ca737c16b02d2313a687cd0f17ae04ac6014d0f824e04a46874e61a69605ac7304e6d889a6182735c4492aed269e0b581691895093622781d308ee0f7c1a795db2fca0e34b67824d070a095c4d3413d901204f2734c3d92975399e1588e54934f269ca614e63a71a5e9c0ae49d788ee275a169c22f0f5e0b4c1c64e5988e20d1472c4e618f9e579a72ece5d13fe08841118b6e88bb117c22e8c7293ff27fc1108e5d04362c624ffc01713fd397e1118b3a9cbb27fc95991d9064a084c1108b37042608841b88b230b4a19bc5554dff9bfe1eea72cc3fb113d395623a9344987f12cc61f4e2d8b462aaa4ffce2d064a27fc72c8e5504422d3a72cc9ff04422e2272ac9ff1c5a19bc1b88e4b0afe033c1108b3f1ca70a841968a609c97084c1108b2e93ff27fc725822116ad392e4ff866f06e2168c1108aab1671390e1098221164927fe716822113fe15fc0678a0306e2390a4ffc2211c8a19bc110837113fe392a463c64d11ea231c93049ff8b4627fa4cdc76d065e266a727c21b1621392e1098b229c93086c5864e4584262cda721d6291689390605796209bdf2e042598b8c95c337bc307452f815a02bc5d5401583a219942978ae10fc206442988014991305dc644413d88a604f2714c33b2b59281e32b8a06937326e49e74c1f8286307a6c1c33d1c511e463c88d829beb114c6fa4ae183a261f21c2c38515c138f622795cc945b0fcc5164e3987fe489235dc32f0d75115623684549bc7202c6f14be788ba2f9a4cfc449133d1436286948093d70aac4f5498d8c7e26326e7c6811b9d29c63768a70943710dc50d461985d6186271bc67b1df912be22784ae99ab116c22c8cd498fb116c22f845d18752a5e3f28c7c85f7033c2c992af152e0bea64cd5ef19310bee81591470b260bec95791009c6b1e7c3dc4e338252340a716c2231c5926d64da930c9c6310ec850422d845a07f2581c437160538b61108371230138a619a833b1905389619d8ca29583490420f8ac1151938863fc98048a675d3c3e080c2856b14cc15a4e1f99ce387665596291a85386e2c6801d107538663f986149c2f1fcc9ff405b8a02016a6c2c2950536011404940159bfe005263ac7f318e9329e6538526885718ec6c2842a9c23011c26a47e1901a5f0a38fc7e10e3d383e46a93fb05dd383651d8adc87271b9c1c94e0b88e23742704c36920a5381e03892c69b0b1d146c24e058b7e37649e345279012149a700c6df2ffd37dea8b97289beb4d9c11a4df184825c6a255c23f095649d2156c5bf1be637c404940a5855a02926f9c047008617a26f8c06b00de56a26f7c3b90c21377627294448d430a5c35092c89bb31fac2f54dd18d0207f40c683d09b8f10c465388190c25370e5cc91529b5b202c3a989709b5318b43158ddc8ddf201437788069b33011cbb9407380e601a414d4d958d5652ca6c9c641194d362e6c591428f4b1e9440c88029b17360c8f4878923dd360e3c2878f23d53606aa782f09aff5aa493a4d67a55e4df430a4d6587f63de236ac7a10da903ce8ab8f9b01e640da6afc5730c8d35368259119034e420a377c6ef0c01352e8328f8b034a4272685d38900e22a8a67ecea72bd20572671c2f30dd60bb265bc7a32fed31d66538681278e31d40188430994f18fcc208430991300ac11a80a493830ab44e04a5595ba2954bab4c7d8c022064b6742d38012112c169952098eb6104307861309d64b1a388d2af0fe21c447eb861498a706341ac4c459a3e34742598d1a98632dac2144c258306594c42c8ad4982713343768d98980b16fc307807927a92f9e22f845918ad27ce2d789f297b316fcb314bcb8e5a614a5d2d50f05e12e6682585d122552e4627991a8970b131428f4b7d808e51625b9c0450de52db61e880b896d70754bd7458f8a52163c95187768a5b01440af40b98a5a02e40154b41aa1e575c17a4b33a1fa0e748bc4b1d90120aac6c94b078e96620a261c66709852c1603892c49603114c9134affa60a546c0f14afd8532545c28f4af98e960cd43cc4af789ca501257ac23513992bc65788fb895e718b4a744af1ab565b0a3aac5bf2ead1d4e3aa8753018514b6296802a95db1fd430a4ae987261fbc1c54ae58fd61fcc1c743838ffe0e0c4024ae3ad9e1d5a570c00929a92b7e22f84692e912b0e05a8ac295932b245b583c916c12a3e0c8818d151d16161e885c70b0a5d5a56cd2ef0086147a393c7270e56030a567c4e90fc21852566c5c50c252b261e683cf19f914b60bb852c958702ec1164ac18c5e029255ec2ab067e114c7b64ab7a3965d5a37ac4e50de914be2df852f2ead28ee0c38a3a846b02d411a4aaf830e184403781c0955b01bcc1e4aa99a7a52d468048e185560cfc17644a3830e56fa1b8c68d09460dc4771936b0436084c2d783251752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c426088de865710dc195977c920b01049d347d58f9e4d2c4828e1489434edc23f83f70faa182442c96bd12c61ef42504b1bad7a2c6a593d5072f2e08ba58dc22f29f12c665de934b175d1f5623f87d512c605245324b13a79e0722588c5890ec64ec2583cb6917261f3c5c748aba09a0d9c1b590b72c9245821d7c67702e21f3c1d7436f869610f44658b0711560dba585c6631b552c1e46488cb117e48e4beb4ac9888261b255fc961114622fc34393b106961d8c2c48d208baf05ecbd3435d8882175a151c2a10e9a2afc1ae82a312692afeaff83612f7e0b2a1b1c3631195047e20a811e95233df40d79056951f03343f89676950344247c54a7f80a2134252ec079032d2916ace8e8286130ccc18449e5882a35d21aac35502764a2a4e5d3af0539265e1f593f4926b0cbcb0448cf84ae030a100c531040120de2cf8abe903f10dc4e5465988760f241b196f88bf7117c467458988f2613a154c7f12d59048e09c814900550096223834b02461ecc1b587b510860ea41548024874b29141d288370b1217ec4f28b8913222c64a35867925662d3c3b688392ac6222c34e8b8316ba056c2c0881e8bf7162441b865928d6033c4c892b310723134aaf888b0d3a19242da85fb0e96280c40b8b0f16a22d344b480ad11e604d232cd46b13222a045908659015a1d2c41c8c4d171a222c5478b6091d316d44744837906e24d45978205163124d641b893510721d2c74d89972ad629fc7454935906e1624192893493fb1db419a89fc92ff1984ac648378cc256342c4ca5d12fe10445c185890ce6563c58c8205165e20e44458b5d296a25844b59235109a55145738b4f015655ac59f458992fe2e2498488372c3e2c641028589165d25fe52e897e93131604a08497f907210444bf867315222644238888b0cae1d2c2fd89972142112cab58b0f2aee125c4c48b4716920f1c0979596952310444bf86731072563c3a589972ad6169c745875f14ff08145874a078966281a4bfc83912fe264444586570e9627945c68b2115222d824f2c9e5261125fe41c84112b1e24d433e9813133e1d2c4bf865125622b245858b0f162229fc33a846701aa1edcaec9874959319441028b27152302b4547c7b730ea4a3c5734a7f961605c45894a0796f604d24cbc6ad019239e47fc49899d362d424bfcb31040a2c6a49acb21040a2cda476c0d52b1523a62728625a6ee4f0a2fdc441088e2c42125c24b00550f163a883c52bdd12b6b9e95ee878b24d44b443a5948a17ec1d283c516de086458c8b6f067a1984439882d169e114c4c48b67095a038431244ad816a37d44ad84ad170518965b7845313122d9c19e882d19aa2d3c330922710e602d405d899708fe2e24c068b790b5a10ec3b6946d151e515c0b18dd5082201dcb8087cf12ea25dc4bd88b31096213c468879b090e2d7439083c72d7512b634f8b5c878b29142fd83a5078a239c5bb92b31d362d2a1e2ca450bf60e949598e7f0c4a12b41e2845f0b4e0864587866110e6114cc0680a713122d3421d8657160e2a0c46089610c4612cc91a882116a22a445a944ad874a4acc73f845b095a23b43b685a711d123b63128e950b4e1984439843b0cae2c1cc0680a712da23044278def090e24a456444ad8c4a19fc23b9659289207f420880cf158e3a543b68673095a100c8504625906603343b18624878b3a544168b56874b29fc5b78b2916562ddc9ab866108a621cc05d80a70cf660341ba86570e963a6c5a583a516e224a49b38df516b210a4220982f12fe25844b48763246a23cc9d08a070f8e14945028599082201ec03c934b078a2d8a1d2c873014e19842d3874b016a07442598135118223b4220923516b24e84b0b83a512b61f1c3b18b6301c61f3c208964709d64ffa594c99926ad29fe53f8b28950710ec50395512b9129fe108833d0b4e4d5c43980a70cc260341ba8b39166e10ec46095e3261612cc5418763166229fc6fa4b398cf621cc05388332aae10ec46084b31661271e7cf87408bf729142fd89c716de2ce49598b4a967358a459d49c788760cf459c8b3f0e9a086458c8661170e2e2422f92b3169e1db44e3980d0f3216b45bc4b87967e1d3419e8b8725662d3a5c3c6ad05f22e1a59cce9d1d422d1474d92b316713a86959843b2b9225a444e874b067a1ab41a385a7015e57acbc5914514363f2439082310b6a0f1cbf1972d05393a763568e9c9d3f20cc0664e9da5661d2c19e8b87868e2e1a744c5a71d113a5610c8b209397272c63245fb948a17ec5b78b2984222cba2fdc74b16522cec19d80af0b4e111459593570cc257bc8b395eb1bc225844b48907301a48d4480886311e62ddc1ba8a070cee4e8409a850109e6189c3e38b71021e28140f785fb08212ca63a5865726ae198421d833d160e25844b4923510c623cc1088b230b4e02bcb1495eb0762281c50d854715061d8cc068623120e0dd459b81350a022854598810f0f8e24a406783111651369e2bd8310970f20cc8b14b258eda25fa541c2111649272e4e58b02845b1a141164a45970e291474a81191b4e112c74e8b5508de0aac1a0928925660f1c59a89032526579463a8b5f17262da45418b8e9d3b3a6c41a8b929d37195c3a58a0301d6560274aca451d2a4acc00b936a948b3a6474d8b8716aa0584229936511ca04645ba83330d16) (q (ReplayFast.packedGroup 6 0xd1c6c180e1186e359c8ab918721c2420c88c83a70fe645522d4ca412ede16a2449c22317a516a661b934b12e648e495994b500a50e569a5897324720cce1118395176104f6199813c8657193c1ad889306562c9495991d88ad319b4518432b9126084c1ad8c83299e23ec648832b0ef215a42d4866d138e246c34785a31921271e484822313b230723bcd4cf2c225f8cb65814507ee1de43b98e1291f70d6c5c3432b8426224c64194cf19220d6c4e385a90ad230c433796112fc65b2c0538145125211441fb8b4f193652ec71c87af04620dd42d5868f1236242447d9879065532461118c5a8657308c1958c5c969f17cc70949c799061de41fb814503862d3cb0894cf03924f3c92f862f0d1a5d3c0a289c72fd905260a4808d0391320e449835b170e55fa61bc2232a7130c61118c629483086c1118bf691270d6c4498afb1649224e1ad8b8704260d6c5208145299e1a9c053899f186215a44498a51184130c600b8a40984b11149d14a418426267c5c48bf306b60e544b0923515f615a4aa28a4097e7086c5ca4b898cde29025c3d2b300a52dee71c837496f321dc45090af117d2d9e13693da96c70324be34b39adce030a3bcc14508a207441a784751672326a3b9c3f72e9e1f74a1f87790ee61b2429997d510052d861c6800916b12d76720955918412d661a78c6716a6048a5abc0712f912d4e0eb8e66969f5844a6796cb2fc6067a3e0c7bd0f81266e06c80df13352d361c3944a9693350c9a58d1c968f19b420846178a52185a3aec6670eba256a594c6810a5230c23e0c7c116521b240664b4589f2473259fcf991eba17dc7c34b39a7d609a2594c7c10f7a1fac5944089848a5c1a03ec261011201f2599c077052d2cbeb878b2f0f0a1e248fd4b2fa40a1e3c8fe4b2ba37a17dc84c4b298d9259da593c4492bf52c962d48a2b00a64764109899f04422cdc589c64f14cb19b42d784192e01289e35786ab0fd1244e4898f5c8b2f202434385968b5310445328a2b00a616a41098a269483086c5d44a2786e20c94449d629148230a22d4c21314ca28ac02985a91625211e42383948b530dc419285a9184227cc63945a9864a533c513889306ea086c2d4489386e2332c44980cf0ec6086c5d48b950cde26d619682148b5316a45d48ba30cde26d258ac9a1038d2c4e5328a2b00a63974346837126d62c4c95480a714a12c4e1108b2294a30a841978a5107290f7e1ef982c94cb10441118a6495d34c34311883694cb28ac029821314c92aae396880294eb1d342228b2494cb0dc460e91d92afe533c8ed4a578eda0852515c56900a6084c61545698ad2014c1098a57133e30ec3378a1f299e05143538c33014e169453a8371145630dc616874b14ca4d2a53ad4cf186616945558c1694cb231c4bc4a578426088c6174a318c9e0e542d495889457497c318814503a20fbc224846d069e27dc16d94ba943f084c10d8b969337048c0e44959afde0274518456980a6390a09ec3391755014e111813d00a615a44ac821b177d256609e822300a615a452f8cc68ad325644cd80230ad1266e6418a1f19ce19bc4cd8e2d19bd287e1178568933725644cd4a0b943222d24cdd4cf0ad3086c5e14053827a014c1108b4680a715a409e83f113363974110821b00a62c3a4cdc22113fe1eae10d8b0e8ad304f4111818184422d2a09ec569030204f411187ab14ea266c22588352b611eae0c08569044604f41b886b91a123414b2b899b24524afcb4692291a021694347976f12325cec67b45698ad20604111813d0f5609244cdc21b17a51eae2b48181027a088c15d8c8d2c52242c68043598f560d622b4c1810ad204f452f821b175a27cc5ee4953815a02ac6484569830204f41118d09191a11a44cd821b1a02242c5e9418192a604f411185690b1606024a9c13d044606044a9856913ff1a242268915041e5dd24a9c22116ba29045b0460388e2227a2b4c2211c9d06061108b58827b15a40c084a1027915a60c0813d0c0604f40c083471b7e525423f82d78d461822169c5af0ad108be1fb81452c22299402081c8827b06044cf81810d1611fc40481d326b64edc9f0974108a2617c06d8e5d10a6078c169813d2e7e08bc50f82d71ce6254c57487f91de10b4e6ce96cb145506061698223043606024d6cb33213906060c0895987de22d40a48a56929b0fbc92f94cf028a5844011862b16265dd2495c2a1065a52141dfc7af164d06064958bf7129a0dc40c08bf317be4d2c4bc88f50c9e2fdc33783be929b19bc1fb8bb12cfe0a844a68bdf184a2fcc9a587cf12e625d491c884914161ebc4ac8a190c1125666128bf307ee1074209895917e238540b197e5071e04e43ac494d88d20d3cb2a894d1d86033c3e382511042491c183492ba99e008c70e81452b3618ac92988652cae11440f394cf2d1a104401183bf1232246c91a92392696326468e42d38446086c1698221162a2ddc52089f316de48a459d42d388920fc411082d31256258c4d6805388e2227c22486892eea07f4ba080db10a61a9c02994bb2df927ce3a689f2925711c44f9874d2e262c32169c3f108921a34590864f0b5e0b4c495866d0d1d0b4eb628471113e11240e9891b24720e545a292292e7e2e243a582d3265d26b623889ac925724ac4b1c9ff0c53199ca3f862903d1237e6ef84c18062) (ReplayFast.packedGroup 6 0x1eac03e864f1c920cbc2d78c250ec620d459e4a4580fa084c5918a512c52029c9548e4a946b20d42398e6d00fa12722b5ca35026e307c2b58019046928d64878609083a114c0f18a35244d15ae3448143026e307c1e88ac08a3b0ffc0f381470ad658cc20981c9244a4f3c28e87be94634a746514a2380d6065a014c0290a8d26ce51d8d53005526be20a9790930b3a047198967824e04ac5f847bf8f7e58ca4b1d23910de111c6b481dd0e8a029ca6c49118e860bf247ec8bd186522b656f8ce708c2348a423c02107e6048c71e4837947616923aec5c71c191bc63a583c92b9d1afe1ee8b588ce3194441b466baa362912184c45b0611192e3398e608c53194cacb42078d12081a310c43515251796494875c8ba716bc1d2458f889a258a16dc00905b5095e35782568b0b113431443599456333208ec11d06b1155e2ab8a228ad3074c2c244c195b2057217dc2f905f50cce343858e840f074c10342d38db626ba01dc03b136501f6199856900fa0b4c940821317e50dce26083728ad3084c2b4459d8d7e43122b4c07d05a60ccc19583fd0b3a0c9441a84112b4a0d0c2b48375130a48943978a7d14d259242f286f08b3b01f416992810666188403e83fd06861674545807d05a64a0419986708b57237c2dc459d80fa0d0c16983fd25020ccc19593af0b3a052c53d824f0e5a200c33880912cd2147c2728a268b3b4ebc0e498070bd90b4e16983330b3a084c611459d84260b4c199807d0b3a0cac60c82bb185219bca5a8961246a551400b8c168b3b0ccc5f982d384260b4c03e85ab05760ccc63c844d13e616722d5c2d30666084c10d8ba285a716ac2e9833300fa0aec1fe85af0676211c39088ad05a61f9c33584e5280a024471c86f5038e148457e814325c256da169c64b2efe0b4a456c01700f919aea0c92a9016e22b22e9c2130c9601f419985d30c420c94335462184362e5c4f98ba88ba7174c949807c8ba70ccc3258b8905a5152e2a592a88b57244403e82bb0c960ccc19583751462084c2d587b7296a0afc4b386210cde23f403285d3024212cca3f866718e528c61098c490cde28c2488c07d06662444192867186ea28c43388b8892230ccc48845cf8b9e47b41628e268b9f43242e7914e94c743d48da89392131274e8b791890ba2415247acb15039116961fe81c68b3b4a5c61a407d8666088c531833313a601f41118b470ea257bc4b488f312d623d45a7859d088a02bc2d288c109621bd22cec3750c9a16745bd4b4f968e0ccc1118b4e96f7084c62e4b4f9c5a19b43388c5e968f088c03e833315d3084c62d464d828e16fc3df94008b3b16743268ae8964b188c2a149cb8e5e272a549c4592fe9272e1ff80911396148a545c72f2d4901f6199807d0446298e1098c1c94bf4d2c3d7957080fb084c03e47d5824238e203ec22313a6199c0e88333067616bc3278c250ec601f461789f314a230c405386870b2e58cca3a81e9022e104c41887dd2c0d01f619982230b5e0cec3278c250ec6274c0e887d500fa237c335cb4705a501f6294866700fa04dc913841b0cd628c45bd466b8cd62dac5a3407d8a5216bc19d864f184a1d8ca0c866703a21514214807d2c8e24461ba8b4714611f56a0c866728ea07a4be381370826105c01584292d4501f662e8ccb09ce317c488807d1862058c0c287d518950d56028851e82f705ec1aa43d598920f545154a4d8ec616224e9c3332afd273e0c384a692bf11e43ef895e91f70624b22439582be07549d5433386664acc1248394866716bc1994851915644723d4c04d0bda1fe442b433386660e5442892b3068e360c346914108fe18249db85b90b025d344c246c58f521b14b3b485186660e5431cc1d30d16378c23f863908fe103c30447a98d8a1ea21cac333072a10442df8183094e594c06d822b0382022c4e947bf828e19949df85e90f7e5bfa1cac3330d1a21441ca92810d5a20ec4e785af23e2088c47d8a418e96328a4e7c1e70826051c2dc86890c12131404692410bda07242bd87fb170923ee2d7874d23e12146485839584360e54336885108e21a24959976f24822fac5d78bc1019e394a428c39514821a249599253178227cc5d7439584360e52378c0910e5e0a64957851e83f307e406f80d904562a2a1cac3330d120e5423883fd116a5d04008808b10ad0e561ca8a408a3b18d4920440f829613242f6440b886a1472199c3330816242c20792b30b161bc4428962904463292428c2231a79103e95980530816236c208866d1499102e1998a5f0666102c01384108817102c53192b3081e1bc4029976f10a2329464e843b06621472428c2232c5234f2378c22319c1103e65f8d5d2c5233c2205c8fb2566103a013d6530306214400981430816009a207c5af1526014a08fd419023e05e44e7877e823f11ec20781fd026e1bc431a811e91f7298c11188fb28be5b5470f4a6392160cca51bca372695271e0678a609127116c22f8bce8b532fdc9a58bde8a3b0f242fd43338c9e086c2d488db0666302c33682d3176d0cce2d4833325660922199c8db082216f433693e102f2058c9db832b11260ccc4b089670f6e0afc48088fd0ba6166c53184b109e20f4426b95df011a14722d4c5a9176e303c4f992b3179116a62d4945f11f7104433692b3149a014a2d4c5a90822060cb6a96532cb2))) (q (ReplayFast.packedGroup 6 0x188446488a1115e23443e396770ec64ec420080531ab64afc65c42658cae1bc2088c053088202a41cd88e525025dbc08883d50ce64d2c4b99239296a242c13243d580a615ac661962912163582088c0531a620444697439b80a6242c15d8d412c5215ac654437180a634b4b14856b193d0d762b580a8857f31b4119c5bd00c902a615f80a909060d6c119814706ba2664a1692bf18fa029c8fa834706e230ec60b840b0e9a30b41f5816f039223f435680411156286a1b8c999257e11041b8840b2e0225cc4bd884f16b636c41ea816f18350dc62c8839a86bb014c0a3848308825abc61c8331257e58cc6138347014e0a843a697c1103e0dac6fd82a284670afc0548483030a266463e835d187630d419e840b116e30b41e39249029a305c1a385910e9a08ca1aec0a906620afc0c2899918fa11041ae8b5b0c420f1c1b8859107ab0e6cb808e9b12e636c4610439b985258a46394371829a48a49248c4f1d36315a1aec8c9119648d491c94b52e0231e20c2c053090611041ad96af18ee30e43db86530662239445c869f18aa0614613834705461d34742964d1cf5061602987df08f248a40c28c71139a0ec43158a4c857f0844054416f828e50b41f5817b0736070a09ac6530f6e14dc29c84a513f502a6054816f026a563c61741358152563c33a816f01522664673821319be1d2cc17896911e6142466e81351b060d1c119c6ad229d04d643992bf014e04d4670416f8152563c0b780a90882266463186730426428462d416f8152563c0b7422385425f3a0b7c0d50cea02a44cc8223046658cc2c8816e8467360c1ad8591044208cc3db8d48846708846a197851955088e91492bf0cea0d6c110821b84363522110ce9b2a8a4a34554421b8cc2114c91381212452350c3a5835c82df0d1c6c186ad2d6a403c092c74d148102a602980a918c230e494082bb18ee31fc088d76b296902a6029867504363394535928105760ff46778cf5296a11ac4b0896910ee48d444e934b2742585c66c87c70f9a1f243b2846d13ee175c19489ed191608845068ced015205bc06881f481531d3422080a90b7a38a4bc5840d046605b409281108437014c0e680d508ce086c94088e5066a4afc65482a10e9a2b2443c88a30d0e44fc15f421b80a6119c06a8675039a1104111832b05760ff410d94b512c221dc91a913f06e25514698437188da27dc19483708437014c10d8d6286e3014c23381cd12c225b443b9235114207d40b18407118a0a84aa28cc28657014c22088e51a8e360c65494b505421d345648abe857f2c44690422380a6035433a844104460aec9148265296a258443b913f13da34c48508d2c84cb014c6b190a11ab5088e02980d5088223946a38335296a258443b913f1a4248a46a085a726161d8c4af422187d6492210dc0531ca632f2109d2290b22014c6c18c6119ca32a40c0c0d514ad028ea9d976480fb0464029c223043601f402980a325661272051c22101462c843378b0f0c9e55142d7841880a7014c00b80532566084a029c18100fa088413289ff04ca10142088053088211c422685d3057e0cac1b889a516a10dc620284110cda11c422689a521422e0a195c0a3134a2e32132c22126fe29149148e4b1d36028c722418180fa06041b8821300a61104132922904420caa1b8c0a304422dda195c07d13e6397a132c66f00fa08845b790a11695084e8ec807d8abe0994195807d032a287c0518213175201f41b88b1308210996132855f0b16157c2d7821300fa48a41b884110c9e028c1ea8c7314ca30ca1eac21300fa4afc0518a9f0426193c03e8371082219b43478919246a028c15f83d52c22247c425891b247228ac3a58af9066a4cbc3b1879d0f5e1c8436b82dd05d62cba2afc55f3002157c0518bf700fa0dc4208864f14ca2f0a2afc07d06e21044336864f01464afc10985af0d060eec5bd82bf0d1e157c48c92352f111a0e03e92290d060994109898a8d07084c11080a316ee099463146178b7e2b14a1c45a38a524e1a2cbc03109d62dac506458f9c1243122afc3bb0556114c0e8855f187a05141ee94bb001239522c5c19500f9157e1a089f689930f243144207abc2185c2648031040d1016a2f858e86571ae403e40a38146165c2c582230d1a3b8c19591d92c2202d40538371082219b4914844f0abe193c0a28b7b15d21d2c2d1868f118e0fdc48d896b11de204409a87af06ea2bac20245978b2e028e0518b868b2f028c2c58223042630f2125c44f07ba2d4c35f834f2976319c12540a38146162c9ad82230436165a15fc66d057d165e2c580a30b5e165c46d84110cda1a0c5f78639057e2fc2341c5af0b2e193c46d84110cda5624c1745978146162cabf455f83ce4762051c2230b16157c34183710f5601f433391d908fe4f849db9741003a06342a294750b2e16fc051459780fa0d6c97785812641157e2c584110d0e28d423f8265276e5d0406d855f132a23ac2298597017b02f41074597844239d472f455f8b16104451a93b727c2099423f86870cda07444048a510cce48a42948597041e157c6db85c92c0e02f44e88a8530b5294611085d3057e2dc251ac66d0b16476403e9229257e2ba454d8b7a84cb15ac03e418587ce175c11a818504c91eae72e837100f9162e94982210b15009623080248b17611451a858b00fa) (q (ReplayFast.packedGroup 6 0x114c43992bf244e029c68181210b7a195c3a58509140e33fa04fc0a90046588c054859107fe02a40718999004617cc0b781732566084c4ee809f060e10d4104812106260dd410885ad18360afc17e8c5084130824a164313867a102a183c6ad03be258491a934b169231143a591b68427051cb198209afc6084a04fc0a902e605bc0718999060e082433080230be6021404582670cf64c7c2cd8213026e10a404f4213a85a070cb65819e813f00c42f981d1024204dc01597c7013e191ca5591cb0ec6084a104c4350cc2008c74785f30392071c0a1813704ce067c00c807100ee5a24209831d064e4c7c19487630b360822183cd3b1a9232ac6a185ad08820bf6259826d815e2302133c67f131d099622c87b728cd05be054814d010a05ba10dc7b7080105be054814d038e01dc03892bf0cc2114c913812100460aac416833f063a2d5c22b876302de3684109c435067a4c2c10882be82df02a495f899902de19cc41189732472077ec178aa882e71424054416fa57e086a071c3eb004611d405485f302e619cc071814702de4afc0f396330386072420a8163279e14243df961b0b76472c12f8763077a1f1caf3881c81c702a4284803101c505ce05483eb004611d4abe89990cc217cc284867b263e1644018859b02e6038c0a392bf03ce1efc0e181c91d1e1054219863d279e586c2cc8ef90ec60ca40ef8209a616084463941df8762350a071c02301520fac0b985910cc24c7c33d85f301c61ab4b7381de82e750b47b397c7028604dc0b941df815219840118e8f07d611d42f981d12d9608240e4814303be15444d89590841301042a882572e4d038e33d84750cc2074422982ab029a26c4218801b04ce038c2e48d5f139105ce015841518cd02a602980a900464acc0b98cfb0222341c94081950576345464a8d190ca60c1c9a541738046255c109411f80a6110464f8cbd19861edc32984008153008c4ab82130152014c01182f911ca099408f968b05fa0844514833d18aa309c1a583c90c421d3445b826d1192233432c8c770f5e1ed43d988af10960a940a385ed277e59e426386350b8231a436485ad25fe1e6410487c70dee23441d586a902e6503217ed22904cb008c959805308825a2c1088c5518e20cf413242c9a27e0acec0783a884db110424388b90c3e0dba117c3370ea202bc50d95ee8153014c0548ca90882008c472807d0e9a084c690834b0442047c630822f12c252d49918d470f5e051cb3c93bf0bda34e431a85c1275e131c2d686c925fe1fcc17e82b30ab2163a117c463039a11f42f98877117e44fc14f80cf0efa1a1c18983228443014c654833b11ca350435680af2b92169caf58de112d21c84258889d28425b9cbc587eb136e0bf2109c05311ca59b401140a980a6008c1dd8c6108822394b36975500a6348423e95c912c221dc89f80cf0efa4b02011c0232b1e016e01196370152016c6638999199e0844615957d198a4d2c4b99239117a242c664405b8046563c0119637015208bc339805b144a514c6c1859b121611a4358959880b708bc33980232c6e02a402d9229257e084c61e8e311881084e33982110441016e1178673004658dc05482130b22016a109d637033a42841098d00845f008c4cc9637015234241178a25192e58a44858d12845f008c4cc80a92c6e084462441198a1230fa02dc211188258a460c402380a602a402d8359299e497c676862b0c92046461c9253129a008c1178cd919ca322c67a87cf2d0a10ec3a8867320ce208208cc053125233bc2de86750422339415d8cf5023209b466c81710f9e579c9a5426da4be18c41fb814508a207441a794bb130211545728b6680b7014c054826d05924a0415d805b129a33ec68a8d190ad6194c9a58c95060f25cc222874d2d7d016e02982bb03420c1ca679611014e016c74d876d18e223b4696405b80a65dc463f8d3100b63582183c05319f6311c68c80d50eda562a164c26d05920c1c1fb94cf0046497c324822f06ba0efc21d833107aa0e6c200d73d10290d7602994cf1a8224ac6544307859202a4029890b0ad63444b148c948593014c054826d06ba58440538451028a533c0f382c9042231dc63880530876169c46084b31c7231a2164c053034227e46308d4108c2016e06a913f10f221ec477923910c6229c42583350b4e1d2cae4810f0a8e1e74201805b060d09b605483eb0802113415d957708da27dcbb782c9028a0d3ca5d8ae504da6162164c0532502311c68c8d150ca63a6c53a82c888035dbc02980a906ba2394228814507d60d3ca5d81d129425844a67895886bb014c0888d068593623464a411180a60b22054c0a90222264451286611b0650544cc840106ba55f44858479093a079c0a39633082607fcbf1809b279e1ea4304449d99e2102c66b44798832435c66f441999a24d2c673435d822202a44cc835d0802514c2cd890b0a3a10144f38d5d2c5232fa202c74d0e9632d2200c111015216f4200812100c910063308509121650b491381ff13724a7a1b8c4132d0d04460298111080233941b8968506b6621422080a90ad6322c19b890b0aba33b2200c05302224a0467782bb19ea0dc451b8cd887ab014c6b0978519850e6e0298d2d2c52327a1b8d76f0151044602980a90222120c472845b12165acc9f093b702c6033c19883710d3e) (ReplayFast.packedGroup 6 0xdbe90191bf09e6475a1aecba90432318a173c2e7065711d422982ab03a226c419f983f04be0fa45e5874085cf097c19582e7067e27ac1a883e905250d4604d982686570cfcc1f89eb04be0aac04d8cf930764d54c13853b0482508c36f829686270aac6b9927c8623198492f8110861f00642988c8085f72b1c9f042c99016203406142c588fa54ca161c41329ad06560298ce504322f3207bc06f09d9034e03981bf1dc61284029807311c902e60298c150432353a039c44b068a1ae41fc92b5301656840ca841d083e034c11f96d3111a0e2c915807302721fdcbc3959501723652069c195256a11ccc0586b9068a06fc160833505861db406980f705920b1431b90108593014c0df86b9032a0b0495a847305861db419a83f9068a0a6cc0a872106ea07242d6812113fa1e6c5d389450cb6258a162c717259201dcadf40f781ee4e2479c85811ee603ec7e540f780e256fa069c053037e1ae40ca82c1256a11cc161876d066a115c20f980b07f20d14225809106ea16b407b94d905da1d14145827101a656643cc861b0cee0b144a28ba71f8a076c4b142c58af6376c2c0913122b613cc89e42c380a631fc1028c1481a70b0419a8fa70586376c80580eb01a63f0a07bc1bf0d7202441ba85ad010a06541608335256a107c239980b07f20d14225938901ee0b142dc40f780a60c2c07b900901aa2e9c62a8c4718fe10fc17d8dfd298e437a162c335037e156c2b082ef051609c416182c501a64462162d00f200a1e0427990110af2401a069c053066a0c2c06980d5174e31546238c7f087e1db46fe90e721b615e49c890dc8587014c185900d2236438c06a8ba718aa311c63f843f1bf90b06029970480e749d49c487f700e506fe0c2802307e628b40a2841106a2584448780b5046a28ec04281be857f0ca416082c3058a3ed2136c59f2615079e0b88877115e0b220efc0531982322cb808cc2828f46fcace920a8223008c2088135028e16440884147828e5b0c2df81e72c664adc1878415016e0afc0dd8bb316161fbc03786148223014c0c281111a0e008c208802718c2014c0e6832b11c904d6011841106de19e4330931f026a0d74326413586de198498f859b030a0c44088850906ea04d462e8c5b183a12cc222826c826b0614011841102220dbc330931f13320c44284803113ba0dd4356859b03a204d46518d431a02389469e8aa90ca61edc3a68a7512c225a4add8cdf246a218c9d087c72b26077c053942d1ece5f1c0a1831283bf46dc2cd8370826b1ab4330859b03a20eac6468ca50882077c3a584b312d2230447980a70ce250b4313812102690eae2cd8445015e1d44af78de112d2218c19d95eb06e31404279810f239e07bc96c90a486df014c0888185004610440e88ca91a0e35041b8836f1a8d0dc6029875113f625a444e89d919ca4c3c472436f8cca0cdcb61431180461044b2983712b8d04460118411030a074408886790cc24c7c4cc86990b3610ec2c88509004e1ab4018864d13ba08441ba833d062230846148c2318321d2caf1845f0f6e22dc2598c17078e0f248e18c1b0fd623ea188c31108ba31046398c6d0ca622dc61283c707921db462788f118650c463a680af117a0ec4b1495eb1bc22a0c4b4896d0ec6140425984f30a4a218c427810f188630d48e793f70c42033c1888c5086bb0614011841103a25b0c0f396331f72131420d855114e104460118411004e027c3ee930f140a0442195d30f19ca119c06a832a866f1f846ff432780a63464a5a8d62862710544d9427384e63e5a187d419038251d405b8a3a860f014c6548d412c52339217ec0531a0e351c3148d20857f19940a385bf2c6637cc57887e70386061c2a2422f8ab6546a109ca810412477427f91b48413140cb63419d813a371a0c2c023082204641fe87e70b4248a494095a1068a128c41c816f046a545c37a85b928be0614086c10d02023fa20c2c3750b5a45020b9c13702fa07020b7c45302ee08d4176411980461044487807502de19e4330814d0d32061c08c87f32b7903de80180f7222d05be0298023082205bc3ee88e482df008c2088075121e046656d952714762a8c01540758ad6008c20880750fca1f742408023082201d43ee845303a2027c330814d00362a5c9cd81870d021a6427584a70fe618f44388598813f014c47240758046104403a809f0d02342c4e6862d0c1e2bcc2bd845303c606dc0dc93c710e6243c91481e71e720ca408c87210222014c683830f1a8104662678803205a0464088c1110422061208cc053056e350204fc0230822243c22989c1147618541688af3244e13ac04f40e38d0210a49c19762813f050c09b8c888047008c04f80a908a24a5a054c0232566014c054809f2c6e008c3bc88e48153014c04f83f7004658dc0a281d12d92584492f973f0c5618bc31888e5055611f430592650e2a4bfc1728910813f008c05496230152164404f80e30232067408c80a91332027c330802303424acc98f859b042231046248c19067a02bc256822f2f3628f44604119815221cc05392bf004620b404f82111882310c2d3843b02322302071c09f004602a468080e3191a1d44057819d0cae266468486610d5a0cec2d38c252b9257ac2568de10ec625849598509263e33dc91a8c3d19fe4e8427987c71b4e473a071cd010cc2)))) (q (q (ReplayFast.packedGroup 6 0x51ca4c5caf3263d26263fc85ec92c7099c569808b133523fe22688fe92bf16fc2e3815c92b343d48dc830520391b6636c8f6e92af3dbc89c84fb2299015616f805492a356745d249019066555a2aed7410bc904f62ae8901172a19fc09e8bb111ce2c344ac956310722edc34c89c314ee18b45dc9663175d239e4808b9511ce517c4ab48e7977224045ca855d2afa25644738b1912e648e4a5a8bb706ae25445d84959929a255e5d8813d887604f24a8c8bd176a16442ae413d91ce2ef44808b950aba4acc5d5813d0eda16441d88bb4929b2eb44808b950aba222e41c888a91cf24045ca88e70ab924ae1a78b612bb524062ae8901107224aa480c901125708445d8490184162c342ae892b176a254433e8ad12c5e1f1c5d6874b129a19745db8325302627ec5dc8baf12c219d40b8890124dd25464958bb504162c342ae8bbd08d619dc3a595ed27320ca42cd95990365047608e8646929b57cc2ae492b9e4e157248fc5f104ee265a48dc0cf021d246632d934b080225cc3d7886f14260e42489c687040a1f323bcc56f2f361de4bc6868c8c5327d4314490f894a081434148538ade08142ae42cf888657c4167477992521114bcd8779299e1d34166889d12d2205c329871704161d423bcc445111a1de416686532c091bd637a82050e9a15ba3bec68d040a131237ac2050ade02acc4b8d688a9348ec6b4452f816a28ec56a448786520d0c1a281b3103a01f441a83d508f211f4160821724d61f844b0945f246a10449a5976f0fbd11e640e80f9101614bc243877d0cce51fc011813708f2128c5064487903a11143a6880b090e1ab42d386572bde37841d8896909621d8c47985490a4a1bd4b5a97ed0822008c3bec20b0fc11bd624385a71fd616e410587e100461bd423c452f814e02bc954848683671df41a283432b1e24740d986ad0192321c29796248efb20e43a6834506861df407c8f270d5a03247fc852f01562f1a3bec67b1072078441c834506863c9c3a686ad01923fe42978c33040a2f1a305c65f2bc106ce3a6874b190d06960d29045212606cc7af41a58c16415c0d28f7c8c1706b40d38f528b0b244c84745059a2e02ac60444c18e9a2ed21c0c74b0e9a30821a0c83500f903e61c0832513220d0423883810d0a03e4a2f8585074a1414b2c877d0d9229dcb89860a86830e042c280f913220d041928403880658a41df43aba09a06bc7b8434181f20e042bf899101ca0c941ea40f9870215fc07c89111c1503e61d5838128be16141d2868508e25d042bf9659132203e448783550682223435684c101b6214c07286038fbe29dc1ac4355892201f21a0c3810d0a14144c892b30dad03e61c084710d0a07f40c685052e8216144c8844d1586078c1a086031e7203e42dc816f149213941aa434187560e04a2f8585074a1a14282965913220d043ef86d714ee21041ac43ab9cb20e04238857f1ba20eac488c04300821a9a1d5c3ab121f0fec30143ab87022644c31844d0b0a15fcb43862d08e2374417c80cf28be0e9434285050922223435684c100920eac272872f15c22bf21d5c5b911e2020450183aa91e33d040818f8c8703104401183813116465c72c890f089a27fc3448d9d11e2078a487c3810822008c238844d1bae2454a3e8a1d03f90e06238838129a123ee3f085af136a213a1c0c4110046062c0c793690822008c0c5818f141a0e944c883810d4e08d49e783e5111a1ab4260ca91036a06c47a9438187ca27b41c089a1031e1044011818b141a0e94260807f036a0422260c9910316063c50689a107021ab444691df02060f440218f408703063c1c084110046062c50689910b72036c2bd88530e5e1302478c4712eea00140fe46c38ce61b0a476d22902c12396914936a8fb720241a781a102c24d8cb71845127c24edc3ed80a12be91eb644686ad2289091e12387ac8f231e446c5878b0f264862468c5710c8d233e20a972e918f13dc5c847d38876573a000c39f0f3e25443e98001282d22e632e898891572644188405380a62c1a1d2c05307490c2e029830a911b014cb4e487b80a65d9a438c0531669213e0298b42903b014c645480b80a630e23f0c05316a91f7e0298cd88f9b014c5f447c980a633ea3dfc0531a591eae0298d268f53014c690477d80a634c23bcc0531ab51d460298c768e2f014c5c5470b80a634ba378c0531a8d1b5e0298cee8d93014c6b146bf80a6355235cc05318f51aa60298c108d1f014c5d3468d80a631c2343c05318a91a0e0298c468ce3014c630466f80a62dd2336c0531a81193e0298d388c9b014c64a463780a6344231ac05316bd18a60298d148c4f014c683460b80a634622ebc053171d174e0298b688b5f014c5c945a180a62c7a2c7c05316fd162e0298c9e8adf014c613456b80a632e22afc053195115760298bba8a77014c5fa453980a6305229bc05317fd147602989f0898b014c60344a580a62f6a24ec0531819121e0298cec88fb014c5e6447980a633ca22fc05319c911760298d4e88af014c63f440380a635821eac05319e90efe0298cc28777014c6ac43ab80a635421b8c05319d10cde0298cb085cf0cdc91f424385ce60fc19f82430e163804a5b83aa84870b9cc1f833f06260dc41748243082a097c1dd83e905350eee12f8475050e0ef438983abadce233a1b8c33f0add) (q (ReplayFast.packedGroup 6 0x9ce00a86850d3109163308ac72d1101d600a8625002a512434280751ba223a4ba096592566074c2188027137e0e942f9824514b2183c10e8d932cbe03f40448385022a5024401871104e6108c8b7985722e9108e0da8f63036a3da47cc80018e0e0002044ca9901121fdc198424583a6005434281fd289215d403a8dd111d25d042188027137e0edc30386470cba1a4c12280fd2cbe0e9421194090aa5108e1c887ed06630cc40d8916f230613cc8ba4331a0c241a4279905c861b00540e99677019a181c9bc85750d26149a03ac1d300ea10c212ac0151d464b2413e827b14b21aac266969680eb1a140fe987f07ea01d210ec8d90d3107ae84d9175035a3e1a0f2c6f70df61bf487d4193842e2f0a03ac19318a500761e683cf0f91005600e807501f2027c6e2807501f2027c3ee85ff03222bbc10e86850c1e18b400a854503c9005603a80f9002a009c10f83a4803b01d407c809f003a1dc49878015067a20243ee821d04521a142f984ef09ca130cab28a4b30fe4ffc31687770e4e1b2c0f584530d5a22341a3915909ba44ea0f5c19308fe074c65381eb158652c210ec07501f20874116c47f013d087603a80f90d0a08740218051045a1394550987f00fa1cac41d8777151d08b612a802700ea03e4116858e84ab08740288043061a084c12a9696861b0c3403e807501f2386ca8f430d80fa01d407c868530fe288404f42558d0a15ec920422d843e193a10ec02704520874c38822c843b01d43428151027e0f44332821d151901d6b2c825506621314186807508460c9429c4423b05e25a44258393256611f21c9c5a70eda2be2198c02704aa09b610b83a484ab0c34220807508e208a401381d311be4acc1988393296a2584136857f0696118453b8dd10b42072c12a9561109e0a7c225834530850e4e46f8717042e1272198c7e10c061b5a186c229004e18d410b84a485fb02b4057813c845308a4192822908fe009c3428015043e05842ae83a48453009c04f847101f215fc9599659019e3744136830d05fa08a4232844907da091419881cb042e213c3b686bb088602ac15088fb1146210c30d886f06925cac0ee4331a45e0ca41ad894d0542298430d844504110c36b88809e85fb11f410b87e084db1f3410b85d2845314e410b85ae84131d344a78816830734f40568bf081c34c1426780470389009e1ff88db2daa060ca2f86852cb2594cae38027038e070c06780db01c2108c090822b10b2010c3ec85692a4e171c3ae86492eae4c0c2c682090b221a741a893050fe21fac114826d04320bf46a18d011a6634f43b685ad0f6e47ca17ec447015a077443a896d14a509b610c8cc719c2337c66e87b7015a12cc7ef422984522f0c5e08bc909922efa114c26b04522f8c5018bea84d72f4c5fb8bef17da11043b6833504d908a6198826b079208a2135c33117aa2f745eb85ad0876578a114c4350c421ef4ada88ca8413594c1ff8183038e070c02180db0fb21d742e397570b1a216401386852606596446d96d528be082429d847d094a14e43e6853707921db42d6917e84135964a2f820904321ea2104d65307fe060c0e381c30086036c3ec875d10b2038411586852606571c2118569159e09ac20f84132cb25b54a2f820904520864b2980db07fe060c0e381c300861f6434293032cb25b54a2f805a84ab10fc0e582a1015622fc4368ae68453048498292510aca2d0410c86270de2157c17e87b701560e747d9420984124c1492885651682086431386f10abe1edc0558fbe8413086402d4015a566596400a87a880b71ea406c805b0412193c22f83350e5e4a848da91dd229a169c1418a95218d0826327845f066a03642af87210a4608242d3866d012223b2104c64f0e42146c95785230f52117c87e91412352095414186d10e4a3934862405b88be0cd427785ad00b61c841099141051a09dc87e88c7135a45e48e3941d093d016e02d85ad08be0cd48a091dd051e3e2a02dc5ad002a104422f83350d1203642af807d03a601fc04082090426450433787fd0fe20a1402d853b0442117423f8a211062111caf583530ec619b4313879b1bc625143ca86f084434d2c3b6896e802b005403ac09f11b6058200ac0d90abe210403a86270cde027c404801514ee1bc206cc09f061a19bc23f868b276e4f84ba080d903160cec15c8589088a085c3b1853b076219b42c086670a8a4a8c94c944081b311fc3459741061a19bc15c807d0f52111410b853b01b21bc453b86270bca088418340d980fa1a2c23f880903a6199406c83070a524b8c6db40d988fe1a2cba093e1276e036447582290d1620240e982210d8a151408d85ee861b0e4c04f88db0822008c29d96b30f524f840b1847f0d165d0415c82f9068e252418687632cee1f1c30488b10d46189a458c4610886072c19d834b139222c415183ac93930d2c23081cb30ed0c3604f96b30f52118415088db0822008c29d80ab276e033c19d830d2bfa228a1c9d2b308bd0d8e22d82a106c62c0a176c44f05e20e4c17641df83be614409e49c1917a13123ded3970f7a46543c691908f7b4e5c3de8787231d1ef63c1939686a7113c1a987bd071926de27b8f90936b140c5a249b38c5a537a4d8c79f13d1269620996dc933739bc0b38c6e932b1fc49e342e385c62b8a4c8cd3d1a7e08cc680498f8c5e) (ReplayFast.packedGroup 6 0xd240908d0d08920fbc1c745ef85fa2f5a2f2c2fd180602ac65a459395120e922bfd0910f26423229bc59317da14dc2fa8b9f0bca164c5f685370bea2e7c2f78bfd0afe30043018b172afa15a49a58973247252d42ff46038b262fb429b85f5173e17bc5fe89c30bff0d5c5fd457f8b262fb429b85f5173e51ac2f78bfd261215fc58b89c311722fea2fac1ed06e917be1ba859317da14dcb2c856928be2c5ca3581d30cf200c42f78bfb0cba16fc51f93c48bdf164c5f6853714ee17964458bd48b27120c2c9825506e9164e5fe848301fa164c600857f8a6e15fcc258bf88b27120c07e853706ea19fc9298569087619cc2c983c707922f544b18bc5214216445fc4593890603f429b83750cfe494c2b4833d0bf515fe419857f17da10ec19e83b12c060dd22bfc67d12022fec2bf8969113a11cc65795ed0896239c4ec84868aff22f43a58bed13f658bc5ea4119ac6e04622b4c7ab0ad2346c1ba8a170ad2346c3d5837501f22f8410b8b6508e2032c2b48d1b0f560dd407c8be11a4a1d2c2d380ad28d61ab40648feb0b024acc9848ff719a61db469445698906087c10c8b6517c20c443d5456589a2388c267455d90a6154e039936a88f301cc40e833b08f1042679c84910211151695983588a0b058c2d244dd889239a2264c2a1065e54d2250c7c11432261a0ffc661285a489cb96806903fd10e69f08071276d10d621a86270872129221ac435087e14ea24fc027082112362af8219027911ee33682190989080617e82010ad5117634180f9094902be10080af01f21a32183c46d07d2121c249429384820a62123c533048e0e320fcc47b03f108ce0b092531dc5016e02d8233002a4d92119c09f00b604bc333862b0c5a044413594e7028a2abc11a8773060d04be0b088db1dc5016e04f85f500b6189c097866702c23b8c0a0c0d90942157a097c5f500b6189c04f862b025e02a49b2845d052504be0b08ee30cd20fdc9db82930f86050202dc09f00fa0d6c220848d022214ec77193e1276e5acc0bc812f0cda19a42d380ad11824acc1e884b10296016c2f68581137504be33186f1025e08ca246c66f13861bc4332816088bb113c11f83f501a619bc9b287db1ce1106e1b783a4880b567c4da89b71f0d0eae4cd8e6f1a550df632e94a92aad0dbe0ad8a9886631d34326430da2b21e0c8ad42bf857e5eea149d2b3060d09ce0118865082109aeb088110840302bc05584c483270ae4282418d831a3692082c70327f9019600a81050b2616d4b9c86850b32064c008806508fe11c423d8413083a009c4df83a528ca0804aaf8e1727fe1fac0c697e501fa056c1358a9884033d9c561968883ef068c82c4105820a005403288e903ee064c23f847108f6104c01389bf2eae18b491380fd244e561c1d28a891c3209aa082c01500ca23a40fb819308e2104c021805100923d9c30a8255020a5a5a0c9c193002a1a142cc85311b79064e03281f707a206462e3975680cb01946e880650d0a08042cc408985fa28c40558bee80eb26144b38bd280cb005431292b303a6005403a841b0d0a07f4a24857511d2064401389bf0112064c1398661158e191c35685bb00c909ce00a88e904ab009c07e419381f21124225815b137a03240c9824585fa19120c9c8391f5d0226b2c800f25660914964801500ea1a144748191082e009c4df83a5011203e4224844b02b61ab4b4c819311aa4bf40238a99091a0a5a0c9c6ad02b60e940c9987f01861cb45b99696832761fc41c8c8f043a1b843f783308113005434281fd289209540138015137e4acc474830d0afa003cb96942d008e0e94139819307ea02220c9c193074909ce00a80470d0a0874082836e84ab005401389bf074a154c00a8027137e0e9412a87f90fee2a64028969684ab596400792b3048a4b240e9801500ea106c34281fd289215d44748191082e10544df80270d26191cc3f860704aa030c26687432d2e1ab417182e90ffa0a4a12ac3a515561ff4b4b80510a8909160e9801500ea106c34281fd289215d44749659256606440078027137e09146d4864704e616ec30388391b2a019400a89bf0e521c7c12a880280cb0e9407e8451158e360c1a3837d0242453c358806508090df6a1689b907561ac4825812b080909166d48191002a23a44df86ab099a074c03a841b0d0a51242ba800f0022105c01383a504e6619c4ad888b169a0df404480fc832301d420d801503a6130ca2485752789063629f8051303101d600a9449002a137424f85b52a6e063403a89bf004e1a1406d83d1048a064410e845d09920e942a9c0811f351326013986101f91176c3080fd020a011c1b7419183a600542168575098626fc06d8245031a0f440728191004e20e42da89bf0aa620e42da89bf0afa5cb402380fd04d60a44146845d099109ae02383a50112064e10f821704d6064a2a9c42501fa0e942a98545810215122a9c05102b65a5c3fb87fd2fc9151654c87fd2d2e56747c985279f2a1e047c844ddaa6e0054186944887db0fb41c5445d82021172264ce3f1fdd130e32e94e0893f189400a445da29a1cd489c4443866a0cf46704423ae5a536a03ac075269a00541dbc5b5006101d600a89bf28921a140fe80db048a01d40e9843108464ddc3498497043a0fb41db4423802a26fca24868503fa036c12280751072))) (q (ReplayFast.packedGroup 6 0x316a358c0470ac91a8ec0685b51bb9196610286588b3f08642cf46a18b3e1a6e1088ba08d0b2fc41088ba28ce319e43088e190c5a1a62334c047099e0c5632e83148cb3086462e45079656467a277c12f013d12ee27784ba8153141c05445018a0202a225cc4b9015116b62d680a889ff13fc05444fd89fa02a225bc4b7015112d625a80a889f713ec05444f989f202a227bc4f7015113d627a80a889e713cc05444f189e202a226dc4db0151136626c80a88a07140c05444ad8e4602a2103c663040d09ae13591cc8327345c0c941ad835a12b20a9c0f902a501d603a8e8087db11241f6455d8aba3b8a32ad51b12a10f761ee892a8c9f0ffc6bc45238342148a082c05f0209191600d88468bbb336c45642578d7a095a24cc6070931134e02884d12806177401884d285471114151464386b62142312c4590cb10aa63f982a88c070b2451745f5859224b22f7c661285a010c4b243658dc629fa192c3172771099605486d925fa255a097c82b025d05162f68519039104be00a8325025e0514192811126c9007600e8635109e1c5c13285d2803b00741b242738ca6196c24e4245a4520e920a2c82b064a0514097959b0cce016c108821f074a09cc1224229847e1ab20a2c325105605141149364828b20ac1928145025d0e2eb7d838b29765ba40cf459f98b608145f7459384320844246c74b174111ee9cc807c84bb0974b0b44798fae2b321c7d28526d509ae85185f7240108767c381b522e9077e33c821c810302040544149923a0e9207ec0fd0d5a2234b08814903be0fbc135889f090e0be4b5a815301aa40c2135c0fd03be0fbc0a481452b361924228841d08e611bc1c787af111a054c408847912c2190c20141df81fa05240a2959b00b608441224149804608a420840fd81fa123407e8ee304d603f4b14847a81fb0fbc0ef81490efa58a407e414987de11c42c281490c11077e429945f2ed2121c17c899f111a077a2c7c0db0efd1616054820101921ab444685b90b5a3faa2b4c39b0fbd0c363c88d8b061a362c3c3878d22bd14de0e383a48327064c65d452f92a617ba291c1d103a64d5a254c1c915320e920d3c4a9034e1612290c1170236070226ec5e1013107060e08592896706bc7ca44ada32245ec3c5911a8427084c29180a8880b167c05441ad835a101488b41ad8f261e248bf41a7834e06b47a844058f0e447a1ecc63d0b8e029401543c5907204921ddc06f0ae2130c276412996661a8203ac1a100e9049e093812919250dd69db93e128ea375c00243719bae4ca21b2c5d3079218d21b1c521080a02a219bc79f00750b3eb4b80a884d74acc0ca425581a60d1a125c4b3015109263a68362848b0914a679611028a008c35c868d014e19c41e2880b0ee6027a122c56f00e609140a280230d7209ac05d852e848b15bc039867109063b8a0d9c56f088a005c40582a1065e091403e81b3127620d4343889914f2115a0a9c1531016121c237898282a715bc0a98687065e24a43a884450ca608244cf845682a715bc19783d902a608c43bc41b3889a06cc1508306836701f43a6833b088a0914226893b113a25a440b861b2bca20d4243889b08ad054e22684dd069e054c1c68e6b245a27b43a887af0652121c0d9856e848b029c95480ae83670a8441a84570ca65f04222874d0eda040c91e40fd890e055416040cba4ca092a054c0cb0152193c07e8d3b106602a4065864f01fa34ec33e8f010f620dd207ec0a90196193c07e865d06ea4d642d980a906ca032c7558d330c0619a207ec0cb0152193c1b285371a6a19542fa8c59048a34dc22380fd2afa15a420080a90196193c2fa8c5901fa0d9429b84471a6a091469b86730f5e1edc67f83f703663284b5e826719ba09248508d328493032c05485910c9d06ce05480cb0c9e06cc05480cb0c9e17d462c80fd2afa15a412284ad1a6d03f6065836501f9091606580a90bea31641b282548367164469940cb83660d9429b80cb042e163a0d9c0cb107217fc1b282ce81970dd4a2f8371066e5694208836507fa60ac225886b0cbe0914abe85690c9210cc29b92b3049222d4065808b036611a43e78673039204840ee886d246a1db4412437180fa0cde1ba883906ca14dca2f83710ad20cdc35f926b12c248d49a5883507750cde039833686e30dc4b2c837486e320e4039833706ca14dc35f8835077649ac4b092352e020dc424394c1082a61741ba43658c4a02a4327836514ce0dd21b2c0a906ca1894327436586ca20e40548d330152191405483750cfe3a6cb148d3b19420bec7804603815255ea1b2c0a906ca180c2098f67014e18946998d3b0e9619a67448645938a3372301c6030c4b03e41ba460386ca02a46998d3b06ea512406780e5140633721b2c6610152587c33e8e930d3620bc1888581074a4edc1058c5881530dd40548027090603f410f836504460dd2054c37506ca120c05480fd043e088e53383a48153120c20880a9044517fe79383a486cb120c1ba821906ca14dc01186bf11b6027a1b2c21f0b1d0d264008cb71009032e1ba80cb1702087c69d80f9059f085c29b40cb9aae032c69d80230447086429b40cb9aae032c6358023040a14da065c3bb08e2032c1dd957d0ad203e429b8cb301560cec11192b319d5088e3a6865b088e072c23082a1044624d416787af06ca) (q (ReplayFast.packedGroup 6 0x119c0b3418b8b420f8c236818f031611f49a995e5082e095c12f8ef9063e10a43a0872d1bd1062e077846d031e0e3c0c584a4831f1cac077807d00e61b2c09e83e30d1e0c2c2368487091e119c06a82a1031612941a781b3114222fc0c784070cea062435441b38e9a22644b089932dbe204a0c7c46716f1062e039813d054203bc34784670e561d340b3c30b159225ccb0c83410a7103be1f080ef08fa121c0728e5704be48cc77c818f03160ac4015807d0fe237a2077d77b0a72005435486732a8a25cc484876d066a583409e82a1042a1d3449d80ef2a8d02be4af85a2811f15bc0d9848706661a3a025c3fb06b615bc19d807d011e1d3473d911d015e45843db836906c211ec85a8663106a4ebc454856f087a029c025887b126902be2b7874d087a1ebc4098969113a02bc0538c65009502be2b7833b0e9a023c7e480ab02cd023e2b7833b0d1a02bc3a78fc92c52012e243835b0ade0cec053808f03ba081c85a874d00960b34b24890922c225143db879908f6166caee85ac840f121c405856f087a0d6c19d80a700fa20d404784570e9a457c88e836922c25f043fb98050fd6102412f831b241228cc34387cf0b5a332c20841ad83ba121c1fd808f101615bc19d807d0e9a11041ad883508ae0dec0d68a43052a0a7412f831b0d0e119451985ad199602442088dcb10e106b6047856106b60dec0ee848707f6202c2b7833b228e06b439785ac83bb121c1fd808f101615bc19d835b0ec607741bd8561035a1cbc2d69140835b15bc19d90b508de029c14e81ad00820da4be0829f2ad2227c9d341dd8ec615bc3a6863b0676029c1ad8df903ba4ebc025912f2c92093cb1c91610d56456418687b70b6211ec2d584ed09e644ea0eec74d067644743b1844100fa42dc1b4916110265f043fb8969053e456414e88632ad21e1c03f891a811f202c23784870ade0cec3a684410d1a1ab4b6585a712aa5e6c1d895eb228a0a7c11887630e4216e41fd8715011e0a720b3d2a90d1d04b6220845700e621c4096935f10160cd443d876d146616b447c8ccb08f635dc208412d88961a34ae4896910960e4c243880b0626153205ec32f0411014e3e681670d1d00960298149074a23942388689004a07f2029c3a500a6198c0a4884f0bae02f43398445004a1d34c45936b017a213c95380a71136042e00b87e080a705244278717021603e44388149017a206c4278025088a194c3a6881714ea25843f0923527421f1c4448052821705242d0802506661f8472b936a804b05242eb83a5004a06644388675017e16843339229089a4a9c42780a7088a1d340cd889b060d02fe1028870804b05242eb847125661a243f09241004a03e42d083332e22213a012c0f90b421f840678635004a029c0cd8333109e112c19a86732e0229844b9829f247235a43a2834505e5009607c85a10fc20ccc42780db019e0cd432d84470396058c1d2819b0ce65c043b68a6112e625d4153886f247222cc57381dd1ad2495438b812d004a1d141b585d3040e042c1f28581017e3f52199c0ab0fb9088e32f9414841f153c2f1419b844602f441985fe817b0074111887100fa084441a866e803b088c1d2801d09be01f441a88ec803b137c3de93b7003a160405e401d89be0e9403e88350cde11fc34597410f7a1b0433381fd276e04bc40485891bae066c8cb8db7003a00142b3855506e902f61d28667276e02f454295e1041e0134c2d40bd874a199c9db858d017a0cca3dec34102c1137e9db83a50cbe137c2c08e9e8b5f0cfc3de42238f922ddc74a881d166e088c2d7481d8f9208445bb47dd85420cbc53747c9829216ba3e0c3a524524d5a3dec3e913d6095c12f89a9305237a439487528f633dbc27a912a8f5745343d4d12b09e644e2352c4130d4917ae2e185ea8f2b0cf419d8b3a8237046cb9a4793a06a3ff42fb90248f232fc41258bee8f1b092c7c14783a03a4094279902e8eff3fbc3becfdb09e63f923bccc850e571dcc03983f306521cac19d846f07f2227c2ae477387e61d423aec02308211d4677181bf02221a16a6780fc8cb319643424735a40213cc8de4385870a057a1f9c7350ea20ca49598d83004e10441f993e102f255f4a4a93b707a20ffc6b74419820e040479f43f3867a0cd4959873511561d443b8841907e6360c11f957d02021d7220cc33d25661cd43a8957d066a331c20c844112e648e4ae4859119bd1dc619a8bc28ebb3344673844712311d466428735a5661cac039833d066a117a395c33506762072162c83305891c9e47a8f3e8e4b1ff47934723808e134402c86ab07751c7e3f88362874f1fc403e406380c60e9c4ae47118906087c10c83a5062204f2264c34b087a132236cd08f22ea17dc8c541578086044c03581b702de055a2f4c6790cba1a642df98190bd21bb43fc87eb0952361c36c46c58d8a474a381c5af0416115a37bc21708b91b6626892511be612a223dc6d918ba11ec63c984518461d44b0f8ba30156072c33e981318a21b2c1fd88390936267c2438c4308c20d2c3a6893488f71d4436c8c5d107211ec36c8c5d07f61d4441c859b09360ca4243834508d21db461184450e9a28ca370c5b509ca146a36cc4830ea2086410f8ba306222cc2065c47501951b2e223844502791b1644b92128d7f2bccaaf46bb84322e8a35ccb9d015a) (ReplayFast.packedGroup 6 0xdac2be80ef04fe51b484185790ae251a4148832120024fdc52783c110790daeab38311031761eca1640efa01644e4030828b216a08942be827f03160e94c3d94091f8e0a4404b80ef2231062e330875d0c2a1fc4aaf4181a79e41f40c5804303020c44c484361a25645343d584fd0af645020c0d3cf1f8e16d40c0914083174f3ca164181a25600e429e80a7030242d436e84bb11ae211476d86ad0b9d0606145914d1c761e1c8a840efa1c201ac0379083230e44e49f38709111e225441f88dd02ca138a00ec1812ef603bc0c0818b069a206c4eb80d9043e00721a6d6b303010d2e0d58f7a83035dbc0778bd90696014c0c08217004906060c0834b81f2027a077c07d01de20ec1f4965908225dbc077881b0336087c3ed86f11386189a06cc0d90abd03be07c80ef042e5964bb7802482cf13cc0b343398ea24d9217ac5df2a250b8e17a86e705c50cbe9b28341245e1c0c2378e9b27290cb641a84568647153c02885e32ca1016e07c805b03d203e49db93e100b62ae20f9c0f9068a023a0cac217043e2fba05cc08b04cd00861918751002a4acc4858411068e0654b80808b010a2db405c802103e50c8e4768b2d26c90c7e8db91fb09e6473a18ec1cd040a0e0218dce9706020c340e38a5b07490c3696c97188617081404743098f0a4842183c4132ae90c067bd916f09ea45d2179c4f523ad0b5e8dd91d309ea3e5a169cc2f040a2f0a166c6a51411018e3838062859746a47c584f5238d0ace3d8913885631a4c6d942a5a16a0a3c7b042a38a0607e4150d2fd23f509ce38f860e84af3bb42818f0684ab3e4c27c91ce84a347ec8e784fb1f25093e3fe821284933e4c119d1b70a0247ea104cf93040f46dc27a91ce83f313fc8db41e7a18a5f1401f8f8083bb044c29641cd827a1d3c2604127824e04f2084c059039a0774a8d81a10362042410f807483bb343c0e6840523cd073602c92fd01023e4404080592a3656740e685790af61f443c084b2839b068402c841b2a363e6c10f841900ea124413241b3a406140c8f3418fa37e479c27f8f9a82e318ac316944682cf42640d5916e82c306c40d1908e81ff1f9407f40d38432014e029853b02c23b8c3b992b308fa116c06984a502ce5acc3e683c90c42232c91c89c1116e18e424e416780a6059c0c087cc82cf14e4029853b0ee605c2069c05302c2059c069813c82cf014c0b387cd03023b8a0c5c1612d663b8a0c0c689046505c6205818e82cf0e5c029853b02ce0f341e485a1094a027c771847f09420954a4a82d682cf1d34029853b0672116421b851d13b61f4c46488cb0c3e5a6c32988a1121248e4409816702e211f412482a1132622fc18486db069a1d9c3b587b882e3014c29d817104225f6c347417180a6027a0b3c0530a7610dc3a6845913b6232c91c8813119a212c19c851d3112059c0c082a502e21ed43d98927126624f40c5809f10361dba0c5c7990f2e5c342d6417183020a94206851d00a614ec0b3847d06721d3422c89db119a212cc448437119648e44098909119222bc91a87d30ca609cc30d818b0f721e7c50a83ad0a72058c09786a902e23a640fc868e8317014c29d83390d9e1b6c3ce810305990606029853b06721d3422c89db086e232c91c8813121223243e986530c3e5fac31288bf059600dc1a682d282cf0ce43a6845913b623344259889086e232c91c881312121f4c30f861d1192207c12482a1132600dc45f86db069a08f444089250ece1ce2029c07d106a014c19481dd08fa14e40b38181027a0a8400a86890d525dd433989c683030d14029416780a60ca40ee847d0d1e157433b818080a70d0402983c70a72077423e81670d1e58644b992350316129491785530365062e0c587cd03ba11f423083cb1b621684039813c82cf014c1e3853903161f340ee847d08c211c4249922f0866112c2528335027a0a8c30f80bc80a714e4029868f08e248bc23884a50882062c3e6834b03ba11f41fd849308960cd409e8e6513be186c05e40538a72062c3e681dd08fa19dc029961912f221f44bb88a7081a07b423080d50aba0cb41d181f480a7079c25281ed03ba11f4029807302ce04f2029c1e7094a14e433b81ed03161f340ee847d0b42014c2209545039a11844b9897512f2210c459887d07520c046dd41e783ce10740f6853903161f340ee847d08c20fc424d961912ea48d445981b300e6168402983a904a208fca7c87f7052906ce209841d027a1b2c0d941e783da4dac0f681dd08fa01cc942813d02ce12920eec18b0f9a0be42378487040e07744b0896d10ee22bc57d84a506964acc185868f08c6231414f81e70a7208242d083cb00a60acc6dd41e7840e062c3e68afb094a0d2c959830b03ba25b43478463118a0a7c4b082f9090e11bc41a812f09361aa41e381e68413081c0c587cd15f612941a592b3061607744b6868f08c6231414f8961246a21dc17c848708de19dc9a5882310421aa43b187c70646549c067842903ea022c282420788821b2c48184a483bb077409e807325664daa0eec74d2b92204c40b84c50f5e186c13982f9090e53940c587cd25661a3c23184a506960be4243874d0c7611bc9b5807d06760ff441a84930df214e420b8ddf0d5205c49a583af12f2094443e963f0639063e00a86a88317062c077891682cf0a84197874d0d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba087c1a1041601f4097883b009203f437b84570d1a60bc4b4884b0726202c155807d025e20ec237804901fa11340e880b718ea4a2207ec32f11ca1a3205bc049130102861a58f5c8093563c07c835500fa122c1a283a900921d741bd80a10b5a02da050c6850eba4a04002844d03a202445238173244a0e340a186ad111a28ec6cb8f470142364c2188819278d02de1a280490d0a4a0407c83a9090e0be4002844d016e0e34356888d0b7240a47c696b5036e1a9a05bc049068a03f408792a92832528c05b81372b7e00aa087c6ad111a16e484f40fd890e01243ae837b01f20d141d481f306aa0ca400281f101fa043c05392a907361ab444685b911e245f413b839d21fd03f61a28685090e4a0442f8861246a48e4aa282bb064d012607c8345075205240f9400581f201fc02480050eba009407e83551532296c9ce807107c103f6002875d01f226040cc83fb000a1d7452d8024800b0124226800501fa579410581f2833b237c67e40fd81fa033c002804900fe03e41e683a510e2260491481498292121a07ec005009201fc07c80fd079a0e9443892291302121c1d4814980fa20d410a40fd800a01244c0835507c1005e3328e04800b012434080fd0cce48a42948149000a332c040884f002e165c9dd40178a524aa433386810ac2156c018874d16d6152c103400581fa052495480b7089a2454a519229009201fc002819d109e005c13285610ab616c42bd874d0411005e07e92a9016e528c2268915000a03e425380172711099622689152552199c024807f01f218fc2e38b29141a342c27583a706c5067603f808114b613942d88aed06c503f622680f901fa0e94040819d04ca0f8cb43862d15ba4f34582968284cb067402480fd074a020403e84e500fe0f9c21780f9160a09921f3c049074a01f470c8a5a84cb0e9422680f903a212a49138a89091218c47039314833b012407e83a501f2121c1aa82f914b622941f040fd833a1a04024807f089a03e40e892810e5601cc07e817300fa16e444686ad229e0ea41aa848b244a071c0a18a3b0a6209940f487d10c5a18c40508f7f278d099647a809d1bda364caa0419d809201fc22680f9033a4a043958073111a1ab413285ad0f5a121c1d480fb05f2128c81493891fd50996c1896e50dc613540a18f3c833b012403e807f01f20e9404098312dca1b8c0ce84d5279a0144544419d8b7e26520a4d2a9016e113448a807f106d012603f956707ce0524ae083cd009212240dc875d0cc24c7cae086912ace04dcb1b818120fa11340e88591301a5a24018819c80930f9c0a4807f0eba198498f95c1079a1de4348907d2ace01240c08551250258dc22681d1038e28ec1c6809d301a00c415892d91b26122c13243e7a73216d404043e380fe10ba1f0c0f1036a40521e6c75d07c64fd21e5c08301ea1e4a1d7c45d011e012a10ac3350e06082c33b876d042a213a1d4c48701aa023a1c6d2a92946245405b8113271a00ac0c3875c85f71ba4708426985f64eda065c44f01960f74406826883071bc4188838d0b22060a1c6c0271a8a1bc495983af071a352433983a8875f0ebc378831117e20fcc0138d452afa347c33f8a730b6a34f46b4844712c248d49a58d4908fe182404685a72bd6230439084b104250ebe378867f075e29cc3a58d3c875f009c208838d1a9219cc37892b3075333841888bf11a921bc422390a10b2234f21c7cb710de20e3c533821717e10e3e5b88d3d25663384378874b042e2fc43308999139a35240538e88871b1bc4a1d847f0de219fc0e9944927c216042ba882f10621264158437b95ee05ee1c6818901c205ec2df97fb306a4f1432e84a70ae200c49fb81d7005608ac6f9927a81c30e341f38dc9132e022c0c4859101c21a040d08397280a17c43f2952702e2557c1bd8acf111209c413f82d1131620e440185790af604640af92f706b614cc20f87430d5a0ae41c790b5075203bc44388bb07a644621d4d11b075244b21d6c24b0747167c350438f87460e3a1d4d4fd1db50e8e07a878920650e3e07a902e823304646c18060871b13bc48f846d07ce124c20a8a3886f709dc2f84375a376474c27991fe84af095c6c6434f87ca20e422487c3069e2434403828507190dae2c0857b00c9017601b805c8473009c1d240ab814e02ac954805283171a3400e87be830b202c00e87de829b464c8b984f322ed03be369823880cf1984c06806180ce0184330867b0d3220e418840618cc219ec07780610d2d03be1b080473121019e28c912b029a44e4278914101de0ae40c0829104fe0a2c88c90e1216a1c24033803f0dba4cac440924d265a53cc9f384e321060e5c2f9857d03fe06620c0d6370309053628c806f030205340779372830301bca3483a5281207fc049972d052209fcc0e8d4d082a104c9e6860d07790186030806f03020534b96887280c34534805867b1cee07443d591390a2e016437d80610316178c2b98b2e8317011c26886ed22a6235485a8059209619a435885c308221d741d281ff0126288c0368db921064384440816b290d0606330867b1cee07442b8872300de191c96b8181031619840e8875d285a4b6428881c283034554895900b0afa5024a3690830eba3ee40de81ef223211ec1d0824b189e23fc18840ef8302402c89586611cee074414590b5007e) (q (ReplayFast.packedGroup 6 0x2fc00b83a5021600140c083a5105a0cac9af8411043e269a085ca5b1eb903f62bc8de4817f0014330931f000a16d400b80be81b30c4c6f240bf800a0cfc22982ab0cc248a40f48e0f2b0e02fc3fe8521011e08d42bc8df8817f001433081d12b0e19ec3fe82b10ae2023a057c0050302091200bc0050302114c0e8867b002e0f1c55e833f017e62440498321003601bc3bd8a010626036430c80af01a605743d092570b8215cc15840d9851652dcbb040bf8a12001200bc00506560604229882d0cc22af405f80d92e6a01ac0898093303a5a446c485b509ca005c37295852a2e5d8206cc005017e2af40c08a5512be02ba05fc005157a060433080bf155a4c7a069ce03167102fe002882d065606040cc841105560cfc5078abd08a6198405f828705222384bb080c101a6508c51386e9079638ecc4840d3800a0c84c069890817f001455e818126be0cac19f80bf0a12624205fc005082220b40c081990db219ec229866103a22b2c1908a01144e1dd43bd83a50626019ca1185f5014e5d842928573051615fc4d38a83075502de10f820b1896318c6e58c3c815f001422995a281570cfc14d40a1a5b2515a04fc61503d6104459f84f50a0d023e28f82ce80fb296c050407390e6001202dc05309da0b3a029cd890009012e3f98698809360340024021844a1b6c4d89504803b49b4007948280230044007804111d5005647580411bea031a002c02101a6016c0028025074a066c00a88710cee007402981d111be1c5ca5a8961246a5514085401d80b602fa002c021068201f400e808f000a01242458487040a534408840498042034c1a0807d003a023c00283fd00e61cac024834d06f6027caf289af0fd61fc40e380910dea6124055804b0f550126024802107fa35ac069835b068201f400e808f0a52076400280730e56071c0e18091011600c445a80af04fe293c48940af9006494471087ab00f6379cb778af30729012601080d3068201f400e808f000a0ff4039872b0fd61fc40e381c3008622d404885ad0dea08c4b85846f252e105c02480ab00971564102804a8157445c1b4914880931eac9669140803b001401083fd00e61cac02980490eba02dc2d287e7003a0214506401d8042014c44f846f01f2034c1ad86ad111a0ebc842911d0ad207bc1ce83a1201e43947519208800b00841fe80730e56034c1a0801d0d5a22340478053009200147b88911036e190a047c02100e62234356872b01a6072c0ec8585040203247e4848708063a24048820510521db40c584c90ad50076057802101a60d6c06c8053011e02ac10283730822034c21f802100e60d04088801d116a196c199840f077e297c2c540ab86e61044069843f00420d0410280ab003a4acc45a87df07aa103c32d8a5e8157008424380730e56034c405856f009611bc0558a6f0e9a06b47e2829f0a9223e42ac92cd0f51023e069835b00420364029807d0682023c24780fd021e081401080730e56034c1ad856f009611ec055964d035a1edc7e6410f887e0d040f6945f2566061420883d50dae196c10d40fd80a60084039810f0222517c07e8410822301cc088408f81a60d6c01080d900a60ff4039808f250e124c23782c1021e04462b780ab0fb9043e102805281fb034c00e8333023d023e01080d306b60d0405780d900a6023c24383fd0e5601f40e4811302be013c02880fd0e421cbc3fb8729021e0074a2f84112e320b5c3db86c904421c2a087c02100e60c2a07ec48705f201cc1fe8299042616c416792af069a0c2a047c02100e6081404588b5011d02be01080d306b602bc06cc44d25020e32057c0d306b616b42cd872f012238e49508db503b9027e01085ad0b3601cc069835b13950086057802108be4acc19c4021867208b404f80fd05f20074a4a868b015e03640e980d306b6016c3378111086a01f41ff810f12e6251421c93e102f204ac0108763151e20c43d2860905b6022c15440218b5a02bc06c80d306b6016c3378111086a1dcc1d8879b0cda1c845b68021052504ae1ff864f0e5e1e9416d40fd85f20074a4a80fc821f48e4a5a95c90de218e433640fd815e036402d866f07fe35bc057805b0c1219ba069c0af00b601f406980fd0cde0ce40a0883a81fb034c02d80fd021e2bec3f0410f81fa016c095884f01a60ccc02980f902a6043c06a8473042904ae02d80fd074a009400a88e481fb034c039868500a6081407e83330ade04ac4b092550f5e282a095c0d300e61a14029820501fa0ccc2b7801d0b1601f4a2f8411246a4d2c41a83be81fb0fbc243976902aa202a069c0af00b6189c31a80730c9a034c029890f06661512069c0af0c4e016c31a80730662193402492810c5225a444e80d306b211bc1fe889e81a701cc32684452c5231940558636815f016c03e8483107613bc40d819b0eba034a02dc21700a6016c05b820b042e014c02d80f900fa02bc208868701fa0cb2087c049245d03f607c979f1b9611ec494868280b7085c029821f06720364229805b013d02be00a81a126d607440ec812f0416068403e883b00920014057856f02a60cec37b83af0d5a03f4343846d0fca0f946be847b2c9a04ac3db904f1eea010c73140fd841629dc46f847a815f01f4097883b0092082c0e881a101fa1bdc08786672d2203049af819d025a1d144b882f1009e) (ReplayFast.packedGroup 6 0x69c1ab8add067e19642d683a3049646ac894878901ea46bc2c6901a821b0d5c0d38103033a101c0278213028206dc19c87eb021a009c19581850c2201bc0b881bd021636541a08245064e0684964828115ba39f432c83a3080a092c86291e31fd245b48798d91212d0436013819d0206069c203804f042606dc0b8818508f20ddc318810b0d5a0b6431982e908621baca11827105d60a0c1a0824509020c841958add021a0d82027c19d021605043568341048a040c31981a706560d5c36f87f10eae0ce49e0873f02fa06240f3804f05d60e141818a3a83cf05043f8833902fa040c0db832b030a06749e081a70c620c9c1ab81e72a82057c08586df0eae1af4a5b86ad0d6657a419f8f3883cf05043f88339020606dc0ce81a106b6069c203810b0c925b940a086df0eae1af4a5b87fd0e421ab415c87450b5a1acc0f390c522f2268411b8f39110e0ca445d879d07ae5e044a24103828208a43fb83790282069c11487eb0dce040c12783ff2de2067408582fb06ae0684122974f0d5a508c0d3865905720d6c05586b30b5a0d4486282ed1f5a09dc11b888711760e44204824b04321a6a1c8d16d236243cc1cf83d286f308a43738103049e0ffc0e196f11b9206740858633008a0de451d824506825d3c3568d950c060bac181d7c7090108a608183ff033a042c11483908207093c1ff96f1033a042c0d382fb030a0504195874506ae091481683030dbe52dc3f887570c1e1af428986b3051e0d4408191e3241a1e2c8a941038cb2274c5cc848508123f6c08189e2881319643c8824b0b3d0c0e0d3819d021640b412783ff03860bec1818803283a0fc2181c24f07fe070c0ce810b034e0bec28d860d10060054181424f833a042c0d3824f2b3a60c40e487fd0281093e0e4824f0281101e02892dc880747f427991d087e30fc48d4919f09ee46d21f8c3f1238e13cc8ee43f189e213f48e642698eaa16fc0db8314800b09a40024119823200121a7c34f00090fbe305800480cf019c002406180c20012158c2b1000902e605c800487cf17a400243e58d6200121f1d5c100090f86351800487bb19c400243d58d7e00121e6c71100090f163928004877f1c8c0024315862a00121ddc66900090edea4d8004875f527400243ab95620012111c22300090ea62ff8004874f25fc00243a1954e00121cdc5ef00090e4e1e28004871b0eec002437da55600121bdd4910009077e0ef800486e74de400243598aca00121abd373000906360c6800486ab130c002434d86fa00120ffc1ff00090d06a1d80048673262c00243339b460012198c35700090cbe4458004865b3a7c002432b93660012193c98f0009099e133800486230c44002431391d20012185c9dd00090b6e2db8004859f23dc00241e183c20012162c76100090b064dc800485772b1c00242ab94020012154ca9d00090a7e6e08004853b2a1c002429b94b20012149ce37000909f65698004847708ec00242658a7e0012131d81900090986ab18004848b4e6400242359e4e0012118d7d1000908b6b1b800484373d9c0024215a0fa0012103d55f00090806626800483e7555c00241f1abe600120f6d587000907aeaf6800483bb514400241d9a80e00120d6d42d0009069e9e28004833b4c7c002418ba5a600120c2c6790009060633d800482e71974002416f8cfa00120aec67f000905562da800482a716cc0024149906600120a1c8390009050634e8004826f1a64002412d8d2e0012095c6950009047e3498004823b1a44002410f8cc20012085c65f000902fe00285290cf6197c263880e816b164400240af88d2119461783dd1895027e2b6800480fb06bc7c9405b876e0012025c2170399005e2b893fe802b1b7c373880280130014439801704c6097c0048015009601f43f486bd144e114c060805b04e225f203ec00508a619840e888090cfa047458e405b800a060406083a504c208d4416825f0332098c229866100fa09bc13e87ef0fe65d8402d9585027e17aa025c005105a005c12f81810012066400a845300e603041d2804b2ec209bc138807c8097001439e8907144e1d5a004c015002e098c130833f157a114c15587d7015e002405a804b24fa338c3a9942e8097001455e801704c200540578009016a097c0c08453105a1984060809f00965d8413797dd000a060406080bb80fa0e92025c0050c7a19e433081d10e7a509408786012b0a1cb4047400984c60cfc4b88dad1262001400486790cc2012c14e40b78c1a023a05ac0050cf20604229866103a2191c5b5895f046a6072057c0050cf2098419f8abd0302114c33081d104fe09c404988e12ec205bc06085c7284a5614055c6e10009005600a8073000a19e400b826104be0604229882d0cc208d42e397dd0c25027e55a8004802b0014055882d002e097c0c0819904c20cfc22982ab0cc2005491483a5034e02bc05a872f013d02d6002808f301a01ea00ac0ab002e0984229827f04e2200c47097610dce02d406087570d7a00543e5409fa4da027a057ce0f1c565aaa055c005105a005c12f8181058a4d7c229826f11c203041d280b70821005e05780bf002e01f400284530cc207a405d810b030219e434c8017017e02bc54c832b105a4b149c68c050fe202aa088c74b18b5043e002866103a23a1a085d229000a20b419581810332))) (q (ReplayFast.packedGroup 6 0x23c39d8dcc81b3365435683a526ae148c15d830d0e761c14047402180aa12a40a486ad1b2a5524aa5811d023e02ec089803103a64acc18693a9011e019436f87f10fee10443ab82d70e621cf439d82b107a21724016824102960e94180821d036a13647b180211f3102ee0e380ba80ab55246ca86ad028605243a280310ffa0a9408e811f031a023c2bd8055055e07ec14b82df05d20bac16c837f0c7609bc06c83e901450a5e3fe82a5023a36540c6808f0af600c40a1811f0d5a015415781fb056e01ec15a89cd05ca0a5a15bc571023e04740a1803109d62dac57a82b587fe4d5a157c1b9061a148c1d240558e8a0704b8c830d03a6075c0e8863b26ae28ec6e98054831b1ff415287f90fe636546ed89e12a961ba42e5818d03821d5ca1197190e620ad48e6920120d247fc8fe90c70e021e7c11286db055d0ad615684fb23aa41848e9833721850ab67ca8f971f323d8c1568f50855f0db43dc42ad8dfe0894369836d1c690a96109824f2b3904361f894b706e500ee0868045008643148f2906523521e7c2e8803a850347948f190fd0e0e0082138c18502e60ab20dec2cb037a3e0c2788f86849f05cc0ce4239849e012c11c8380841b0e0410681248223087c105811084d31d2c1d1426582161332123c18103e506f616584f909fe467a0c9c28d051e03be077918282331cd40c9905d21ea0464860419389e6431c834910502330d9c6b640ef89e645ba053d8930479029604e8091011602d41ac84cf1c5606dc0de409d804e02d4014406386ba08441028bf68053027403f806301720ffc0488085011606140c981bf048e00c4077857909d215c42bd8b6b0056075c05292d927ee191c05381c3100616ec09087af02321d14061859b0cb20e8c32880290bb103be04e80630172091c0c981bf0572024403f83ff0116068432c83a3049645ac8d082650386064484a815f06b608fc85f80ef1102221c92688bb12720f5c878848504ee1eaa132c06323420ffc8b580910062027405c859b02f6022c0d081b703be416c8d2826504d2121410c87ab173609dc1cf90f084d32e740ed844711810996108820529ba2f7c85f839f04e243c2123c09d00c6064c0df807f0172024408f82470cb20e8c12591a6848f15e42bd80c32382471481180f50f0203ac89b920b1ba63f8203fc091011601fc13441df830a28ec30381d583ae0bda0c9c0b906221ab404880b907fe05ec064819303ae14c4be383471b061eac2bc857b09d24abc15a96132f0e109420b842d0dde047c9fb8803048e38820c9c18501920244042808b147600ac0e181d50b8e064409d8571056219641d1824b1fc21ab45ae824f241502e61ff812f030a0b3c0a181eb068a121c103880504ee042c05c857b0af218343568193063a444481c83052431064e06486ad03be2d740c9876d049e40ec0f790aa849f08140e641df9f523fcc18287811f790466015815f056a14ca07ed10523fa0c1481740b98122517c1a286ad063a0c7a03fc091010a06142df83b7036e08ac01893d503ae1c641c64063851e02440f5806300fe009c05a81190746092c32c82010fee099203fc07f00c60a3c0f5827f0516027404880b901fa02a413281df0cb212e48e981a10ba2430c8309543036e093a0efc27f05220a3c042808b021e0f8c3f387f1005618540db81ad244e026c352407f851e09fc148809d00fe03f48ba40a98fda1fdc0ef407f80c61cb439482c9051e07ac148828b013a02448ba8027016a046403f80a908560e34061c3ad0cb102a63568d83019204f47e1911d0a82167a03fc2b90d5a032415f4063851e09fc148828b013a01fc0d080630fda1fdc1ea81df036e15ec8b980a9054a401482490db226a0d9c02fc05f282502a607a902280c70a3c04e8063234644cc2bd80f52041018e04e828f00c602a48d3857b204603d489b40a9830a0a3c3a2863b013a024404287f1002e0ac4045807f0e42166c05488e311de07ac01380b50d5a06fc1d18547014e0f642bd919e80c71cb439482c904fe0a44145809d0122021404585f30502047c3f880c322e245ac8768e8d0f3e018c186908a85030a3c0f582910e5a027440086012dce0a041578d83226d0a062bc8581224e03d480c40c3859206142f9811f0fe2005c5b5802b03ae0ac42e280c3056a15e485f90f10002469204ec027064e013c1bd81a706ae027412283a284c7050c402424f94da426a11bc5ad23c108a6830905d09e641a20f3c36919ed0356279920281a30cfc5b1409d812214d402c804f06ae1014068828f0516035412581e7060e0bc4ae39827013a0bbc225865883cf02441ab804f0a6a016406482b681ab14d406a8fd905e20bf206ad12906a203d480d40d1812214d402c804f056e02440f3853500b208dc0138357009e08a4068804f012210143a591ac81a314d406482b901221014125847b204e034406a824f21fa1bf412d888f11063b6c86282832715093e8ef82770f1e450211bc091080a4772114c58d07e1079e048853500b2013c1ab818503ce14d40278357304e0ada0f3c5350a6216541a882b6837b098c13285bf030a273c56e822b00620c3c0c64189861e08aa0b8c5bf076d04368f191ff09fa46ea081d17922de13fc7bd404f834e040c0ce8407009e084c0db802702161ab4122810d06560614308819d0216) (q (ReplayFast.packedGroup 6 0x54c2bc9031074a2354902875d21924f9444788830066248407482b901923fc20c6c50323be3c347858185031a05cc2df88d0831b08bc7f8857b01d240c20bdc721046505666cf83a482970aacc3d41458e6a475209dc153099d04860408f98823306c40d590612912426a08bc0b50a31041e8f38f9b09f2475a077d14d09fa44aa073c10701ce03ba086d1570612482a083c0e7243903be910878922c5039e07387810f1e4592073d21f0f0a4572071c07301c6039c27d902f05fe47f2073cf4505fe3e52071d1d105fe4092070c4cd14fe13440e084a907ce0fa46eb40db9f36480c28091be81b30ac409b40afa37e0bcc7cd40a198161f3c5f2409d8702080c0e64095955a5cb4009839a80e745347b784fb2271017618b932880ab360c1a387aa807703bc8ba40298af64b649b4402180f215ec0504015a136426427990a280030004010811d002a015401481d328ca15d4158946501b60ffc04581c3022e1f62014c00116fa008401d801500aa1ab40df811f023a55246ca81430292017403183a3005210443f485070496196404a87fd0fee52dc147814500e6179c04591cb010604ec3e78429241e1db405d40958d5a06fc1d1824b0cb209ac2798ed707fe50940e185df100501ce0a186ad00aa06fc0008b7d007600541d18029082236540a4954900ba1fa428384b703421ff43fb828b0db21b14aa18d9a8053050c3568055037e00045be8021007600541d1814900c601740d0811f023a16b43a280310c2a3864bab95a900521f1c3f887eb038618f432c80ef0086092c3288395089e027437596a9012a01cc5f3846b015d02561d1824b0322018c5be85ad1b2a1ab43a2809508522adc3c1876301ea1e6204ac35b0c2a2df42d6874527525c2455b82c124ea0ca404a409d86b65d5c32086150f8e2df42d686ad0e8a00c43ab94230e7e1cec16080e31d4649d42ee832900e602563ce879903ca1db487a931b213101ce4a18945246a23bc592882080bb015400a83eb000201743f8827f0781017602a817b08221ab40df81490286018c3398d950002008408e803b00e600541f581c30242047c5be85ad2a921d140428243275203642ba814b01ce3a9c15880950b7617242ef88030f8e017414187ab013a02ea02ec06301c225dc4258975109225cc91c86730efe17f42fc805d0eda100c8dc405d8b5a02ec0eb87ab0f3a05b413b84f321ea017486040e18ce65c049d08a15185d03661d1873b239616643ab96650a4a19642de824b0ca2175475a94f080e70b04c1389eb0a624ea42cc4055802a00ec010811f023a0004aa48d950d5a050c0a483a500aa036403983e90486161c39d87570dbe4d5c4e6972d0036186206cc1430c2a38640c887f126ae18644e6407382921ab46ca95490002008401d8015074a015408f814308221fa49ab89cd05820b941e54055823a07f4a328413083e11dc034989106d637c43f4940908220a3436c81611b3d005601d80011b2a052403580150376024c1f480131bae5cd495993a900c90056000806b0afa00ec010811d16fa16b4aa486ad028605243a28055082200541d2972d012601cc0098dd7062e5184c1981d30aea0ac42e485ed0fee1dfc06c832901c21b0c081c217043e2f0a070c21f2c95036608087aa802b0154000803b00420474aa48d95029203640bc92530fd200543ab873b01160f4206cc055000215f4010811d2a921d1406c86df0fee0a3c0a287570c761cf41ed82b081b30524000802100aa15f408f8b7d2a92365435680d90fd2284440186450ace40b206cc1430d5a06fc0a484110b5a1d14121809d01b230bc10c8b9681b30844169409d93ce018a02ac0010076008408f811d028601542be83e701c205f45be809d0d5a06fcb7881a100d63654018808b03be00543ab873b058210a496480d9051e0a0c08c819281b30f9c35684ab205a19646e1833501770cf41694055800215f41f3806b00763654356814302925cb40498073008a015425580bb205a09fc40193ad2e164acc9ab40bb800201acb968093008a1ab40a481431b2a00ec0398055119e004c6c28a490fe252dc2098065077a5cd202ac33f275201949ab403b8042047c08e800116fa365435687450062135c2bd806f01ee15c404e8b6b15ea00b4a0e830d03a6109c210863b2e6a0a3413b83bc805b04740a181fb26ad008600085ad1b2a008407b804f074a00b430687f322f206ac84e402d800200840378d9501ee013c0499409074a16b45be802d00761fe48bc81b120c900b62d68001004201bc6ca80f7009e024c02290c5005a1b7c3fe87f704fe1d5c398828122f100860008b7d021900062d686ad00aa12a4aa5800104261b7c3f887f7296e1d5c39884a92a9606f41278103064e084c0c0819d1d22043c0278af302b24c4c0ad802d048235fc86282790501000608f811d00aa12a4aa585ad0d5a050c0a48745006202ec0b1802101b206fc03183a30002033c2bd8071011e1c840c6810706521e744a1894510ee48e46dd8e9b03af23f461741078af60acc08381010e4d06362bd81bf074612a406e833f04560acc32c824b020e3e0a0a5c63b067e37aa000c6ad0952552c06c81bf074636543a2814b283a01e4b8c830d0be6265c0eb863b1b1a26ac09182df06360cfc32c902d295a09e41258e471d963b1c0008e2e8297) (ReplayFast.packedGroup 6 0x23c3d5805b004a0a3401d80ef01ff06c411440ef8f56023c02d828d007600942be988b0356428c0b3811881a3417c27990708153124409b40a58216061409640a1afce5022048c90d08da0f7c13c80fe80470244050859b0046069407740a18122019e03381532281019e1ff9141014a02840428047126e0eec32083bf099e170431e862d11aa060403380230152166403d81ed052a4eb4413871a8153021446a8047099e0eec2e18429052a0ee403d40a5814202140238937077619041df84cf0bb6019c20880232682020a050c0230f5615e403380230f5603dc6ca8b2e80cf008c04280a507ca135c3d54023810a016c1ff8023082202d405296f10a32135c0b880670cb202a46e14023822e0244011808500b644ac05080b501a2030a050c5f3004602140508dc30fee455a050d76f00b6455c3fb85ed03061fc40a4915504320282068c34d0fee17b2042c1b700f501f62f1930480f702440c3810d0062021426b806f014a1d7403d80f724da0f0c35b86ab030202d4a38814907fe200c0e180431b5e0bd406887c502e601f416240d1822a016c09c8389070e048c14a80d1068e12040bb82e105c5021608680850fe2021408687fd04fe02d428c8001030e016c30a83c108221d7436c8507018607fc1458d9b02921fdc13480630d8a48241b487cf19ee08645e84085810a18543ae81c4810b043405a80010302061c04284112b52016418f813580b609a41168134810b043404287f30385021605a8031008606fc0428188837f02d4011818700b6043400081be838b016c0c380b5021a000401883ff0386022c0428189037f09a418f41898302133c0c484d0830f02d4a32815d03fa104c0c3810f037e5a1a0c3d46506a20244086805b02ba4b940fe8001004e10440c38347050626920c3c10d00020ffc0e1946500d2057497281fd2ede016c1618d83030e4abc7288082830f016c6c185f3030e1fc4a348082830f0ffc02d829511aa29ec02a83c3100504360868e57028205540a081530282061c08681c5030207cc02c81c901ee0f0c38e828d100907261f1805b01aa07520e2c18100b60f8c28c81f3033904360f681870116024402d83e30c5a05cc085805903920f0c0e281d52ede4f843ac8a27260e0ffc36a870d051e04320eac0c3233d07260a08187010a0724979850a8393475c0e2c10b012205cc02c862b030e016c20883e3038a141c27980c304d607f4a32872d051e0a2c2098351010636046c141c580b60244085817300b20f8c0e2976f03390716048810b02e601640c3805b07c60354386828f021a4f840cec0c3237d0436085810c830f029410384d7161104363f493df2a92043202dc05b0489057e35680c9063a3faa089c10b0259016e0aa805a816f1054bac405b816e02d402d40b783d60a3c05b405b816e060402d857b02860984078c0590389016e05b805b0eba07ac07883f902be044c1e1826282bf060405b826100b1044e3c180eb0efd03c61a280c881730c747f840b783d6016c3ae80b7016a02e40248155075618c4319817304260d8c24884e70392071c0898051116a057c0cf8df708a902e605a80b702860ff413188070392071c715941d011d02de05b80b902860e8405740b9848a14541fe80b501e102de05b850f048902de387805b2e32169202dc05b03d6050c103828f02160e841d395a10d5a08e404f405b80b6050ca2f8245016a02dc1fc88071b3202e205bc0a509ae06140b985bf0402513c3aa81b71bb1016e1fe81c7039202d402d83a104c64c1405b405b838e061c02d818502e616fc0ea885680b718c402d819c83ff05cc02480b5127d012e356804b1fe107e6236923083c754241b281e283cb043c08141df83fe010c2be989128c9075e08792d4839b042c09b41c5a3ae035606a91be837b05c43aa857d011d069605a824f00b1031e58080c7035903662b881530026003ca5584ed01b21aac35a80b108561d6a0acc3a5036205620cdc20b042e123207dcd8d1e0e140475b40a18142303a04fc0fb0336027c27c91de813f027c07d82552391066e04f80fb04aa3e3207dc09f04a2027c07d82088327054c1d240fbaa123e4c07d8ff0820b07cc132813681e30d9425440bf86460d9204fc09f017e12c412440bf9f2604140c08137013e041438780f1096202fc78587fd0062461418681b50a6d0416078811f241503c607885ad1f1903c604f84ff23bd02fe08581532bc1027e7858033020a03c4085818102a614a404f83ef009a08d48fd86e30e1e59446bd84d329c2378c4f78e912e3210441e280bf0ec61ddc0d281c50fe200940cd83c11cfe1e5c2ee8673128e208a078c03301e2041678e8ec10dc60962078c033032603c40de8f0b032223542bd857900f635c400e817b020906f6785857106aa0a82078c1930af63e4c078901e8377071c3fa87fd07a9064e0c98f9303f246b20c9cf9300663c2c0c981bb06aa4bf415191e8832700cc0c981bb803a47ea082d0d320724864888921b20de04149278db8832718bc0198f0b23f64bf41b282e6806700cc7c94191813206042b885e0831b054c2b8941d06aa4c140e0417b830215c42f1407d8ae20362019c17b0066140c7858f0d23be06342b8815306aa4c1403e418d9e1a3c2c0c0857102a635c42f1807d80fa41aa019c50323be063403d91070af6)))) (q (q (ReplayFast.packedGroup 6 0x95c109807907ea0ffc04183a5012a546c982959d013e16b410993af030a43147f48d4b058e18140eb8068812b05cc01894e0810700b40524079805a0c9a034c12700bf02047a740438846024a016c02d0086507400d4043808600d401687ff02a60ffc06d86ed01c1010e01a802d0ffe0ffc0a9857907ea0a34138902d01cd00b62bc857b09d6054c1fa83ff07f61fcc3fc811f000200c402f8043051a02540588dcf0059010e021809e80bf281430b4043830a15c45b58153074a15e42bd84eb0a46373c0e0946502b62bd4106403587fe0a443fe8235012e0e92017c1cd0749006e02f800f806a0504017800f21520684034828d0036010c2bc81a320e241443c490748087068c06890628037010ca048aad0036000c138944280d3068401a8141005e003c854806900862ab40d5814c80d301a48544035801e42a401a805f052201a60d581f680bf0504007807b032500d600780850752003c0428291051e010cc4890a90356449407a9016805f00bc2d691e6805f003c0238153003b091c267400f801e041c0c7801d03663e6a00ec01d030a0aa4095810b25f9007611a801c801f003c06d8f9b240600bc0a9920309f6475c78b803103221ffa017cf9b09f6475c78b80310af61c640a9818d206e017c276400f801e135c057802f15765c8c02896510eaa104403487f5242d00be00784d7015e54248548035082201a490b87ed311e485401790d1050a628a017cf9b1fea00bcaa1839d0aee628a01ac6e3030a0412012c05b0049003e01a800f23ae4bcc0a9809700f100d67cd91d70af640dc01a926d02a6017e1f18cf901d23fd201ad0a9010615ec81b8f17030a025c01a87fb0fda463490b93d505a22bcc053910f00be0d6c1a440a78af6030201ac57b242a029c90b988f006a443c060c27901e500d67cd91bf006a15ec2b140a78f8e200404dc3ff0325025e0408f9a8107054ca41407983760e92034c5f7215100fe00980410735002e005800305220a3c0ee400b80060a2c147805d0822002c01f83a526ae020c3ca8e7f08a60304470403f8016000c1d287f10469002e02e800304fe0a2c148800b078201a43f887ed237e43448c691d7221e485401f85cc80d30e5c1e0909b2132423c83c907f0fda00fc9f38855214d002e208800304fe0a2c148828f0332002c84d9099210641e483f84f109b200fc36e909d00d2223c441828929ee3b6c8528fb105721584c3d4069a972073c17c8aa4801710444d3800b216a446489c912b21c21b741e7803f014d015e0e8855b043606b4228820f0aad00a603c8028807b036c000809f011e15e4293808f0af2036c000809f2ce2047c07d80310a0200f41d281af035241a401090a2807b023c2bd80db0002027c0c0803d03f604d201ec08f030203ec2b882b10af2000404f96710a0200f4290860500f206e44c494aa807b460c25481b5074a071c302941d131a200a01dc0811f2100e604783630a9e000404f85750ae61e043d340378f461bb432385e104a500ae7848d8f09f63b6200acf071dae13ec6c6400d8006091c0c9813b008e014418b8a88801705a40b5833d1895000e0058003001a00540128795074a39fc2d787c0802b000c00a83f0801b002c047800307e2003400ac75d011e03d408087830efe054c1a8400d804a1e541b88e7f1cae1f02005c00b011e068407f803b0452068c00a806b0126004c25e80ff07d200ea005c08f00060214a04806901ea1e0a003c16f026d000e1f887ab011e03bc208828d0076001c141808f010a5024036857d051a00ec005800d000624e453184f321f1003684d84f32131000e4478883011e0a3401d857d00160214a0480690f0601b400c8043001a1df456b831f005613cc87a90c1006e000c0f78174806f023c042940900d2248415c814a80571b3404780852812010c8cf8ed7218600fc76d9505047a475c15c837506b661ec2a8899d0bbe0b6a006c88f1106234c44a808f010a5024034878300da015c04b802b233e43e486186d10072089c11e800d06b605944ce852b074900ae04b889110ba223c44184f321ea430411386d3006e20fc995816d0572035c17c80548017023c042940900d21e0c0368057218e47348da90a3220a089436e803f1246223c44a88d311063b6c11e82b906b626742e584bf0a6a0e94c3d81650efe025c0064007823203bc208808f0f56002c83491cd236a136c26c803d218e0d9c72d8881110a221c926885b10d209dc88280d50766248c9bd82f9028a428c1cb806b06e21d7404580071fde00ac0bc983b1d4e0aaa015c2f90056067c04d93b72e4a03f206ad1cd29724412059c5c3076d00f6141808e80170464077808f0f560fc408a80d5233e0434861931d06ce22044428887249a216c43488bb0246426c035813921f21bf400391d70efa5cb43ae8dd3063e0fc408f811d1dae0f4c3c08397073e47440a287130fd6209c2b987e90de61af42fa4007807a076c09981310496001c005825b134602ca09cc7ab04ee023a091d24d011e24e413b90f8821b023c14187aa81ab13cc08a8411011e1eac14182772182043487a931d072e0e7c1ce8881028a426492694b905f20dc404580d50246256441397248247023c1b8858f1959046604787ab051a045e07f803a822b41742799060821b13cc37d84db218243d439b937a81df) (q (ReplayFast.packedGroup 6 0x48d49d085a90f8e5902004c00907420012004c181028607cc1d081810026050c0f0805b002e056cbf3832f0286002402d92c5001d005e0a1801700262a64147849a802f098c0a18017000e0094017802d294a0dac122402f8786000a016c1810286078402d8013002e00940508007022e0604131814303c2016c00b8025014250740378093008a06040a187a1100e004c0f0805b016e0fb40b0819b02b21f2c82b40258286001c06d40178302050c0e640138302050c02d802e8013050c02d83a90302050c00487e5100254946b2801302e60ccc3dd85bf0536005c11a85790d5a2502009c013028600243f28263051e09fc0fc40138302016c0a181e1001202441b74009828608d4004818102860784a9280c88013050ca928181002600b4012814303c2104435680331fe200241c0403396ba0024208401383020094236814303c2016ca52801306620cbc24b84110836112c482804b0a5e270c2f2402d806a050c0aa829f00a600dc1d782930c6200b402d8a5d08da0a740a194692a4a00cc3f187a106324e6c36340378286016c03881971d4e125401a8343164e1cbc12f98050fc500d602d805d005900ce1a1825f059900b60128a990302016c18b814303c20c941a79312805701ec0e3401da5660e8a00ac00d1a860c440a483a3019a61540a0400d86220e8c1888bef0cb6111cbb78d1d08ca00544b99239102a1ebc40b87470e9225dc42583f302ba072c559800d2566337c3b6801d058a07fc2cd8d010f361ecc15e82a70e4205ccbb7815d03a6206c01380490822001425686731006219c4618a270b76376426985e6803b0c445f7865b088e00544b99239102a1ebc40b812515520fdc58d400d86222fbc32d8447002a25cc91c88150f5e205c09283f304620504554859b07ee0034b5e876d04ce337a00ad76f10362d2424f400d92e625dc91c884b102a2aa43cd87af07ee1c84403400982d242a2003c00525fa02644034005806a00b40028363034a0fc2002c3ff000a0054004800704fa4d5a003c009002a00b401a8007000a52940a1956b02a6023c1d28039013a0942004c02d006a001c0478009028608542ad804d003900260168035000e00ac0478009006e015c0c2811d00190026003800500664acc0044033806a00b40a7808e801300b401a8007011e005401c8005001200cc1d2403983021ceca4f4033841a094200ac02d006a001c0158015011e001401983f50012054cc4081810aea01f40d6403782ba015a019c00507f603949ab4007800a00b401a83ff051a0fec1fa83e9000e00ccc488047279a0f740014033806a00b400283ff051a0fec1fa827b000e0a1c35280330a2e5d849ab821b0ab661ea019c3ff051a00d401680030f561e0c019809300d60f72019c04101da1dfa003c27d03be037cc489409008e08a400187ab037a0cf403a4005805a00d4002800707fe161cc48836b008e000a009c1430445001e0a98035005a00141ff800702ba00ac00a808f0aea01f40168035011e0054015800507fe001c0ae857509ba00cc00984cf0b860c52019c035005a00141ff80070b020cb41b5857502ba00540478033099a1abc2e482b10ffe01541da81c08067023c1e884cb01c1001e0158015011e57a4753818102a615d4267817329c2178c1cc81c0800b054c00383ff005a00d40478033030200dc01d834707ea0fa413a8051000a00e202ad39b00ca289a01cd46501c24edc1af92fb0dda4e6c20f973923962b14335400587fe00b401a802b002a023c087823b000a03841858b012736178c01c80fc80a30d1c0158015011e4d5c087845315fe4fbc26886af03e22c040f482d5014500ee1d2802d006a023c0a194a5015207840b992df0336094201bc3fb006a00cc016800701c615cc0398181011e235401580151b060fa432a8129006d001e019802d006a0a3413d81532002001c9cd95f9066a1eaa003c149025e000c02c8173000d00ce04d83fb006600b401a803b02e6042c08f80f0807700d4016803300620fd4146828700760144001805507ba040c0ab8b0080a3145c597403b830200b40f8939b055615cca1181a107d20a34143802d006a148c081864703be018408d8d8307ba0bc44978002806706840168035011e00ac019818103ca07c4081939b00ae038201bc5e3038100ce0168035006604742cc8039007500ce1f18102805b00b41ff803500a200cc0a983e9007a2ab40098037097a006a01bc3ff00de50240288aad051a00b401981810ff2047c2f680d8806701440a983ff0a1a00b41fd8051074a35c4018803301c21aac29181a9035e5c640bd9042806700b46b881730b960fec1ff83a500a215e42b8818111aa00c428680350a463e6c7c88f95006e05ec3f9800100661ccc156402983a600a4a324051816a00d40288257042600b46b888d50302172c19980310fe61fe400085ad23ca478c862833720ca178c2c191e080a300b401a83ff0a1a01bc07b972d28ba062c6ca8236805b06141ff802d00f20144146850d050e01bc195972d06fa50240eb8141074a5cb404980010b5a108c2ce82170279014603c802d07ea0ffc0c280350426095c02f805112be36cc087817302b5017e034802d006a01e40c283f507fe044c12b8213030a04bc1d28095099a195419f85ad2736352c2ca82bb0212017a034c02d006a) (ReplayFast.packedGroup 5 0x21e443e87690eca23bc91c89790a8e60bc40893a1096a092c71a401b867a06040248005016a084400185ad026e00040f880090016006c01092b30876164c985809f0ec6004c0648b5d01710086108821900423a6c5cb4021843e0e9410c80272ede104400ece9b17825cf445e401b8302087c1d2802b042208641ae92b3004e5dbc0bf874b0cae224c5e78beb013e1f4cb1483c9004615f409e8bdd050600ec227838a8007002405a800b0006006600e8bc70432337a001c181009216b40968137000a07c40048335032a0e8c1d281d3004e5dbc00a802b082208640b1817918122f8c36180c5044213045eb872103fe08fc6098353000617242b882b080231f1c39087af1005002e0c080210092002c0a982c48017060401683a500420744018802f0052004404981df003201bc036806b018e006c000800903e20b14002800b041602fcafc8e2b0d5e1aac4018a2713ca5a2406983a5043e316c6318e9b185d00a6010802f030200b41d28081006224a400481f3058a00140008a991ef60d2c10f8f9302a204fc7ae811109c20f440149369151a0d7c23b842f00ee5f8c16e8f691ec60a640f187f102421fdc1cf81e705ad00be01683a50102074410081a7012a09c400085710ae63e4c0328032804306040168037009202d41d2830b026e04b40008021005e2ab404981df00d618543f8831f006700240884021830200dc02480b5026e000401683a501020c2c7c98009000a2a640888181025a0124018802d03a24acc1b58a8d03f600845618032806f02d401b8049005a0e94040820b08f603e40ef92b30886087c7b7838f068d00de0c0802d009202d409b812d074a0c2c040820b006e00f4021878d005e2ab4005404383e231ca01ec02d074a020407c81df0f1a087c0f88d42806f00b405a83a50416104401680b5074a16f4325808100020c2c00480050086077c01b878d007a3dec7c187f7043e06c46228393049a2642021c0090086087c62d4043849604448db404182aa0004785809f24124b6404283e50fe20c7a01fc4b10156092a01dc02b0b1e216404584a880734edc1968581068100de00081df013d00d63118a148067360c1a382b2805315ec014402f802200fa00fc65b003d00b602d8310804b111405e40178e9600142d385350f3a1c844028001013e004c06482fd1fe1004e19f8df900ce010a007c20510fe084433b85a70e961d7c29a8bc3001e0cec09e824317be03d489f400f8cee169c3a5875f17864a543b1800f08821b2c5e980cb103614d45ef85a9227e25cc06780eb11de07fc0ec854702aa1e42007c5a70e9619dc94a87630ebe2f0c40d95c912c2))) (q (q (ReplayFast.packedGroup 4 0x16087802c800700040b986490c62043c085935707461d2c74d82d300062e7400580c3000a047c0a34005800a1d2c2d3800f013e01648d6400b821e042c0b98003173a0e8c74d82d30b4e4d5c0aa801307fe18b4015800b00221042009c10f021602240af401183020eac0aa83e109ca05f406e808704e5002e235874b0b4e206c3248631021e002a007c46b0e96169c40d86ad009e1044005c00f12f625b400885a9305e0ca42578bd280070e8c2d39357015a111c52988c112d6030c42687d5003d00060c0800b016a00240f88049000a04dc0968001006216b4001801b0042008c9ab806304d200ac74d809f1e160b4c0178b9d0d72111c98587631fe2004c064402f82c6195c004846b0cee4a543b1801110fe003c0fa8411019e373c3e38040802325ec4b6894b27422044008879c8047006c00181f10012002c959802317ee00b674d8bc280470604010801b000602d402485ad026e00040028217074a00ac10b874b013e1524011857d0506461483594dd219100a674d8a532e7a3342010c1810036000c05a8049026e0004096800503e20024005802125660fcc13687708043040407a85ad26ae018c134802b140602ec19d809f02c615f40108205088e307446082430962030c059807f1421008632b89d5173a11ac33b81f504ba) (ReplayFast.packedGroup 3 0x4d5c10b803917ed0016087810b032a00541d24003800205cc324810f0216000c10c8211043e0cf41d280050746164c35d843b0b4e22f474d95eb261625844b48b970e421d8c91a88f31096002c2088313007e005c2a187c70069002e45e89691096258491a833d0b4e10ec98587632bd61c841ff8673269628545cd87c708ea097c401801730b24b4432740058002042c001821f074a0cf410c8649021e4acc013976f082210ec002801917c6009420584010bf60f345eb87af078e2c6a002c2190039000e000810b00064acc002800b07490016087810b032a085c002400b80064acc000810b001a009cbb784110052)) (q (ReplayFast.packedGroup 2 0x1c843b18893179e2fac3e996290d3e0f1c1e68bdd0056113c01d823f02fe1654b9c838b02aa047ca0e8382800b000c00081730c92043c08580050016001e01c834102920554003819c8017002c2d38bf72c963524031874b088e23041f98549247a12c412587210ec6055410981d9011a163c03d400b874a) (ReplayFast.packedGroup 1 0x12060400081730c9218bc087810b0006001410c821f067a0e94003843b1812018c60795eb07624acc013976f0e96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41475 : (runProg 6 (evenMask 217) (s41475,get4 s41475 0) p41475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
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
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3101 u108 108) 124),(R (R Z7100 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z776,Z4198,(R (R Z7821 u44 44) u108 108),Z776⟩,⟨(R u29 Z1468 29),Z5156,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2215,Z6202,Z2215,Z2215⟩⟩,⟨⟨(R u8 Z159 8),Z3488,Z7332,(R u8 Z159 8)⟩,⟨(R u84 Z1026 84),Z4447,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1604,Z5418,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6478,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3716,Z7608,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨Z1834,Z5599,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6622,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z544,Z4050,(R Z7711 u64 64),Z544⟩,⟨Z1348,Z5020,Z1348,Z1348⟩,⟨(R u103 Z2013 103),Z5990,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2841 56),Z6840,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3234 u61 61) u64 64),Z7134,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4227,(R Z7845 u64 64),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6288,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R Z7376 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4494,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6524,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z459,Z3762,Z7640,Z459⟩,⟨Z1197,Z4920,Z1197,Z1197⟩,⟨(R Z1869 u108 108),Z5658,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z565,Z4080,Z7735,Z565⟩,⟨Z1370,Z5064,Z1370,Z1370⟩,⟨(R u8 Z2043 8),Z6024,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2921 113),(R Z6880 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,Z7177,(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z4327,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5238,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2324 109),Z6402,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z293,Z3591,(R (R Z7524 u44 44) u108 108),Z293⟩,⟨Z1107,Z4530,Z1107,Z1107⟩,⟨Z1749,Z5494,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z495,Z3823,(R (R Z7660 u44 44) u108 108),Z495⟩,⟨Z1229,Z4960,Z1229,Z1229⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6726,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4123,(R Z7758 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R u109 Z2115 109),Z6078,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R Z6970 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R (R Z7258 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z4379,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1564 29),Z5263,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6444,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3652,(R (R Z7571 u44 44) u108 108),(R u103 Z344 103)⟩,⟨Z1135,Z4595,Z1135,Z1135⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z511,Z3873,Z7679,Z511⟩,⟨Z1311,Z4990,Z1311,Z1311⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R (R Z2786 u120 120) u126 126),Z6796,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z715,Z4154,(R (R Z7799 u44 44) u108 108),Z715⟩,⟨(R u84 Z1444 84),Z5128,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2179,Z6132,Z2179,Z2179⟩,⟨(R u124 Z3033 124),(R Z7000 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3147 93) 109),Z7110,(R u1 Z11 1)⟩,⟨(R u16 Z781 16),Z4204,(R (R Z7825 u44 44) u108 108),(R u16 Z781 16)⟩,⟨(R u29 Z1474 29),Z5164,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z6228,Z2232,Z2232⟩⟩,⟨⟨(R u84 Z177 84),Z3495,(R Z7342 u64 64),(R u84 Z177 84)⟩,⟨(R u84 Z1030 84),Z4466,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1639,Z5425,Z1639,Z1639⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6488,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3722,(R (R Z7614 u44 44) u108 108),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1170,Z4708,Z1170,Z1170⟩,⟨Z1845,Z5607,Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z6632 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z548,Z4055,(R (R Z7715 u44 44) u108 108),Z548⟩,⟨Z1353,Z5028,Z1353,Z1353⟩,⟨(R u103 Z2020 103),Z5998,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2847 56),(R Z6855 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3255,Z7147,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4233,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5221,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6352,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u8 Z250 8),Z3542,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u8 Z250 8)⟩,⟨(R u29 Z1057 29),Z4511,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6533,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z472,Z3769,Z7644,Z472⟩,⟨Z1201,Z4925,Z1201,Z1201⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5671,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6676,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4088,(R (R Z7741 u44 44) u108 108),(R u16 Z570 16)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨(R u56 Z2047 56),Z6034,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2934 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z7228,(R u65 Z66 65)⟩,⟨(R u84 Z925 84),Z4336,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1527 93),Z5246,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩⟩,⟨⟨(R Z297 u72 72),Z3614,(R (R Z7547 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1116,Z4535,Z1116,Z1116⟩,⟨Z1756,Z5512,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6560,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z499,Z3830,Z7664,Z499⟩,⟨Z1254,Z4967,Z1254,Z1254⟩,⟨Z1948,Z5737,Z1948,Z1948⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6745,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4134,Z7771,(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,Z5108,Z1414,Z1414⟩,⟨Z2133,Z6086,Z2133,Z2133⟩,⟨Z3011,Z6977,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R (R Z7272 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z980,Z4396,Z980,Z980⟩,⟨(R u29 Z1568 29),Z5272,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2381 u126 126),Z6454,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z354 8),Z3668,Z7576,(R u8 Z354 8)⟩,⟨Z1139,Z4603,Z1139,Z1139⟩,⟨(R u103 Z1808 103),Z5546,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),(R Z6597 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z519,Z3877,(R Z7687 u64 64),Z519⟩,⟨Z1322,Z4997,Z1322,Z1322⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨(R u56 Z2792 56),(R (R Z6811 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4163,Z7803,(R Z721 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5133,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2184 u108 108),Z6148,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3051,(R (R Z7009 u44 44) u108 108),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7114,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4211,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5178,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3501,Z7347,(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),Z4471,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1650,Z5434,Z1650,Z1650⟩,⟨Z2469,Z6500,Z2469,Z2469⟩⟩,⟨⟨Z429,Z3737,Z7618,Z429⟩,⟨Z1175,Z4908,Z1175,Z1175⟩,⟨Z1851,Z5620,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z4064,Z7719,Z556⟩,⟨Z1357,Z5046,Z1357,Z1357⟩,⟨(R u103 Z2025 103),Z6006,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2856 56),(R (R Z6863 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7153 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z883,Z4250,Z883,Z883⟩,⟨(R u93 Z1499 93),Z5225,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3574,(R (R Z7494 u44 44) u108 108),Z267⟩,⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z480,Z3793,Z7648,Z480⟩,⟨(R u8 Z1209 8),Z4930,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5701,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z577 16),Z4099,Z7746,(R u16 Z577 16)⟩,⟨Z1390,Z5091,Z1390,Z1390⟩,⟨(R u103 Z2057 103),Z6054,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 Z2952 62),(R (R Z6925 u44 44) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R Z7237 u64 64),(R u65 Z70 65)⟩,⟨Z936,Z4351,Z936,Z936⟩,⟨(R u93 Z1532 93),Z5251,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R (R Z6422 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3620,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u8 Z305 8)⟩,⟨Z1121,Z4552,Z1121,Z1121⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6570,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z503,Z3850,(R (R Z7669 u44 44) u108 108),Z503⟩,⟨(R u93 Z1286 93),Z4972,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,Z5756,Z1954,Z1954⟩,⟨(R u62 Z2754 62),(R (R Z6757 u44 44) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4142,(R (R Z7778 u44 44) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5115,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R Z3021 u60 60),Z6984,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R Z7282 u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z1018 84),Z4404,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1582 93),Z5280,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),Z6462,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3674,Z7588,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1144,Z4651,Z1144,Z1144⟩,⟨Z1819,Z5571,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6606,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z3881,Z7695,Z531⟩,⟨Z1330,Z5005,Z1330,Z1330⟩,⟨(R u103 Z2004 103),Z5968,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2827 103),Z6824,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z731 16),Z4169,(R Z7811 u64 64),(R u16 Z731 16)⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2188 u108 108),Z6156,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7017 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 (R Z3183 u61 61) 62),Z7128,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4216,Z7833,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1487 93),Z5209,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩⟩,⟨⟨(R u1 Z201 1),Z3527,(R (R Z7355 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u84 Z1039 84),Z4478,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1656 u80 80),Z5443,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6508 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R (R Z7636 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1190,Z4912,Z1190,Z1190⟩,⟨Z1860,Z5646,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z4071,(R Z7729 u64 64),Z561⟩,⟨Z1362,Z5060,Z1362,Z1362⟩,⟨(R u103 Z2029 103),Z6014,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6867 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3309 124),Z7158,(R u1 Z42 1)⟩,⟨(R Z905 u20 20),Z4316,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1503 29),Z5230,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z283,Z3582,(R Z7511 u64 64),Z283⟩,⟨Z1095,Z4520,Z1095,Z1095⟩,⟨Z1727,Z5476,Z1727,Z1727⟩,⟨(R u113 Z2513 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z488,Z3800,(R (R Z7653 u44 44) u108 108),Z488⟩,⟨(R u56 Z1216 56),Z4952,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R Z2705 u61 61),Z6719,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z594,Z4118,(R (R Z7750 u44 44) u108 108),Z594⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨(R (R Z2082 u72 72) u120 120),Z6070,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z6954,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3359,(R Z7247 u64 64),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),Z4368,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1554 29),Z5258,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z340,Z3642,Z7567,Z340⟩,⟨Z1128,Z4571,Z1128,Z1128⟩,⟨Z1773,Z5527,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z507,Z3857,Z7673,Z507⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨Z1962,Z5782,Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),Z6768,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z671,Z4147,(R Z7790 u64 64),Z671⟩,⟨Z1440,Z5121,Z1440,Z1440⟩,⟨Z2161,Z6120,Z2161,Z2161⟩,⟨(R u124 Z3029 124),Z6993,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,(R (R Z7313 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z1022 84),Z4430,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z6472,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3707,(R (R Z7598 u44 44) u108 108),(R u8 Z363 8)⟩,⟨Z1148,Z4671,Z1148,Z1148⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6614,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z539,Z3885,(R (R Z7705 u44 44) u108 108),Z539⟩,⟨Z1342,Z5012,Z1342,Z1342⟩,⟨(R u103 Z2009 103),Z5980,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,Z6831,Z2831,Z2831⟩⟩,⟨⟨(R Z771 u80 80),Z4186,(R Z7817 u64 64),(R Z771 u80 80)⟩,⟨(R u84 Z1456 84),Z5148,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2210 u44 44),Z6184,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3091 124),(R Z7030 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R Z3102 u108 108) 124),Z7107,(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z4200,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u16 Z778 16)⟩,⟨(R u29 Z1470 29),Z5158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,(R (R Z6208 u44 44) u108 108),Z2229,Z2229⟩⟩,⟨⟨(R Z165 u20 20),Z3489,(R (R Z7336 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),Z4450,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6480,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3718,(R Z7611 u64 64),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨Z1837,Z5601,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z545,Z4051,(R (R Z7712 u44 44) u108 108),Z545⟩,⟨Z1349,Z5022,Z1349,Z1349⟩,⟨(R u103 Z2015 103),Z5992,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2843 56),(R (R Z6841 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3235 u61 61) u64 64),(R Z7136 u64 64),(R u65 Z29 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4228,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1492 93),Z5215,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R Z6290 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,(R (R Z7377 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4495,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6526,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z465,Z3763,Z7641,Z465⟩,⟨Z1198,Z4922,Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5662,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2634 56),Z6668,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4084,Z7738,(R u16 Z566 16)⟩,⟨Z1374,Z5066,Z1374,Z1374⟩,⟨(R u56 Z2044 56),(R Z6026 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2927 113),(R Z6882 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R (R Z7181 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z4328,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1508 29),Z5240,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3594,(R (R Z7532 u44 44) u108 108),(R Z294 u72 72)⟩,⟨Z1108,Z4531,Z1108,Z1108⟩,⟨Z1751,Z5502,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z496,Z3826,Z7661,Z496⟩,⟨(R u84 Z1232 84),Z4961,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1945,Z5724,Z1945,Z1945⟩,⟨Z2731,(R Z6730 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4124,Z7760,(R (R Z614 u80 80) u108 108)⟩,⟨Z1411,Z5104,Z1411,Z1411⟩,⟨(R u109 Z2116 109),Z6080,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6971,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R Z7264 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),Z4384,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),Z5267,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R Z6448 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3653,Z7572,(R u103 Z345 103)⟩,⟨Z1136,Z4599,Z1136,Z1136⟩,⟨(R Z1791 u39 39),Z5536,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z512,Z3874,(R Z7681 u64 64),Z512⟩,⟨Z1316,Z4991,Z1316,Z1316⟩,⟨Z1967,Z5846,Z1967,Z1967⟩,⟨Z2787,(R (R Z6799 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z718 u80 80),Z4155,(R (R Z7800 u44 44) u108 108),(R Z718 u80 80)⟩,⟨Z1445,Z5129,Z1445,Z1445⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u124 Z3034 124),Z7001,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3150 93) 109),(R (R Z7111 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4206,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1475 29),Z5172,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2234,Z6244,Z2234,Z2234⟩⟩,⟨⟨(R u84 Z181 84),Z3496,Z7343,(R u84 Z181 84)⟩,⟨(R u84 Z1031 84),Z4467,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1641,Z5426,Z1641,Z1641⟩,⟨(R u109 Z2424 109),(R Z6489 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3724,(R (R Z7615 u44 44) u108 108),(R u8 Z372 8)⟩,⟨Z1171,Z4904,Z1171,Z1171⟩,⟨Z1847,Z5610,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z550,Z4056,(R (R Z7716 u44 44) u108 108),Z550⟩,⟨Z1354,Z5037,Z1354,Z1354⟩,⟨(R u103 Z2021 103),(R (R Z6001 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2850 56),(R (R Z6856 u44 44) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3258,Z7148,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),Z5222,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6354,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3564,Z7388,(R u8 Z261 8)⟩,⟨(R u93 Z1070 93),Z4513,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3771,(R (R Z7645 u44 44) u108 108),Z475⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5674,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2668 124),Z6680,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4094,Z7742,(R u16 Z571 16)⟩,⟨Z1382,Z5088,Z1382,Z1382⟩,⟨(R u8 Z2048 8),Z6036,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2939 113),Z6896,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R (R Z7231 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z926,Z4344,Z926,Z926⟩,⟨(R u93 Z1528 93),Z5247,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3615,(R (R Z7548 u44 44) u108 108),Z298⟩,⟨Z1117,Z4536,Z1117,Z1117⟩,⟨Z1758,Z5514,Z1758,Z1758⟩,⟨Z2522,Z6562,Z2522,Z2522⟩⟩,⟨⟨Z500,Z3832,(R Z7666 u64 64),Z500⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,Z5738,Z1949,Z1949⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6747 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4136,(R Z7775 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z5109,Z1416,Z1416⟩,⟨Z2136,Z6088,Z2136,Z2136⟩,⟨Z3012,Z6978,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3427,(R (R Z7273 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z988,Z4401,Z988,Z988⟩,⟨(R u29 Z1569 29),Z5276,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z6456,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3670,(R Z7577 u64 64),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1140,Z4604,Z1140,Z1140⟩,⟨(R u103 Z1809 103),Z5550,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z522,Z3878,Z7688,Z522⟩,⟨Z1323,Z5001,Z1323,Z1323⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u56 Z2794 56),(R Z6817 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z722,Z4166,Z7804,Z722⟩,⟨(R u124 Z1449 124),Z5137,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2185 u108 108),Z6150,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3079 124),Z7011,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7117 u64 64),(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4212,(R (R Z7830 u44 44) u108 108),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1484 93),Z5182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),Z6262,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3503,Z7348,(R Z189 u72 72)⟩,⟨(R u84 Z1036 84),Z4472,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1653 u80 80),Z5436,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2475,Z6502,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z434 65),Z3738,(R Z7626 u64 64),(R u65 Z434 65)⟩,⟨Z1180,Z4909,Z1180,Z1180⟩,⟨Z1854,Z5624,Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R (R Z6645 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z4066,(R Z7722 u64 64),Z557⟩,⟨Z1358,Z5050,Z1358,Z1358⟩,⟨(R u103 Z2026 103),Z6008,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2859 56),(R (R Z6864 u44 44) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3296 124),(R (R Z7154 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z900,Z4251,Z900,Z900⟩,⟨Z1500,Z5226,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z272,Z3575,Z7501,Z272⟩,⟨(R u93 Z1083 93),Z4517,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5472,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6540,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z482,Z3794,Z7649,Z482⟩,⟨(R u56 Z1210 56),Z4931,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1917 109),Z5708,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R Z6700 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,Z4102,(R Z7747 u64 64),Z579⟩,⟨Z1393,Z5092,Z1393,Z1393⟩,⟨(R u103 Z2058 103),Z6062,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u62 Z2953 62),Z6929,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7240,(R u65 Z71 65)⟩,⟨Z953,Z4352,Z953,Z953⟩,⟨(R u93 Z1534 93),Z5252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6424 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u8 Z306 8),Z3633,Z7552,(R u8 Z306 8)⟩,⟨Z1122,Z4556,Z1122,Z1122⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6572,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z504,Z3852,(R (R Z7670 u44 44) u108 108),Z504⟩,⟨(R u93 Z1287 93),Z4973,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z5769,Z1956,Z1956⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4143,(R (R Z7779 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5116,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2157 u44 44),(R Z6098 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3023 u60 60),Z6987,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7284,(R u65 Z126 65)⟩,⟨(R u84 Z1019 84),Z4422,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1583 93),Z5284,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z6464,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3675,Z7589,(R u8 Z359 8)⟩,⟨Z1145,Z4652,Z1145,Z1145⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨Z2574,Z6608,Z2574,Z2574⟩⟩,⟨⟨Z532,Z3882,(R Z7696 u64 64),Z532⟩,⟨Z1332,Z5006,Z1332,Z1332⟩,⟨(R u103 Z2006 103),Z5974,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2828,Z6825,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z733 16),Z4170,Z7812,(R u16 Z733 16)⟩,⟨(R u84 Z1453 84),Z5142,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨(R u124 Z3085 124),(R (R Z7018 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,Z7129,(R u65 Z25 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4218,Z7834,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1488 93),Z5210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6276,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,(R (R Z7363 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u84 Z1040 84),Z4479,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1657 u80 80),Z5444,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2485 u80 80),Z6512,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7637,(R u65 Z447 65)⟩,⟨Z1193,Z4914,Z1193,Z1193⟩,⟨(R Z1865 u108 108),Z5653,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6654,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z4075,(R Z7731 u64 64),Z562⟩,⟨Z1363,Z5061,Z1363,Z1363⟩,⟨Z2030,Z6016,Z2030,Z2030⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3314 u120 120) u126 126),Z7163,(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4318,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5234,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z290,Z3585,(R (R Z7515 u44 44) u108 108),Z290⟩,⟨Z1098,Z4526,Z1098,Z1098⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6546,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z489,Z3806,Z7655,Z489⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4955,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6720,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z599,Z4119,(R (R Z7751 u44 44) u108 108),Z599⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R u124 Z2975 124),(R Z6958 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7248,(R u1 Z91 1)⟩,⟨(R Z959 u20 20),Z4370,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6434,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z3644,Z7568,(R u103 Z341 103)⟩,⟨Z1132,Z4572,Z1132,Z1132⟩,⟨Z1774,Z5531,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z6578,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z508,Z3861,Z7674,Z508⟩,⟨Z1307,Z4981,Z1307,Z1307⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R Z2783 u120 120),Z6770,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4148,(R Z7793 u64 64),(R u16 Z682 16)⟩,⟨(R u84 Z1441 84),Z5122,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2170,Z6122,Z2170,Z2170⟩,⟨(R u124 Z3030 124),(R (R Z6994 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,Z7320,(R u65 Z130 65)⟩,⟨(R u84 Z1023 84),Z4432,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6473,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3708,Z7601,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1154,Z4672,Z1154,Z1154⟩,⟨Z1828,Z5593,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6616,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,Z3886,Z7706,Z541⟩,⟨Z1343,Z5014,Z1343,Z1343⟩,⟨(R u103 Z2010 103),Z5982,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),(R (R Z6832 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z772 u80 80),Z4187,(R (R Z7818 u44 44) u108 108),(R Z772 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5150,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2211 u44 44),Z6185,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3093 124),(R Z7035 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R Z3103 u108 108) 124),Z7108,(R u1 Z8 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z4202,(R (R Z7823 u44 44) u108 108),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1471 29),Z5159,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z6218,Z2230,Z2230⟩⟩,⟨⟨(R u84 Z175 84),Z3491,Z7338,(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),Z4451,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1623 16),Z5421,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2421 109),Z6481,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3719,(R (R Z7612 u44 44) u108 108),(R u8 Z369 8)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨(R Z1840 u44 44),Z5602,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2589 49),(R Z6626 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z546,Z4052,(R (R Z7713 u44 44) u108 108),Z546⟩,⟨Z1350,Z5023,Z1350,Z1350⟩,⟨(R u103 Z2016 103),Z5994,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2844 56),(R Z6847 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3237 u61 61),(R (R Z7138 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4231,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),(R Z6292 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z244,Z3539,(R (R Z7378 u44 44) u108 108),Z244⟩,⟨(R u29 Z1051 29),Z4496,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),Z6528,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z469,Z3765,(R Z7642 u64 64),Z469⟩,⟨Z1199,Z4923,Z1199,Z1199⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨(R (R Z2652 u20 20) u60 60),Z6673,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z567,Z4086,Z7739,Z567⟩,⟨Z1375,Z5067,Z1375,Z1375⟩,⟨(R u8 Z2045 8),(R Z6028 u64 64),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2928 113),(R Z6883 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,Z7183,(R u65 Z64 65)⟩,⟨(R u84 Z923 84),Z4332,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5241,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2326 109),Z6408,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3596,(R (R Z7539 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1111,Z4532,Z1111,Z1111⟩,⟨Z1753,Z5509,Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z6556,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z497,Z3827,Z7662,Z497⟩,⟨(R u84 Z1238 84),Z4965,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1946,Z5732,Z1946,Z1946⟩,⟨Z2734,(R (R Z6741 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z615 u108 108),Z4130,(R Z7765 u64 64),(R Z615 u108 108)⟩,⟨Z1412,Z5105,Z1412,Z1412⟩,⟨(R u109 Z2121 109),Z6082,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6974,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3399,(R (R Z7265 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z970 84),Z4387,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1566 29),Z5268,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6449,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3656,Z7573,(R u103 Z346 103)⟩,⟨Z1137,Z4600,Z1137,Z1137⟩,⟨(R u103 Z1796 103),Z5537,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z516,Z3875,(R Z7684 u64 64),Z516⟩,⟨Z1317,Z4992,Z1317,Z1317⟩,⟨Z1968,Z5856,Z1968,Z1968⟩,⟨(R u56 Z2789 56),(R Z6805 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z719 u80 80),Z4156,(R (R Z7801 u44 44) u108 108),(R Z719 u80 80)⟩,⟨(R u124 Z1446 124),Z5131,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2182,Z6140,Z2182,Z2182⟩,⟨(R u124 Z3035 124),(R (R Z7002 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),Z7112,(R u1 Z18 1)⟩,⟨(R u16 Z783 16),Z4207,(R (R Z7827 u44 44) u108 108),(R u16 Z783 16)⟩,⟨(R u29 Z1477 29),Z5173,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z6248,Z2235,Z2235⟩⟩,⟨⟨Z182,Z3498,Z7345,Z182⟩,⟨(R u84 Z1032 84),Z4468,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1643,Z5432,Z1643,Z1643⟩,⟨Z2435,Z6494,Z2435,Z2435⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3733,(R (R Z7616 u44 44) u108 108),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1172,Z4906,Z1172,Z1172⟩,⟨Z1848,Z5616,Z1848,Z1848⟩,⟨(R u113 Z2603 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z551,Z4062,(R (R (R Z7717 u44 44) u64 64) u108 108),Z551⟩,⟨Z1355,Z5041,Z1355,Z1355⟩,⟨(R u103 Z2022 103),(R (R Z6002 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2852 56),Z6858,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨Z35,Z3260,(R Z7151 u64 64),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5223,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6356,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3566,(R Z7391 u64 64),(R u8 Z262 8)⟩,⟨(R u93 Z1076 93),Z4514,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z476,Z3773,Z7646,Z476⟩,⟨(R u8 Z1204 8),Z4927,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z1906 109),Z5675,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6685 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z573,Z4095,Z7743,Z573⟩,⟨Z1383,Z5089,Z1383,Z1383⟩,⟨(R u56 (R u8 Z2049 8) 56),Z6046,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨Z2942,Z6907,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z7233,(R u65 Z68 65)⟩,⟨Z927,Z4347,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5248,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6418,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3617,(R (R Z7549 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1118,Z4550,Z1118,Z1118⟩,⟨Z1759,Z5516,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z501,Z3843,(R (R Z7667 u44 44) u108 108),Z501⟩,⟨(R u29 Z1267 29),Z4969,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1950,Z5742,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6753,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4138,(R (R Z7776 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1419,Z5110,Z1419,Z1419⟩,⟨Z2144,Z6090,Z2144,Z2144⟩,⟨Z3016,Z6979,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R (R (R Z7277 u44 44) u64 64) u108 108),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),Z4402,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1580 93),Z5278,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6458,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z356 8),Z3671,Z7578,(R u8 Z356 8)⟩,⟨Z1142,Z4619,Z1142,Z1142⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z525,Z3879,Z7689,Z525⟩,⟨Z1327,Z5002,Z1327,Z1327⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨(R u56 Z2796 56),Z6821,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z724,Z4167,(R Z7807 u64 64),Z724⟩,⟨(R u84 Z1450 84),Z5138,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2186 u108 108),Z6152,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7015 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7121 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u16 Z787 16),Z4214,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1485 93),Z5186,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z194,Z3505,Z7353,Z194⟩,⟨(R u84 Z1037 84),Z4474,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1654,Z5438,Z1654,Z1654⟩,⟨(R Z2482 u108 108),Z6504,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,(R Z7629 u64 64),(R u65 Z440 65)⟩,⟨Z1181,Z4910,Z1181,Z1181⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z4068,Z7723,Z559⟩,⟨Z1359,Z5058,Z1359,Z1359⟩,⟨(R u103 Z2027 103),Z6010,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6865 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3297 124),(R (R Z7156 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z901,Z4252,Z901,Z901⟩,⟨(R u29 Z1501 29),Z5228,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z281,Z3579,(R (R Z7505 u44 44) u108 108),Z281⟩,⟨(R u93 Z1088 93),Z4518,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1724,Z5474,Z1724,Z1724⟩,⟨(R u113 Z2511 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z485,Z3797,Z7650,Z485⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4932,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6704,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4103,(R (R Z7748 u44 44) u108 108),(R u16 Z582 16)⟩,⟨Z1396,Z5093,Z1396,Z1396⟩,⟨(R u103 Z2061 103),Z6066,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2964 62),Z6948,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨Z87,Z3355,(R (R Z7241 u44 44) u108 108),Z87⟩,⟨Z954,Z4366,Z954,Z954⟩,⟨(R Z1552 u126 126),Z5253,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3639,(R Z7560 u64 64),(R u8 Z308 8)⟩,⟨Z1124,Z4564,Z1124,Z1124⟩,⟨Z1763,Z5523,Z1763,Z1763⟩,⟨(R u49 Z2528 49),(R (R Z6573 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z505,Z3854,(R (R Z7671 u44 44) u108 108),Z505⟩,⟨(R u93 Z1292 93),Z4974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨Z2779,(R Z6763 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4145,(R (R Z7780 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5117,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2158 u44 44),Z6114,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3026 124),Z6988,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7289 u64 64),(R u65 Z127 65)⟩,⟨(R u84 Z1020 84),Z4426,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1590 93),Z5292,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3677,(R (R Z7590 u44 44) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1146,Z4655,Z1146,Z1146⟩,⟨Z1822,Z5580,Z1822,Z1822⟩,⟨Z2575,Z6610,Z2575,Z2575⟩⟩,⟨⟨Z533,Z3883,(R (R Z7698 u44 44) u108 108),Z533⟩,⟨Z1336,Z5007,Z1336,Z1336⟩,⟨(R u103 Z2007 103),Z5976,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),Z6826,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z750,Z4171,(R Z7814 u64 64),Z750⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5143,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2206,(R Z6166 u64 64),Z2206,Z2206⟩,⟨(R u124 Z3087 124),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3232 u61 61) u64 64),(R (R Z7130 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u16 Z793 16),Z4219,(R Z7836 u64 64),(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z6280,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R (R Z7370 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u84 Z1041 84),Z4480,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1658 u80 80),Z5447,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6516,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z3760,Z7638,(R u65 Z452 65)⟩,⟨Z1195,Z4915,Z1195,Z1195⟩,⟨(R Z1866 u108 108),Z5654,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),Z6656,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z4078,Z7733,Z563⟩,⟨Z1368,Z5062,Z1368,Z1368⟩,⟨Z2041,Z6018,Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6873 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R Z7166 u64 64),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z4322,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z5236,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z291,Z3587,Z7517,Z291⟩,⟨Z1101,Z4527,Z1101,Z1101⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,Z3820,Z7656,Z491⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4956,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1937,Z5718,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6723,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z605,Z4120,(R (R Z7752 u44 44) u108 108),Z605⟩,⟨Z1408,Z5101,Z1408,Z1408⟩,⟨(R u45 Z2084 45),(R (R Z6074 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z6966,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,(R (R Z7250 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z4374,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),Z5261,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3649,Z7569,(R u103 Z342 103)⟩,⟨Z1133,Z4588,Z1133,Z1133⟩,⟨(R Z1786 u39 39),Z5532,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),Z6580,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z509,Z3866,(R Z7677 u64 64),Z509⟩,⟨Z1309,Z4982,Z1309,Z1309⟩,⟨Z1964,Z5801,Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6772 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z696,Z4151,(R (R Z7797 u44 44) u108 108),Z696⟩,⟨Z1442,Z5126,Z1442,Z1442⟩,⟨Z2171,Z6128,Z2171,Z2171⟩,⟨(R u124 Z3031 124),Z6996,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z139,Z3465,Z7323,Z139⟩,⟨(R u84 Z1024 84),Z4434,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1594 93),Z5302,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z6474,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3710,(R (R Z7605 u44 44) u108 108),(R u8 Z365 8)⟩,⟨Z1155,Z4675,Z1155,Z1155⟩,⟨Z1830,Z5597,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6618,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,Z3902,Z7707,Z542⟩,⟨Z1346,Z5015,Z1346,Z1346⟩,⟨(R u103 Z2011 103),Z5986,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2833 103),Z6834,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z773 u80 80),Z4194,(R (R Z7819 u44 44) u108 108),(R Z773 u80 80)⟩,⟨(R u124 Z1458 124),Z5151,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2212 u44 44),Z6186,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3096 124),(R (R Z7061 u44 44) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R Z3104 u108 108) 124),Z7109,(R u1 Z9 1)⟩,⟨(R u16 Z780 16),Z4203,(R (R Z7824 u44 44) u108 108),(R u16 Z780 16)⟩,⟨(R u29 Z1473 29),Z5160,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,Z6222,Z2231,Z2231⟩⟩,⟨⟨Z176,Z3493,Z7341,Z176⟩,⟨(R u84 Z1029 84),Z4452,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1628 u64 64),Z5422,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6484,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3721,(R (R Z7613 u44 44) u108 108),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1169,Z4707,Z1169,Z1169⟩,⟨Z1841,Z5603,Z1841,Z1841⟩,⟨(R u49 Z2590 49),(R (R Z6630 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z547,Z4054,(R (R Z7714 u44 44) u108 108),Z547⟩,⟨Z1352,Z5024,Z1352,Z1352⟩,⟨(R u103 Z2019 103),Z5996,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2846 56),(R (R Z6849 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3242,(R (R Z7145 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4232,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5217,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z247,Z3540,(R (R Z7380 u44 44) u108 108),Z247⟩,⟨(R u29 Z1056 29),Z4510,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6532 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z471,Z3767,Z7643,Z471⟩,⟨Z1200,Z4924,Z1200,Z1200⟩,⟨(R Z1894 u39 39),Z5667,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z2662 124),Z6674,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z568,Z4087,(R Z7740 u64 64),Z568⟩,⟨Z1380,Z5068,Z1380,Z1380⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6030,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u113 Z2933 113),Z6889,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3331,Z7227,(R u65 Z65 65)⟩,⟨(R u84 Z924 84),Z4334,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5242,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2328 109),Z6410,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3613,(R (R Z7546 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1114,Z4534,Z1114,Z1114⟩,⟨Z1755,Z5510,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6558,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z498,Z3829,Z7663,Z498⟩,⟨(R (R Z1251 u72 72) u120 120),Z4966,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1947,Z5733,Z1947,Z1947⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6743,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4132,(R (R Z7769 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,Z5106,Z1413,Z1413⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z6975 u44 44) u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3401,(R Z7271 u64 64),(R u1 Z104 1)⟩,⟨Z979,Z4388,Z979,Z979⟩,⟨(R u29 Z1567 29),Z5270,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6452,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3665,Z7574,(R Z347 u72 72)⟩,⟨Z1138,Z4602,Z1138,Z1138⟩,⟨(R u103 Z1798 103),Z5541,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z518,Z3876,(R Z7686 u64 64),Z518⟩,⟨Z1321,Z4993,Z1321,Z1321⟩,⟨Z1969,(R (R Z5926 u44 44) u108 108),Z1969,Z1969⟩,⟨(R u56 Z2791 56),Z6809,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4162,(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z720 u80 80)⟩,⟨(R u84 Z1447 84),Z5132,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2183 u108 108),(R (R Z6144 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3044,(R Z7008 u64 64),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3176 62),Z7113,(R u65 Z19 65)⟩,⟨(R u16 Z784 16),Z4210,(R (R Z7828 u44 44) u108 108),(R u16 Z784 16)⟩,⟨(R u29 Z1478 29),Z5177,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3500,(R (R Z7346 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),Z4470,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1647,Z5433,Z1647,Z1647⟩,⟨(R (R Z2456 u44 44) u64 64),Z6496,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u8 Z376 8),Z3735,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u8 Z376 8)⟩,⟨Z1173,Z4907,Z1173,Z1173⟩,⟨Z1850,Z5618,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z4063,Z7718,Z555⟩,⟨Z1356,Z5042,Z1356,Z1356⟩,⟨(R u103 Z2024 103),(R (R Z6004 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2853 56),(R Z6862 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3261,(R (R Z7152 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5224,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3572,(R Z7394 u64 64),(R u8 Z263 8)⟩,⟨(R u93 Z1077 93),Z4515,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5467,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6537,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z478,Z3774,Z7647,Z478⟩,⟨(R u56 Z1205 56),Z4928,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5688,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6688 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4096,Z7744,(R u16 Z576 16)⟩,⟨Z1386,Z5090,Z1386,Z1386⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6050,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨Z2946,(R Z6916 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,Z7235,(R u65 Z69 65)⟩,⟨Z934,Z4350,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5249,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6420,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z300,Z3619,(R (R Z7550 u44 44) u108 108),Z300⟩,⟨Z1119,Z4551,Z1119,Z1119⟩,⟨Z1760,Z5520,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z502,Z3847,(R (R Z7668 u44 44) u108 108),Z502⟩,⟨(R u93 Z1281 93),Z4970,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z5746,Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z6756,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4139,(R (R Z7777 u44 44) u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1425,Z5114,Z1425,Z1425⟩,⟨Z2153,Z6092,Z2153,Z2153⟩,⟨Z3018,(R Z6981 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,Z7278,(R u65 Z118 65)⟩,⟨(R u84 Z1017 84),Z4403,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z6460,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z357 8),Z3672,(R (R Z7581 u44 44) u108 108),(R u8 Z357 8)⟩,⟨Z1143,Z4620,Z1143,Z1143⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z530,Z3880,(R (R Z7690 u44 44) u108 108),Z530⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨(R Z2813 u39 39),(R (R Z6822 u44 44) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 Z729 16),Z4168,Z7808,(R u16 Z729 16)⟩,⟨Z1451,Z5139,Z1451,Z1451⟩,⟨Z2187,Z6154,Z2187,Z2187⟩,⟨(R u124 Z3082 124),(R (R Z7016 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7127 u64 64),(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4215,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1486 93),Z5208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),(R (R Z6268 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,Z7354,(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),Z4476,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1655 u80 80),Z5442,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6506 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7635,(R u65 Z441 65)⟩,⟨Z1184,Z4911,Z1184,Z1184⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z4070,(R Z7726 u64 64),Z560⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨(R u103 Z2028 103),Z6012,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z6866 u44 44) u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,(R (R (R Z7157 u44 44) u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z4314,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),Z5229,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z282,Z3581,Z7507,Z282⟩,⟨Z1091,Z4519,Z1091,Z1091⟩,⟨Z1725,Z5475,Z1725,Z1725⟩,⟨(R u113 Z2512 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z486,Z3799,(R Z7651 u64 64),Z486⟩,⟨(R u8 Z1215 8),Z4936,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨(R u49 Z2693 49),(R Z6706 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z593,Z4104,(R (R Z7749 u44 44) u108 108),Z593⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨Z2067,Z6068,Z2067,Z2067⟩,⟨(R u62 Z2965 62),(R (R Z6952 u44 44) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z7243,Z88⟩,⟨(R Z957 u20 20),Z4367,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6430,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z326 u39 39),Z3641,(R Z7563 u64 64),(R Z326 u39 39)⟩,⟨Z1127,Z4568,Z1127,Z1127⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z506,Z3855,(R (R (R Z7672 u44 44) u64 64) u108 108),Z506⟩,⟨(R u93 Z1293 93),Z4978,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,Z5778,Z1961,Z1961⟩,⟨(R (R Z2781 u120 120) u126 126),Z6766,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4146,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5118,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2159 u44 44),Z6118,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3028 124),(R Z6991 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1021 84),Z4427,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1591 93),Z5293,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2398 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3679,(R Z7596 u64 64),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1147,Z4656,Z1147,Z1147⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6612,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z536,Z3884,(R Z7704 u64 64),Z536⟩,⟨Z1341,Z5011,Z1341,Z1341⟩,⟨(R u103 Z2008 103),Z5978,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),(R Z6828 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z767,Z4172,(R Z7816 u64 64),Z767⟩,⟨(R u124 Z1455 124),Z5147,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,(R Z6168 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3089 124),Z7027,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u61 61) u64 64),Z7132,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4220,(R Z7839 u64 64),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1490 93),Z5212,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6284,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,Z7372,(R u65 Z227 65)⟩,⟨Z1042,Z4488,Z1042,Z1042⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R (R Z2487 u80 80) u108 108),Z6520,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z455,Z3761,Z7639,Z455⟩,⟨Z1196,Z4916,Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5656,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2626,Z6660,Z2626,Z2626⟩⟩,⟨⟨Z564,Z4079,(R (R Z7734 u44 44) u108 108),Z564⟩,⟨Z1369,Z5063,Z1369,Z1369⟩,⟨(R u56 Z2042 56),Z6020,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),(R Z6877 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R Z7169 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z920 84),Z4326,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1506 29),Z5237,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z292,Z3589,Z7522,Z292⟩,⟨Z1102,Z4528,Z1102,Z1102⟩,⟨Z1737,Z5493,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6550,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z492,Z3821,(R Z7659 u64 64),Z492⟩,⟨(R u84 Z1228 84),Z4957,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1940,Z5719,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4122,(R (R (R Z7753 u44 44) u64 64) u108 108),(R Z612 u80 80)⟩,⟨Z1409,Z5102,Z1409,Z1409⟩,⟨(R u109 Z2110 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6968,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R Z7256 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),Z4378,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1557 29),Z5262,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z6440,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z343,Z3651,Z7570,Z343⟩,⟨Z1134,Z4594,Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5533,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z510,Z3868,Z7678,Z510⟩,⟨Z1310,Z4986,Z1310,Z1310⟩,⟨Z1965,Z5802,Z1965,Z1965⟩,⟨(R Z2785 u126 126),Z6774,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z714,Z4152,(R (R Z7798 u44 44) u108 108),Z714⟩,⟨(R u124 Z1443 124),Z5127,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2172,Z6130,Z2172,Z2172⟩,⟨(R u124 Z3032 124),Z6998,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R (R Z7325 u44 44) u108 108),Z141⟩,⟨(R u84 Z1025 84),Z4435,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6476,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z366 8),Z3712,Z7607,(R u8 Z366 8)⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨Z1831,Z5598,Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z6620,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z543,Z3950,Z7708,Z543⟩,⟨Z1347,Z5016,Z1347,Z1347⟩,⟨(R u103 Z2012 103),Z5988,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2835 u120 120),(R Z6838 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4196,(R (R Z7820 u44 44) u108 108),(R Z774 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5152,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2213 u44 44),Z6188,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7088 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41475 ok41475)
