import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s38711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 8781695104366632828964) (lf 57349)) (node (lf 125905424130181) (lf 85771571281948) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 1144052852273938462) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 140754333794312) (lf 1908841) (lf 1908841))) (node (node (lf 1188989884648439812) (lf 94568939913260) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7315234829) (lf 963870385479794742) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871693) (lf 864785691690139692) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723298000) (lf 747682760361295894) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961593105864873598982) (lf 123156241842206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740197) (lf 6715398554930970476572) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1044943975603830854) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 783720896249823262) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 9371864829330008408128) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 6789140486433576091660) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3375457) (lf 1153055657374416952) (lf 1335431)) (node (lf 100617059377319) (lf 138548129792030) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 918833291304992820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 7379454313395251101828) (lf 112159850332227) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468879) (lf 1144024266179592264) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929465358) (lf 1008900880974069804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 1130504672546062372) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697043081) (lf 123156577935456) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772698647) (lf 9297969746852769595420) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007691) (lf 9371810779537410097204) (lf 1007691) (lf 1007691)) (node (lf 115457101795695841518534718) (lf 1130534362313244752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253979) (lf 1008911876090257472) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 95662746484766) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 963880277192065096) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1153051256375050252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 819749699845537836) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1008918477992099916) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 1130494775464869902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 92369445961756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085524113) (lf 9371756733043346669614) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975162455) (lf 140754334023716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004465157) (lf 1144008871808172067) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 900805692616146972) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 8265105214304626065460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050849) (lf 1130534364192292972) (lf 17249050849) (lf 17249050849))) (node (node (lf 10551816850382935736334) (lf 1008918473160097859) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 918834384642424862) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 1144037459110920270) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 1008901983707070510) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 8264925065921484406828) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 140754333843470) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 1144000075715338268) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 900812294920405020) (lf 12282388627) (lf 12282388627)) (node (lf 16443482261) (lf 7527172397661583638574) (lf 16443482261) (lf 16443482261)) (node (lf 974965) (lf 140754334040102) (lf 974965) (lf 974965))) (node (node (lf 10537312389) (lf 864790095440904244) (lf 10537312389) (lf 10537312389)) (node (lf 101717107974313) (lf 9371909845535072895004) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353181) (lf 8265060179407863906358) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 140753864188020) (lf 3482023) (lf 3482023))) (node (node (lf 352291) (lf 1144031964036055126) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 1008916274136809502) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 1130504670667014152) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 7305739405685070168100) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3178833) (lf 9076861025044543668262) (lf 90119)) (node (lf 125906229436549) (lf 1144000076923781148) (lf 125906229436549) (lf 125906229436549)) (node (lf 1876169) (lf 900814494748966956) (lf 1876169) (lf 1876169)) (node (lf 15638241481) (lf 698140415009931276) (lf 15638241481) (lf 15638241481))) (node (node (lf 92918464454791) (lf 98966986424372) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460010125) (lf 900825488254632000) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 9371810775139363586092) (lf 15906611405) (lf 15906611405)) (node (lf 1990771) (lf 1130512368188047382) (lf 1990771) (lf 1990771))) (node (node (lf 79174434898054) (lf 139646432993310) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 783712102304301084) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 7379517383576880857140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050138345532) (lf 1071965573368102982) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237141) (lf 1144014371850010678) (lf 1237141) (lf 1237141)) (node (lf 2056381) (lf 900814488306286622) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 1144019866924728384) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 8707601870102859120652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 729663413244969092) (lf 3514795) (lf 9003056057440805912656) (lf 729663413244969092)) (node (lf 127005875314855) (lf 98967321968692) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 963870387090407478) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 1130534357749841932) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033287691) (lf 117657408553027) (lf 5033287691) (lf 5033287691)) (node (lf 7449468943) (lf 1135019265948090444) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412365) (lf 9298122878036193493036) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 1130517866685792292) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 819740899323330588) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 8265042163909842763828) (lf 1810635) (lf 1810635)) (node (lf 140204310257855) (lf 140754334384208) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 1144009971319816222) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 9298122893429356281928) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 6789140487533087719438) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 94567664304172) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028745) (lf 123156577386574) (lf 7047028745) (lf 7047028745)) (node (lf 9298226494919463764140) (lf 1130512367651176462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787531) (lf 864780749122306076) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362461229) (lf 819740897712521244) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 819750794927980590) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 936839992360697894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1243022086335799300) (lf 864786796906020910) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 7010591510958326464662) (lf 9371846795140289593372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 7379562420672666271798) (lf 6510321693) (lf 6510321693)) (node (lf 1157564759124213952) (lf 1108015261108060268) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 86441664369572064459407374) (lf 1144026466477916236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 1135007169977434142) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 129752774959212) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 6125057705276382412822) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 864790094165835828) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 7527082324569524437036) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 1130504671472320532) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046280383705464964) (lf 95662008287262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 9298059828740921819182) (lf 5839151175) (lf 5839151175)) (node (lf 974905) (lf 1130517868027969592) (lf 974905) (lf 974905))) (node (node (lf 30238650327059) (lf 963869282075697204) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703145) (lf 94569274638366) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 9298167919530025418806) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 6124958618387998687240) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 963882476215304222) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 1130517864806744072) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 7674737337554715590692) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3277139) (lf 9002947957855609290808) (lf 548883)) (node (lf 8412526040113556504708) (lf 98965710602270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358017413252) (lf 1008900885806055468) (lf 125358017413252) (lf 125358017413252)) (node (lf 7449976939) (lf 1130494775330652172) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 100065222352950) (lf 9731907717) (lf 9731907717)) (node (lf 846771849111306380) (lf 1008911879311720512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 8265042159511796252716) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 1062934734277804054) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667109314694) (lf 98967322124340) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 9371729701549977747484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794711) (lf 8264961099116549947444) (lf 794711) (lf 794711)) (node (lf 9445872513900345131196) (lf 1130538759688732742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416376969) (lf 918839888039215168) (lf 12416376969) (lf 12416376969)) (node (lf 2056383) (lf 1008900880973791262) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 9298167925027583557696) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 8707610877302113878028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 9076897090125446414440) (lf 2483101701)) (node (lf 127005338427527) (lf 112161461502028) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789254) (lf 900825489865244736) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127639725) (lf 1130538755796418572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 138549405024380) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 138548129792078) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 6715425586424339398702) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135041812513980596) (lf 1062939680268189732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422740499) (lf 900814488306286627) (lf 3422740499) (lf 3422740499)) (node (lf 93696104703966975552176150) (lf 7379562406379015110684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 7896125296833490157620) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 1130534363923857512) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164980977407000588) (lf 963880282359513160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 918833285130780702) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1008918473160114252) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 8781388847497343172622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 1144008873016803372) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035271) (lf 1135030262674980960) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538450182190) (lf 1130531059349127182) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 86321394720901) (lf 918820090991370268) (lf 86321394720901) (lf 86321394720901)) (node (lf 20401618988) (lf 85767141703708) (lf 20401618988) (lf 20401618988)) (node (lf 1728659) (lf 9371765740242601426990) (lf 1728659) (lf 1728659)) (node (lf 135805189939383) (lf 1062940781927301158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 918829992434565166) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 8265006136212335362102) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 140754334613612) (lf 3219847) (lf 3219847))) (node (node (lf 15101075613) (lf 123151745400867) (lf 15101075613) (lf 15101075613)) (node (lf 4362592287) (lf 105558351282206) (lf 4362592287) (lf 4362592287)) (node (lf 2007269) (lf 1130481580922486792) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 8560027923010472411158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 89620667826204) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 963869285968166964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052440094493458444) (lf 9371756731943835041836) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040927441) (lf 1062934734143586324) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 105564055535646) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 7379472334386467536924) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 8265060175009817395246) (lf 7986667543) (lf 7986667543)) (node (lf 860217) (lf 1130533261190987832) (lf 860217) (lf 860217))) (node (node (lf 47832446984199) (lf 1135006073083625524) (lf 47832446984199) (lf 47832446984199)) (node (lf 864792845495992488) (lf 105564391079966) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054815) (lf 7896107289032050409536) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 8560181037701221892104) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 92369446895644) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 117653516173342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 9076689887159191650340) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1153049060304551992) (lf 1204357)) (node (lf 10847144912193109418018) (lf 112159850332190) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 56630687948871) (lf 918829992770109486) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1130512367516958732) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342585993) (lf 109962102702152) (lf 11342585993) (lf 11342585993)) (node (lf 8707709974640019669132) (lf 109960827093064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 7896125292435443646508) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 1130538756467507222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 109962438402120) (lf 9731956873) (lf 9731956873)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 7527136372163099492404) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1130531063778312272) (lf 2089087) (lf 2089087))) (node (node (lf 1515657) (lf 963875884313002048) (lf 1515657) (lf 1515657)) (node (lf 1400987) (lf 819750793317302302) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 7896125307828606435400) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 8560181039900245147660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 138549740568700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 1008916278968844360) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 1130485979371716622) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888523) (lf 89620666892316) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 1144031962760986710) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 810743595673223214) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800663) (lf 1098968479434702884) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161436819) (lf 963864889196724268) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 963869282075787316) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 1130538761970434152) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10537312397) (lf 1144024267454660680) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 1135006070465789982) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 9371954907919625748556) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1153035863346249742) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 900815592649981998) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012041) (lf 6715398563727063498796) (lf 15638012041) (lf 15638012041)) (node (lf 17114718443) (lf 1098963530759962638) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479126669) (lf 1008895937198424092) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031301390908245950482) (lf 1144000075715035164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007251) (lf 7896071250339426730030) (lf 2007251) (lf 2007251)) (node (lf 1112522164304265398) (lf 1098969578946330662) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925125) (lf 1135002774548742190) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 1134992876326469660) (lf 3825655861) (lf 3825655861)) (node (lf 2072797) (lf 7896107283534492270646) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 1130538762373087342) (lf 3318163) (lf 3318163))) (node (node (lf 123158188490896) (lf 1008923975214694486) (lf 123158188490896) (lf 123158188490896)) (node (lf 8523341879) (lf 1144019866924613662) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1130493675550572552) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 11275468835) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 864791193677463606) (lf 7315234859) (lf 7315234859)) (node (lf 12249124504285802504204) (lf 9297978762848117375020) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 17248919761) (lf 1130538756333289492) (lf 17248919761) (lf 17248919761))) (node (node (lf 43433863667727) (lf 112155286855710) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1135002771931119662) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1130538758749208632) (lf 2072827) (lf 2072827))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 1007677) (lf 117659019165726) (lf 1007677) (lf 1007677)) (node (lf 15101321431) (lf 918839882334961728) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 7305550241306580729868) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 819740903752515612) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559293) (lf 1008923970718318622) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 1130537656016338952) (lf 16577781959) (lf 16577781959)) (node (lf 3375437) (lf 8781587017975575740452) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 9076843009546522525732) (lf 90117)) (node (lf 99517413499013) (lf 963856091828633628) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 783720904437121068) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 698136016963354636) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 145140366778374) (lf 94567664214060) (lf 145140366778374) (lf 145140366778374)) (node (lf 59926403915789) (lf 1008906381753581622) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 7896071249239915102252) (lf 15906513101) (lf 15906513101)) (node (lf 140753462198480) (lf 1130494776001740822) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96216999387275) (lf 123151745310750) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 7084333436405832597532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951430) (lf 9371954891426951331886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675347548) (lf 1130531063107223622) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145171) (lf 1008906378532118582) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 810742494416699422) (lf 1548467) (lf 1548467)) (node (lf 6510321745) (lf 963875879145553984) (lf 6510321745) (lf 6510321745)) (node (lf 3277077) (lf 7305649320498383061004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1153056756886061112) (lf 1204363)) (node (lf 96218610196615) (lf 139647641436190) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 1008905283852566580) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478797) (lf 1062934733606715404) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1138699) (lf 10939924558) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 112159850348620) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644899552838074382) (lf 1135001672419491884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980549875) (lf 891802896575283236) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026940557) (lf 123156577386563) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508519) (lf 9371756723147742019612) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 7527172400960118521908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 1130537660848177232) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286299) (lf 1135012670153392192) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 963865983540641822) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1008916274136858696) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 6051198666989325418510) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 864785696119324716) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047094345) (lf 1135019267558703180) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 828747553117241358) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797121270128132100) (lf 810737553593761820) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260750) (lf 774704900767727644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027399313) (lf 7084369475098456277038) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 1130504672680280102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243008891726479364) (lf 1144008871808360492) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642742935) (lf 7896107269240841109532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 9298167918430513791028) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 1099008061853302892) (lf 17249050817) (lf 17249050817))) (node (node (lf 10551960965571011592206) (lf 1135019264605519907) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091061) (lf 100060793061406) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 9298167937122211463254) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 9076626827968315326484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 3154468875) (lf 1135002773273673774) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 9297942734051098345516) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 738675560972320788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552966797) (lf 11275624478) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 1008898685977493532) (lf 16308953267) (lf 16308953267)) (node (lf 2007189) (lf 900815588220796974) (lf 2007189) (lf 2007189)) (node (lf 7986913337) (lf 891813891691561016) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147990677) (lf 864790088998453300) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 9298077847537477845046) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 140754334679156) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 1144031961552699459) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 1135017065582231582) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 891797947497889800) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 7674674287159932289060) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 1153052357631524902) (lf 548871)) (node (lf 6641602578041397330052) (lf 11275468830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646725) (lf 918828893258481708) (lf 1646725) (lf 1646725)) (node (lf 15638241449) (lf 738675560435449868) (lf 15638241449) (lf 15638241449))) (node (node (lf 110510650499207) (lf 98965710725172) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 918839886764146752) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 7527172396562072010796) (lf 14832738445) (lf 14832738445)) (node (lf 7986896979) (lf 936833944711200790) (lf 7986896979) (lf 7986896979))) (node (node (lf 783705509597364358) (lf 94569275613228) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025317) (lf 7895990175650529263644) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553853078) (lf 7527091336166825705524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 1130534361642156102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416376981) (lf 900825483422728227) (lf 12416376981) (lf 12416376981)) (node (lf 1564851) (lf 918828887084204062) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 8265105220901695832128) (lf 17248821469) (lf 17248821469)) (node (lf 3211543) (lf 9002749775282748817420) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3539297) (lf 9076843033735778336848) (lf 1089541)) (node (lf 127004935774343) (lf 100066833596470) (lf 127004935774343) (lf 127004935774343)) (node (lf 126458200129735) (lf 1008906383364194358) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726093) (lf 1098963530625744908) (lf 15906726093) (lf 15906726093))) (node (node (lf 9597722763) (lf 123154966773795) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 1144026465202847820) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 9298167914032467279916) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 1044925283906158628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 7896026204447548293148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 9298059832039456702516) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 1062977065811017832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33537050976269) (lf 109956397858851) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 819754091852234782) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 9298167929425630068808) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 7305649321597894688782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 101716168319113) (lf 963864887921655852) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399367) (lf 1008923975550238806) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 936833944174329870) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 95118293049483) (lf 95118293049483)) (node (lf 167130062766124) (lf 864776894657314844) (lf 167130062766124) (lf 167130062766124)) (node (lf 12470512451469747699730) (lf 7896026214343152943150) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310323415) (lf 1130517866820010022) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312403) (lf 900815587817930787) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 918820091125661724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 7527136373262611120182) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1108015258960576620) (lf 3162371) (lf 3162371))) (node (node (lf 1286289) (lf 1144026463994478659) (lf 1286289) (lf 1286289)) (node (lf 1564735) (lf 1144014369366392862) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 698134917183275016) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 6789140491931134230550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 900818891184865332) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 810742496161595436) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936173) (lf 1130512368053829652) (lf 17248936173) (lf 17248936173))) (node (node (lf 7527046286980976582794) (lf 98966985670686) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579237) (lf 6641602571436743295004) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151127) (lf 9371846805035894243374) (lf 5839151127) (lf 5839151127)) (node (lf 958569) (lf 1044936279022436408) (lf 958569) (lf 958569))) (node (node (lf 47830836371475) (lf 1008905279020367907) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 95668786282526) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 7674584199774221926408) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1008918473160097822) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 1044920334828765192) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 9076734934150581715000) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 100065222246430) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135001675372658732) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 828747552983023628) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 105564056191040) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 1135012668878323776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 9298059827641410191404) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 1071941933532561430) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 100066832859171) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 6715425576528734748700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712777) (lf 9297978767246163886132) (lf 712777) (lf 712777)) (node (lf 9445872513900345000124) (lf 140750777180230) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220745) (lf 918839882200670272) (lf 1220745) (lf 1220745)) (node (lf 1466539) (lf 1135001672419213342) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 9371954901322555981888) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 1153012773467504652) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 9076870070726705397868) (lf 1409392645)) (node (lf 127005875298439) (lf 11275468878) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121478) (lf 1008911880922333248) (lf 126458200121478) (lf 126458200121478)) (node (lf 130307900154029) (lf 140747891376140) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 138548129792067) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 139647641436238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256791060552) (lf 7084360467899201519662) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023543) (lf 1130533259848810532) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 900814494413422636) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 7527136358968959959068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 8265060178308352278580) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 1099005862830047336) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 963880277192015939) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 98961281417246) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 9076536752677232869390) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 810743600102408238) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 1144037461929738336) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 1062934733740933134) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95117487743109) (lf 85767142006812) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 963856087935860764) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 7379562416274619760686) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365782) (lf 1130533259983028262) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10537312389) (lf 95668451000366) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 9371864809538799108124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 9298023804341949300790) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1099009161364930670) (lf 3227907) (lf 3227907))) (node (node (lf 1581201) (lf 123151745400899) (lf 1581201) (lf 1581201)) (node (lf 8523358271) (lf 963875879145439262) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 698140414741495816) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 9076536757075279380502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 85771571191836) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1008905282241953844) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 7084369473998944649260) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936145) (lf 1130533258775068692) (lf 17248936145) (lf 17248936145))) (node (node (lf 43432789794827) (lf 105557613084702) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 9298077843139431333934) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862825528) (lf 1130534360702631992) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10256632915856606773254) (lf 1135006070465912884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516157) (lf 109962437656606) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 8265042170506912530496) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 8560226073697495678984) (lf 3195149) (lf 3195149))) (node (node (lf 10773348923200854310916) (lf 774704907478728732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575609) (lf 123151745400862) (lf 12953575609) (lf 12953575609)) (node (lf 16577847527) (lf 1071941932593037320) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1153030367264423972) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 9076861034940148318264) (lf 1335429)) (node (lf 10847144907794593103878) (lf 9664315422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834057990151) (lf 95668786544686) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 936833944040112140) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490069641) (lf 109960827043907) (lf 13490069641) (lf 13490069641)) (node (lf 1062952877763625100) (lf 963880281084444744) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 8265060173910305767468) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 140754333909014) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 112161461657676) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 810733700068573212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 864790089736650804) (lf 761931) (lf 761931)) (node (lf 14093884496544902529086) (lf 1062963871671484496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101165137297544) (lf 963875879145463872) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056363) (lf 864786790262095902) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 8265060189303468556360) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 1153030365653811212) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 139649252196478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 1135017068535447624) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484301) (lf 738675560569667598) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143932939) (lf 85766403506204) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458745999) (lf 1135030261064368224) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 7896017207143898185774) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 1130537657895387172) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1008900880973791267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1008905279020580916) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 140753058881640) (lf 17249067233) (lf 17249067233))) (node (node (lf 14832345229) (lf 1144024264971190339) (lf 14832345229) (lf 14832345229)) (node (lf 12953559197) (lf 1144013269854748702) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 9372081008709192351820) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 9076861011850404134926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 918829991159496750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747592) (lf 7084333445201925619756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943791) (lf 1107970730014720014) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552868493) (lf 1008892084880957468) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 783718704608559132) (lf 12282405043) (lf 12282405043)) (node (lf 1728661) (lf 8265006131814288850990) (lf 1728661) (lf 1728661)) (node (lf 1144050110474928310) (lf 1130537658029604902) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1220741) (lf 1144009973803499566) (lf 1220741) (lf 1220741)) (node (lf 4362543159) (lf 1144000075715428380) (lf 4362543159) (lf 4362543159)) (node (lf 1810589) (lf 8265042165009354391606) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 140753461534830) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 1008923970718318659) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 918844280247222302) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 747682759421771784) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 7674593222366639472676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 145136138895364) (lf 11275624592) (lf 145136138895364) (lf 145136138895364)) (node (lf 59926403964941) (lf 900819990696493110) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432139) (lf 9371765739143089799212) (lf 14027432139) (lf 14027432139)) (node (lf 17248886993) (lf 140747891441684) (lf 17248886993) (lf 17248886993))) (node (node (lf 9961448981879698046982) (lf 5235040286) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 9297933718055750565916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 8265105211006091182126) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 140754334187576) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 963870386754863158) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 123156577386526) (lf 516147) (lf 516147)) (node (lf 17114603743) (lf 7896125303430559924288) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 8707502790911056789516) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 864776900026302492) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559289) (lf 1135024762163740702) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 1107970729612066824) (lf 16577781927) (lf 16577781927)) (node (lf 3391821) (lf 9002947946860493013028) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 9076861023945032040484) (lf 155653)) (node (lf 125906229502117) (lf 1008892088102420508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679561) (lf 810742502201393196) (lf 1679561) (lf 1679561)) (node (lf 15638257865) (lf 698139315498287116) (lf 15638257865) (lf 15638257865))) (node (node (lf 145140366778372) (lf 95668451541038) (lf 145140366778372) (lf 145140366778372)) (node (lf 90673421238057828838834188) (lf 1135007171320184886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432077) (lf 8265006130714777223212) (lf 14027432077) (lf 14027432077)) (node (lf 140753462165712) (lf 1130504671606538262) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 96216999387271) (lf 138549404860446) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573477) (lf 7379481341585722294300) (lf 134702322573477) (lf 134702322573477)) (node (lf 999917328870719638) (lf 9372080992216517935150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050675347516) (lf 1062958374113345606) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145159) (lf 1135007172595253302) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 819749693805658142) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1008911876090347584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293461) (lf 7674584201973245181964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3473761) (lf 8560226107782356140102) (lf 1335435)) (node (lf 127005338443943) (lf 94569275457580) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 900819992307105846) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 1130533258238197772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 9664315459) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 963882480107700300) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 1144008871808450604) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 1130512369127571492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026940553) (lf 138549740724348) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 900818886755680308) (lf 1827037) (lf 1827037)) (node (lf 141304358953151) (lf 1130538760359821392) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269907) (lf 1135012667535679552) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1008901980485435422) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1135017065582280776) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 6051207674188580175886) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3342703) (lf 1155205) (lf 1155205)) (node (lf 101716168335497) (lf 900814493138354220) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416009) (lf 1144026466813460556) (lf 5436416009) (lf 5436416009)) (node (lf 130307497500845) (lf 1130504671069667342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 783712100156686364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 7379517380278345973806) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421719) (lf 891803996086911014) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1243022086335799314) (lf 810743593928343587) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 135802505322663) (lf 8265042150715703230492) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 9371954894725486215220) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 1130537662727225452) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960982613777399830) (lf 1135019267223158860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 963870381587218462) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 9371954913417183887446) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 9076861015148939018260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 1144009972528431150) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 7084360466799689891884) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 1130493676355878932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6346382602072256233604) (lf 94568939094046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308920467) (lf 1134999475544096796) (lf 16308920467) (lf 16308920467)) (node (lf 134155184259220) (lf 7896107279136445759534) (lf 134155184259220) (lf 134155184259220)) (node (lf 974953) (lf 1130512370469748792) (lf 974953) (lf 974953))) (node (node (lf 12147925125) (lf 918833290969448500) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 9371954881531346681884) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 1008906378532208694) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 140754334695542) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 1144024264971190302) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 1130512367248523272) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 8707691955289546227748) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 1153055656166457382) (lf 155659)) (node (lf 8412490009117514285188) (lf 94567664025630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1876173) (lf 94569274916908) (lf 1876173) (lf 1876173)) (node (lf 15638012073) (lf 1130493675819008012) (lf 15638012073) (lf 15638012073))) (node (node (lf 11342520455) (lf 100065222246435) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 105562780581952) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 900814488709169196) (lf 15906480269) (lf 15906480269)) (node (lf 16577896691) (lf 1044920335768289302) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667176464522) (lf 94569274826796) (lf 95667176464522) (lf 95667176464522)) (node (lf 103915996881045) (lf 8264925057125391384604) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 819754093462863924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 1130537660177088582) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237129) (lf 900825489529700416) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 94563234840606) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 9298122889031309770816) (lf 17248821457) (lf 17248821457)) (node (lf 3277079) (lf 1153011673955860492) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9076861048134287851600) (lf 872488965)) (node (lf 100617059360903) (lf 105564391735360) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 1135007172930797622) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906726061) (lf 1130537656284774412) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 123156242235488) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 117657408553038) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 9371954890327439704108) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549813) (lf 1130531060825522212) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422724115) (lf 810742495423397932) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 9371846808334429126708) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 1130533264412213352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51129237020685) (lf 109962102161480) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074909) (lf 864790088797028382) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 9372081006510169096264) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7674584203072756809742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 1008900884195442732) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 1135024765116842070) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 1130517865209397262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 112710479093899) (lf 112710479093899)) (node (lf 20401471532) (lf 900805692213149724) (lf 20401471532) (lf 20401471532)) (node (lf 1761491) (lf 8264961095818015064110) (lf 1761491) (lf 1761491)) (node (lf 140204310323383) (lf 1044926383417786406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 900815593925050414) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 864791189248278582) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1130538762238869612) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 117658683621454) (lf 1581213) (lf 1581213)) (node (lf 4362592311) (lf 900825483422728222) (lf 4362592311) (lf 4362592311)) (node (lf 1941733) (lf 1130480481410842632) (lf 1941733) (lf 1941733)) (node (lf 3391797) (lf 7305649325995941199894) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 98966985793588) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 918833289694380084) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960209) (lf 1044920335634071572) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980775231620) (lf 100066497314846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 6715389547731715719196) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667591) (lf 918829986730311726) (lf 7986667591) (lf 7986667591)) (node (lf 7852597305) (lf 1130531062167699512) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832446984211) (lf 1008905283517022260) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622761) (lf 98967321215006) (lf 12416622761) (lf 12416622761)) (node (lf 6376054863) (lf 7527172407557188288576) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 8707601867903835865096) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1135019264605519902) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1130531058946473992) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 8781541981979301953572) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 9003056044246666379320) (lf 1106053)) (node (lf 30239724199943) (lf 105562780467230) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 819750800967778350) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 1130504670935449612) (lf 7449960523) (lf 7449960523))) (node (node (lf 11342520453) (lf 105562780491840) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 1144019868133081152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 9371846803936382615596) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 1130534358420930582) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 100066833752118) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794697) (lf 9371765743541136310324) (lf 794697) (lf 794697)) (node (lf 9445872513899808129212) (lf 140754334302278) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1515669) (lf 105558351282211) (lf 1515669) (lf 1515669)) (node (lf 1466523) (lf 1144008871808172062) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 9372081002112122585152) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 8707691942095406694412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 9076897092324469669996) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 117659019640918) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 109962437705800) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 140754333827084) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 139648916652158) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1008923973939626070) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556937) (lf 7379508373079091216430) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800691) (lf 1071946881670430756) (lf 8523800691) (lf 8523800691))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 864776895597117468) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 9298077846437966217268) (lf 1826971) (lf 1826971)) (node (lf 17249067261) (lf 1130537662458789992) (lf 17249067261) (lf 17249067261))) (node (node (lf 10478164998020038606860) (lf 1008916274136809539) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 963869282075574302) (lf 8389107741) (lf 8389107741)) (node (lf 1089999768121016482) (lf 9298122895628379537484) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3260711) (lf 1153012773601722382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 819750799357165614) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638077641) (lf 1144052855092527228) (lf 15638077641) (lf 15638077641)) (node (lf 13503584176538449985582) (lf 1071941932995690510) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112709673787525) (lf 963859940924637212) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 1008892084880654364) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 7527136368864564609070) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365750) (lf 1071947981182058534) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12147990677) (lf 1008901984982138926) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 963856087936253980) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 9371810780636921724982) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 1130537662861443182) (lf 3260675) (lf 3260675))) (node (node (lf 1843345) (lf 138546787237955) (lf 1843345) (lf 1843345)) (node (lf 4228309039) (lf 1008911876090232862) (lf 4228309039) (lf 4228309039)) (node (lf 1876133) (lf 1130485978969063432) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 9076626829067826954262) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 10939924510) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 1135006071808557108) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114947084) (lf 819749695416352812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919785) (lf 1130534358286712852) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603750407) (lf 109955995164702) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 774704903049543708) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 963865983540903982) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 1098979474550980664) (lf 1024123) (lf 1024123))) (node (node (lf 10256777031044682629126) (lf 1144013272338382900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499763) (lf 112161460944926) (lf 499763) (lf 499763)) (node (lf 6375989279) (lf 9298059838636526469184) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 9076861008551869251592) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927598900822020) (lf 783712106733486108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559295) (lf 138546787237918) (lf 17248559295) (lf 17248559295)) (node (lf 16040911047) (lf 1130534357481406472) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 8560226089090658467876) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1153051259327840312) (lf 1138823)) (node (lf 10847144912192639614982) (lf 117657408552990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 963865989043896366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1130517865075179532) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261177481) (lf 112159850332195) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 1008916277358231624) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 9298077842039919706156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566579) (lf 747687708499165220) (lf 8389566579) (lf 8389566579))) (node (node (lf 14026940559) (lf 11275624526) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 8265006135112823734324) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 1130533262801600592) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 1008911876090232867) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 900815587817930782) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 9298077857433082495048) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 1153049057351761932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 783720902826508332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 1144024267790205000) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 1130493675953225742) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740957888517) (lf 92369916755996) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780147877691534) (lf 1144037460319125600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 8264952088618760306734) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 1107975678689460260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9371810766343270563868) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1135006070466002996) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 140754334580840) (lf 17249067201) (lf 17249067201))) (node (node (lf 8117414155484147122316) (lf 963882481382768716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 864791188308672542) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 1008923970718318670) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 1153052356020912142) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 95667175931950) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 7379481350381815316524) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 1130538755930636302) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049477) (lf 1134996726765027356) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 810740302372831260) (lf 12148170899) (lf 12148170899)) (node (lf 2007261) (lf 9298023799943902789678) (lf 2007261) (lf 2007261)) (node (lf 9372058511608756486326) (lf 1107976778201088038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1482901) (lf 819754099167117364) (lf 1482901) (lf 1482901)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 9298059833138968330294) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 140754334629998) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 1135024764781297750) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 109956397858846) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 1130494775062216712) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 8781397866791225835556) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989884648439812) (lf 11275468867) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3020201997) (lf 918834389206007862) (lf 3020201997) (lf 3020201997)) (node (lf 15906480331) (lf 7379562415175108132908) (lf 15906480331) (lf 15906480331)) (node (lf 1153052362330144976) (lf 140754333892628) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9961593105863866925062) (lf 117658683621406) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 9371720694350722990108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 9298122879135705120814) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 936857584546742342) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 963870381587324982) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 138549740404766) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 8265060184905422045248) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 900805697045331996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 1135030259721961502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1130538755527983112) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 9076734923155465437220) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3539279) (lf 1153055656032239652) (lf 548869)) (node (lf 125905692565637) (lf 1134992877669023772) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758963845) (lf 819749701456150572) (lf 13758963845) (lf 13758963845)) (node (lf 15638257833) (lf 1130484879725854732) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907719) (lf 95667175841838) (lf 9731907719) (lf 9731907719)) (node (lf 95119232770189) (lf 1144014370574942262) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9298023798844391161900) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753327947984) (lf 891797948437413910) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 783705509597364358) (lf 139648916504606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 7527055294175667142684) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 7084369478396991160372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675216444) (lf 1130533262130511942) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963870385950048390) (lf 1135007169977540662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548443) (lf 864785690750451742) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1135012667535769664) (lf 17248821471) (lf 17248821471)) (node (lf 3326229) (lf 8560027917512914272268) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3490145) (lf 9076861042636729712710) (lf 1335443)) (node (lf 100616656707719) (lf 95668787085358) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007083520135) (lf 100066833055798) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429720636300764741676) (lf 1071941932861472780) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2885804043) (lf 117658684096598) (lf 2885804043) (lf 2885804043)) (node (lf 7449468967) (lf 1008918476381487180) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 8265105209906579554348) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662517) (lf 936838892849070116) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 139649252352126) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633258007) (lf 7527091322972686172188) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 7896107282434980642868) (lf 1810643) (lf 1810643)) (node (lf 141304358887647) (lf 140751448268880) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1135002771930857502) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1144024264971239496) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 6125057700878335901710) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 918828891647868972) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 117659019165774) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 891797947900542990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743115) (lf 819740898585133084) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 810733698323562524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 7527091332868290822190) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204310421687) (lf 1130512369261789222) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1243022085866012676) (lf 864786790262095907) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 9372080995515052818484) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 1108015258624950299) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960982613777399822) (lf 1135019264605519939) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 1008906378532012062) (lf 16980091053) (lf 16980091053)) (node (lf 1908965) (lf 9372081019704308629600) (lf 1908965) (lf 1908965)) (node (lf 3195187) (lf 1153055654958497812) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 819754097892048948) (lf 11611234443) (lf 11611234443)) (node (lf 128656552321162) (lf 7379508371979579588652) (lf 128656552321162) (lf 128656552321162)) (node (lf 1144045712696983726) (lf 1130494775867523092) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7526974222789667537028) (lf 95668450738206) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 1144006674798854172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 8265042160611307880494) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 936849887965347896) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9372080982320913285148) (lf 12416639145) (lf 12416639145)) (node (lf 6510338127) (lf 8265105215404137693238) (lf 6510338127) (lf 6510338127)) (node (lf 3383707) (lf 1152998479547695112) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 1135030259721961539) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 112155421147166) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 936833943771676680) (lf 7986798631) (lf 7986798631)) (node (lf 3506497) (lf 9076626836764408348708) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3195219) (lf 8560226100085774745656) (lf 286731)) (node (lf 8412526037914533249156) (lf 95667175669790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679493) (lf 963864889532268588) (lf 1679493) (lf 1679493)) (node (lf 1049465172316979368) (lf 747682759690207244) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004103) (lf 100066498052150) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884109) (lf 963875883037933632) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 7896107278036934131756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 1130531059885998102) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667176464518) (lf 95668787241006) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702322458773) (lf 9297942725255005323292) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 7896026217641687826484) (lf 6510272585) (lf 6510272585)) (node (lf 9445872513900345131228) (lf 1107994370387132486) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1515671) (lf 918839882200645667) (lf 1515671) (lf 1515671)) (node (lf 1564827) (lf 963864884028997662) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 9371909865326282195008) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 9076861061328427384936) (lf 1409359877)) (node (lf 127005875364007) (lf 109962438246472) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 1144014372185554998) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127639757) (lf 1107970729880502284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 123154966773827) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 123154966773838) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252525640) (lf 9372080991117006307372) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443547829) (lf 1062939682415673380) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 864785690750451747) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 918833285265195060) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 1071984265065775208) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478020865789331144716) (lf 109956397858883) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 900818886352863262) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 963882476215320652) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8560027918612425900046) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1135001673762045996) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512009) (lf 1144031964371599446) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 1044920335231418382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835723) (lf 918823944650850332) (lf 112711552835723) (lf 112711552835723)) (node (lf 20401618990) (lf 918820090991067164) (lf 20401618990) (lf 20401618990)) (node (lf 1990867) (lf 9297978763947629002798) (lf 1990867) (lf 1990867)) (node (lf 140204310192311) (lf 1130531060959739942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220755) (lf 918829986595848227) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 8265060165114212745244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 7896071254737473241142) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 140753327317100) (lf 3195139) (lf 3195139))) (node (node (lf 1843357) (lf 117653516173379) (lf 1843357) (lf 1843357)) (node (lf 4362592303) (lf 918839882200645662) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 698136016694919176) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 7674584207470803320854) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 105564055560256) (lf 13355835527) (lf 13355835527)) (node (lf 15771984011) (lf 98965710815284) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285802504266) (lf 9297969755648862617644) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17248936169) (lf 1130531059751780372) (lf 17248936169) (lf 17248936169))) (node (node (lf 7527046286980976582788) (lf 100060054863902) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864371) (lf 7084324429206577840156) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839052823) (lf 7896125293534955274286) (lf 5839052823) (lf 5839052823)) (node (lf 958521) (lf 1062950677531951160) (lf 958521) (lf 958521))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526441) (lf 100066832859166) (lf 12953526441) (lf 12953526441)) (node (lf 8523604055) (lf 900825483825446976) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 10773132750418740527108) (lf 85771570888732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592313) (lf 1144026463994478622) (lf 4362592313) (lf 4362592313)) (node (lf 15638257863) (lf 1062934733338279944) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 9002902910864219226148) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 9076843020541638803512) (lf 1138821)) (node (lf 10846928735012479320070) (lf 109960827043870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435608825863) (lf 900815594260594734) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040960235) (lf 891797947766325260) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 109960827043875) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763674252) (lf 918844284810657864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 918828887218683948) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1107970730551590934) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 105564391891008) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 7379508363183486566428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 189122443133000) (lf 7379562419573154644020) (lf 189122443133000) (lf 189122443133000)) (node (lf 9335178535360133824700) (lf 1044949473161969744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416360585) (lf 105558351306816) (lf 12416360585) (lf 12416360585)) (node (lf 2056371) (lf 810743593928343582) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 918844280381472840) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 1153022669072302092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 1153056760375722092) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 123156577779808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436416071) (lf 963880282695057480) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 698140415144149006) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 139647641436227) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 1135024763506229334) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 7527082325669036064814) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 1130534359360454692) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 94568939372588) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7896071240443822080028) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 9371864822732938641460) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 1108013062084804712) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 85837127663780156267462668) (lf 1135017065582231619) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 1008905279020367902) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7674674275065304383502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 864786795630952494) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027399305) (lf 6641611587432091074604) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538181550126) (lf 1130534357884059662) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293082253) (lf 963856087936163868) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 1134992876326076444) (lf 3691405331) (lf 3691405331)) (node (lf 16309182611) (lf 864786791201767470) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280234678) (lf 1130534359494672422) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1286293) (lf 1008901980485607470) (lf 1286293) (lf 1286293)) (node (lf 35737953558581) (lf 1008892084881047580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810637) (lf 900819986267308086) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 1108016360619688046) (lf 3293443) (lf 3293443))) (node (node (lf 1843393) (lf 139646433083459) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 1135012667535654942) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 738675560167014408) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 9076861016248450646038) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 9664225310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 1144013271063314484) (lf 3020251149) (lf 3020251149)) (node (lf 12249124504285601153036) (lf 8264961094718503436332) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906709713) (lf 1130537656821645332) (lf 15906709713) (lf 15906709713))) (node (node (lf 43432789794823) (lf 112161125400606) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864341) (lf 7895981168451274506268) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1008901980485697582) (lf 135804116164807) (lf 135804116164807)) (node (lf 1040507) (lf 1130537659237564472) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238822162438) (lf 1144013269854871604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499739) (lf 11274928158) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 9371846814931498893376) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 5534662810227242549260) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 810733704497758236) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559225) (lf 139646433083422) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 1098963530357309448) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 8707800041680603316260) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 9076897063737167347768) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 123154966773790) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1008901985317683246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1044920335097200652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 112161125957708) (lf 13490266249) (lf 13490266249)) (node (lf 3154468903) (lf 1135017066924834888) (lf 3154468903) (lf 3154468903)) (node (lf 100948774286038799349235726) (lf 963864884029276204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566565) (lf 1130494776941264932) (lf 8389566565) (lf 8389566565))) (node (node (lf 9731940489) (lf 123156577386531) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796951) (lf 8264952078723155656732) (lf 31339772796951) (lf 31339772796951)) (node (lf 778267) (lf 9298023803242437673012) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 1071971070926241872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 1008911880586788928) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 918829986595848222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 9371864833728054919240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3162479) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 810742500590780460) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528713) (lf 963882481718313036) (lf 4899528713) (lf 4899528713)) (node (lf 15906480301) (lf 747682759824424974) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143932933) (lf 774708756574732316) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 1144052853481914492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 9297969756748374245422) (lf 15101206729) (lf 15101206729)) (node (lf 65428660084791) (lf 140748495478820) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29139004465171) (lf 1135001675037114412) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 7527172387765978988572) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1144013269854961716) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 1071986464089030764) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 34636696838159) (lf 1008918477656555596) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 900819985864507422) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 1135030259721961550) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 7305649324896429572116) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 963865987433283630) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 783720898397323308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 140747891392526) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093893) (lf 1144003926019784732) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 819747501627588636) (lf 16308936883) (lf 16308936883)) (node (lf 1810581) (lf 9371810776238875213870) (lf 1810581) (lf 1810581)) (node (lf 7986913385) (lf 1130538757541249062) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339626117) (lf 864790088797028387) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 9298122869240100470812) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 9371846809433940754486) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 1130538762775740532) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 963880277192015902) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 828747552714588168) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 94567664025635) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7315234853) (lf 100065222443062) (lf 7315234853) (lf 7315234853)) (node (lf 13758980237) (lf 7527136367765052981292) (lf 13758980237) (lf 13758980237)) (node (lf 140753462198504) (lf 738675561106538518) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9961593105864873598986) (lf 117653516083230) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568025198314593337364) (lf 6641611578635998052380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 9371909855430677545006) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 1130517868967493702) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 1008906378532012067) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 139649252048926) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 139653010940118) (lf 9298077853035035983936) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178773) (lf 6789077436038792790028) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 918820095554846748) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 1144037459110920222) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 140747891343368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539277) (lf 1153035864822644772) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p38711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c42140858bce4482041c08300020212892cff5217e44928d2c1951f81468e3c8879aa34309b41cf5125a24a3fd28cfc1df0bd20872869c5f121a546560ef8321043a46543d751259fd201548cc8fe3233e3f6c0f385f1048e08ec19d9124a33f3fa42f481df00aa020c3b7881f0f6e086c153919d9ff219bc7ff519b854a086a8ccc05507fe1ba437780831ffe3ff47fd87710ede17b434687df103e1fd43db91991fb6466c1a38fcf09de10842f0866f1ff1466e1ff86d92272139c7fc85e1084146661ff81df0bd20874210831d09ce1b628cbc29d022144967fe91252321465642787690105464e3f9918d043546461ff85e509da10828c7c0490335463640f87b6a31716bc3335189a1e620c28c3c2a70435142e306845a8a131424297850aa30b01d48515183899a141a8c0c68d0ba216d28bfc1931f8145f61949166a2f700c40168f84a2f345843f851778bca13d42105175906e02048b9c81f0edd0d462fc806908610d3e1a7838b06a145c62e2860ea2df015c0528012a2cf077c8b3516d8f661df6424877ca2d7077c10d9169a22202028b3c5dd00ba08728b2c1df02560c8410e916382ee1ed48b0c8410f19457e037842ea2bb07f418dc165062f0c6c1c18316a2b7068437b856907be1c7482381c4a12701d4849515982ae156c2725157a2aa347c1d98c64a2ab0ea41d183a518dd454e295852507d21cba8a8c5d50421453e26d8540a29b1a34358514b8d1a45262e886b0a28f17540b18210a0530f9c1a450118b6600a2807d0112052404480750298dde40a2141c7df107107ce0ee8035050607ca808c6f10dd640428a2c68d2271450e0b18314a28302ac083513f815603a209ac135015600a236dc6fb0df21d2236bc6d70b561b6a89ec1e7047b17ec11e513b87c6426a3eec86b06fe1fac3ee47d5909a1f5289cc5f30e461b5289bc2930536099c07351358daa1b4c1a38504a2670cf428251318156039a897c1a70346039a896c4cf0d3144ae0558108a25307a41338028a24f107c892d0ff0105448e02a9102a2430c8c10e511f804216d288ec5e9083f0ffc20f511b8dd61bc480f511987fe0184210511785b60e7a88ac38707320a42889c1e70bee16d2888c10f0ed143de21d90f6a21f0e1c2a0510d854a2972885c07f0f4f1e9c428876aa21320d43e1c8490f85441e301821b21fb043c41847bf909e1efa87bd0f721fa01fa882d0f31011440e1ff841f220301fc87fc7ed21fb213c3b450cb803e432a87dc4470872379287cc265057939de77b82f31ced1a4e2da86fd0d26150287bc3ff03be1ebc3f6821d0d7a108287ac0130f4a213c3a5484b874e0fc23afc75f10951c0e2a38702a1e7213c3f64c2586463092878c1dd03e51c1637a87048d1f1bf43478540a1df1ab438940ef88ba151423840eb81d6005c07750ed8df615f4367872ea1d706841ed80f9038d43a635486a30b69439e1d986250e111cfe41388290fcd1c5637d83e50af61cfc39785f3077a155438a851b8c2e438223cc57b21cd11ce239851b08f1439e37d873f21cb0f9439850e38aba1c52870c6f90e261c5434685cb0b69437e0f2803d0ba60c2c125820e8ea3004c3a8874ea1bb186c23350d780e6435a86dc5850e3e43668228820a1af14042fc8432a1ab0fac39950d383ce0ce4123823aa1a316f40f9478587d21cb23acc7590f09433e26c84dd0a8143362c081d8a197008c08450c985c60e7a863c557091d40ae16d834aa02740ac80786e5202540ae37886e9205543160c084328e671bec39950c383ca012c01450c1899a150285fc44d0f0d1e064288780907f213c41f50bd876e076285dce571caa150285cc5d50096104285bc8510f4d42d634686d8a16711443c3c5ef085d1d763ae8786816b069c05a508f816204223ccd08f0f3142c62fa90af8bfa0afa856c54f0a9232aa855c023030d427684e8798a153192c16150a7893e42963b0879e8ecf1d9c3cc47038dea1c0a851c5fd085d42862fd823aa13f079c11e509d90c620820adc14f02b600a284dc265058542662fe8432a12f079c2fe823c8eeb21243ba480190c620023c1c8410f0520ee424883aa12b1be438a50938bfa08ea402c79110451d863b088048f77215c3dd47678ece20842c2509190aa208a847c86310a542361dc906e8e5b1bec396508b834e0422844c3d307ba334a843c6a1075e1c1a430c7cf109a21623e5c86110c61f2a842c265057d420e132864503f60a4a840c76310b941fe05b862120dd41f62f986d4a0f70f7c5df5079a08a214a83bc85520cf0eb4833507586a641ce1c982c6a0e307a40f5839ea0df099414b506d86ba34b2835c6f9078e191c38b47e98dea1fa2834c0630142005c08450678dea153c3508706a0cb0f344165063a0a20fc2830c7e30f23215c3c8505f83ee0efc148505d8fc61f3642b87cca0b704f434d84e4a0b301cc217505785b6415613283bf073d414e0cf854f0365414642a87e2a09f2a6407c8a16905b0b5419747e98a9e1c1a087c84f0f5d0436086801d021d1d963b287e88e9b1d34416859e8f7b211c3de504d899a139242ac85710a9412e3f0904990c61e62823c8690f4320a43d0504590c62182821c0b7052d41061df8292a07f218443187e08ec71d8c3ca503d833e15241d381b2a07706842b583d1038940e630f83990a81) (ReplayFast.packedGroup 6 0x45ee2f4806122cf124c20f474f80b61d3a8a8c061233d0d1621f8344a29f07948a8512d8dfa44b20f9c5bf03e54476030911ca1c71be487150eb8aea43aa872c6fb21c904ee0d2813a8d331bf434c427183d209c2395c6fb0e551cbe37d872e8e631bec398423983ce08e211bc1e7046d06f60d181bc84230794108420f83ca083a106c1e5041908d60f382348c3f1bfc30f47138df21c4a388c6f90e211c3e37c870e85cf07ac173420b83ca082a38bc6f90e2d1fa61da87e89f0b01c47c251078bf2478a869c07121a543b61f490eca12f01d484b506b8aba41aa87ec05b00c23e9a85ac485082142861c9838d0695424e35d89f8a0af1334281429b867a42d214ac295070a0a6a7ffc44f085d1f6e291837f0fb6206a7fec5f9085d3fee03484e708593fe60348ff58bea10ba7f4c5cd23653f8e1f390568f2b1e541bf87db90521f6a3dcc7df0f713f6e39186d6832317cc0c84fcf83be0a9c8834fc1a1fa180a7d6cfe3033205d27c2c1e7068e42827b5d1890c0521160f3833b0bf608da41cc70d22960ba40a3476f87fe4722328c5fb067642d211ec4df229d08760ef821c843f077c3a782b12325064639186d2831701c40f38347047905d67b581750316139c0c88fe91fc6087c3288fcf0a023f02328c17509ce06447f490931fb646ac22491af02ea17740ef876f103e1edc8b3821b22fa0c741538ffd1ff21bac7fd91451ffd087e7f18f6b031605d4300825702ea112404181751f82139c0c88fe900ea05d422487710fbe087c84b829d108a20e42fe81750dd63fec7ff868d22721b547fc87190bb219442c98602843f3fd40ba419182ea11241ff85db00aa087c210418b9ed6062c7f18f8503211ebe0f3917a832346ac0ba844921263f6c7d681910f5d3eb60ba85dd1f5a46c4219509382ea079c8498ff586763f063728ffc9f0b062c0ba86011d52095a0c5c1751ed611243008fe908b6176c02a8fe31fea3f6c12b81df186e13bc2768fcf1ffa0cf40c58fc1005e02043b8876f0fbe207c41c87b704360a9c7fc85f31f093fd602a81750bb611240c58fc1005e020410f877123221f7c7fe88391fe9062e02a81750bb60ffc224818b043e47247e74fe382ea1bc47f151b18bfa17d47ed8ff9230f077c8c34fad82ea01d40378fdb21b63eb28d5c0532356079c7ed51ab80a601447ed8fcf22f70ce484950db8bba466a82cc06f08653fd62fd833b1f0b42d430185bb1ff53aa603a909885071dc414186029d4f0a0c3b8421f82ea11048d54191909e1da404141759fea06442f78175086a087c8bf8f6a843f3fd40c885ef02ea10d410f90588f1b444403d421f8f1a087c0298ff5032217bc0ba84351d523a9c1948ffd0b8e436c00a806f08223eb42ab82a51f0a10ac7fbc4fd23613e1623f847d1f0a45ec7fb807b050247863b782cd103e1f123c6cff5032217bc0ba843523c23ff43c69059a0b23f3a3c6c21f03be014c2f3821d0f6a21043c687af109e1da42788177000a01ea8f0c175086a3fd40c885ef043e014c0ef91e31f9e436c0378fad054a085c3d787b5109e21043b4878d23c1478e0398501086147860ba821f00a63fd40c885ef086a01ec002817709ce10aa10fcff5032217bc0ba8435043e3f6a8b2c05d22c9477e2ab84e4a3bb003407e517f80d210ba892c435085d436e0c88175086a1e1c7fa421f80ea10ba0cbc56921b506467f481751fea45fc21f91251ed63f6c12891a703be01842f485eb0bda06440cb8ff91ffa3f3c7e084ed02560ca40bb878d10821ed4153821e8ef3213c3bc51cd8f7e0b328dbc111234b0a74166519d804604428b1c32909ea458c8cf517f9fd205d47f191251fb610fc7b591cd0bd20184277916522fd05ce0068172a24b05d47fa843f238e3daa3ebc8630fae0dfa0bacff5224a05d40378fad00d23dac03a8fdb009a020c3b7881f0f6e466c2f1919c8f13077c15280832222085a0bad1251fea1e240cc8ff502ea44928cdc1df23351fb634686d282eb1e240c781751fb61e240268fcf1ed63fa42f483ff09de10843f6884f0ed246ba8ccc02f010105d63c4804d00e201b47f48fcf1ed63eb427791a5005e04ac0ba807c8f133fa48cc806700ca01347ed85e91fc63f3c1ff91b68e9f178424d841e82eb1da442787890ee21f7c3fa876b10a21d3c1ff842102ea10742ce80f30025476e07c9122a3333f8c7f491991ed5472e190919ea24b44947b58ff5239647662f78453085d475e0f39092a38701848e151cb9fea44947b58199239545be2f690b48ef717a403081df07fe0294152916f0eb61d5c3a787df103e21443fa87b70ef6108410f816f01f5475607e877d0fdd472e8e591cca3a714dc2988502a3973f8c7f483ff00be471c8e551b7864213bc8db8420a3a340a41f391cf87260af28e5cfdb03be17a419091cb043947360c68fce8f7f1efc3d751cb8f721f7c3fa91c989de10828e3c5f10492469e22c91a6a38b213c3c451b3808a46ca8e1d191231a02160ef8084a383184431351bf8372039a8dec12b02ed46ee2d68028a3730ffc1949177236f467c8c6d18d0fe546d62e18045089a46ce24684108917122c23f8540a36313dc2a051af832a02040178fc0a35b0a7408551aba1fe020a1a2c05523210d061a08345073d08ee0f3823aa35317bc22691a78b8e183a890c7f30ca6)) (q (ReplayFast.packedGroup 6 0x27408f8f87014a471c80085f7047208ec14e80fd0efa1fbc20e919109de400c1a38fd0a38f016c3a782a923a944162588fad1fc2124c55684ef031a3f42258cfe11f5a124c02d857f086a176c20f87ef101a026c2584ff385b60c427f5c5fb04713f860cc872500ce3eb47f98fe10bee10cc7f550fd85c644b27f9c57f013615fc04f8a329fdb09b42da41018cd6163a07fc101001203fa7f0d0991fd93f66882841e9f930aa43294f8385522972392c725031a3e947d3857f089e3eac2f490fd086a13bc21087f50f7220647f947258afe10d47d6809b031a1c9424991c71f911c962bf8fad1fc206640c68f8308a6026c21a87251fb13e0e04d84352392104c7c184ef146947262278fea896312c42888aaca38f13bc5564ff383323ea27f8c5f508653fbe407878e9fc3027c2bf47259f5a0a948688fe10dde1ba47f78ff11fe61c9c0c887251fda0b1452e50d180b243427f8c05921a23fc20c8c68d032146ae30b9180a20b44142574fd382a204ea7e6c4af0c0611a47e94f839f9a124c7c147538ea603f28bcc03f22db171c2085087854a421a405c5ed0c1d15fe8d7857f101600e40c6916d23563e947d584ef00be064c08f81991f46161c7d48fa7064217a48de9179084146ae8b691af0afe202c01c818d1f5a047c0cc85872356124c7df8fc8a3573f847e68fd906420a9453d91d114b13f2602d91351f9145b68d7857f1016063408f81991fd63efc8f74fd38b6e10427dfc4ef15353e0e7e48059226a3f324d7c4ef22c9218e05780e68fdb1e043c5457f9f5a15fc8f4806910ae45b22bfc80b1fd200e40c68fad023e46bc43185c70822155c23f85870afd1ca667a816f1991161e1248067014115fe7d688630332472c0c9857f062e1394297858703ae163c33791cb1fda26aa2c3c5870956124c5398fbf05ee3fba2c3caad0a1e2aba2bfc4d923c615fc2c389ae8e4f17b43f6457fa35615fc3948727135d1ca643191c90bda460434687290c3e1b641c98348935f10dc7f949ab94de0d7454647538efa1d4a405c18d10163e944d58faf234e3eac277819303323e8c7d491c71f4e17a48b249ab83321bc47d4480b9fa63eb440584931b422a640ea85111b45202e8f885c7234e00fc2088193033211a47e9818d1f5a3f347c18fe11f7e015c052812b0066202c7f691c71fb24794190834f1fe213c46ac480b935e26ac3a8880b095d47c60cc91af1fa63eb48f884931fd73fac3788fe0a3e32a6404c8c34a3df3f443788fcaa3db02943a84fed892a124c7f651af80d210b27e9cfad235e3f4c8d391e9886e3eaa8d3c06910ad3f4e7e98069011a021c8d7818d234e47a47d651eb946612ac51b51e9a3ce47268e484371fda3fc424a84f115593f4e8d791c71fa546ae45184ab11593f4e8d78857031a3f4c8d591a78bd6469a8d5cfad2356479e2f691a6a357472421b8fed1fe212542788c469fa746bc42b803f0b8e10440c68fad04a202640c991ab1fa647962ab91e509ca14dc334848ea3cb17ac34686d90da619641f4918103d60d228d5d1c9086e46aa417c12b105d46ae1a78f831f7e3f647f8812b0bce46aa7e9cfad1fa6472c18b84371f7e3fb47f7849505ee29ba7e9cfd30bda1a3436c86d307d20d240f5838305b646048a5862b0e6a438a7e9cfad239210dc1a78f831f7e3fb47ec80a5025600cc2f18fd2a3c710dc8d951cb886e3f828e4c4371f9946be7d691af00d2218a8dcc463016946ce7518ea50a8141d61f39074a3630e4c1a951af9f5a10b443151ab814a00cc7e9c0591fa6467c7e583291fcd3f4e02c919f06420c8c7e9519f83be224410e87570f6d464e23484aea313176c20f50db80b2436a8bbc5dd043545b62218faea2c746348a8514784ee0bb41bf51358bd20a9487bd065223943be2e68410a1cf0f9c1a540c5818a00a2868d17b0bd20a94832508781fa45b410d50658fea1ee410d50398bee08e27e7c7830025218e22184371fd510c62fe843090af17bc21848518bce43da427c5fb22692136029916a909307948a348478bba3f3a420c5b90c05087e2f0821e905f01848b148298dfe40e2413c04f21b5207e029919a903b01848dc481b87fe45da40cc0612395205e0ee90d090271bd487347158df243ba23cc71508f103be25480ee8367067c0d941c1834207020e3c1a1038d1c2e37a870a83e307740f841ef83ba07ba0fac1dd03e906d60cf81b4836f067c0db41af833e06ba0d8c19f036120461ab9064839306840e441c5834207120e1c1a10385085e0ef821688430ffc210421b83be086a10cc1df04311c6e37b871a8e431bdc390471d8dee1c723f5c6f5210d1c1e37a8706883b0ffc20e47098dea1c2238fc6f70e3d1e8e3f587a28f2f1fac3cb47f790521fda3efc829104d1d6e3ef875a8ee31f7c3b8445f903e117a3abc81f0ead1fce40f87f28eef207c3bb47fd908e1ff23e7c84d0f9d1f6642b87d886ff215c1bf47fb90ae1fea407c863101d1f4643187d08f8f21043e3480d909220323e4c8510f911d5642887548ee721443b9474b909e1d2a2cfc82f0b3d148e40e8522901f205c29147f79036148a3ecc8190a45132e40984ca8f93203c26547c79022132a22fc7f708bd0dfe3ec837e85b31f2416c47558f8e0b62009c75500251d4e3a980128e971d2c00947578eae004a3adc75b0025) (q (ReplayFast.packedGroup 6 0x126c816902700ea42ca2cac00d20360fbc1228f75009e11463b4807a87df09147ba802b006200bc8028fc505d709342e482858612083a006c2451eea40cc8f18f9f001a00ac01890050b920a143b48083086a111485a902c850b09147ba810f21e6029c07f9009204e01d485f400da3c63e7c1228f752066013c8fe876921e603fc006902681ff3ecc3a740a78bc6207a007c2f523e900368198f4b1e8e0aa41228f7523c6013c8fe876b0ed220fc3b687c308a21de407f80fd001e003405390b7059a0b3c2cc83a507de15dc38e886510d21eec1bf87a1050a0bac0e281f5063e16543aa45998caa166432b4451a06612548fd84512059478e1228f7520660aa4027802d014a47f43b4877901fa125424d91fb23c640b28fec24500f63dd28fdc2451eea013c819849b204e1e1c03a807b20121da42f1810f103d47e68b9807aa3ef01cc3c351418bde45028d6c5e3005a46b28fac5c103e947ce087821b053a04328f8c491224547be0ae8314a3d3118430f51e585b60d328f1c451204d3ece0228fb2a3b301ac08351d1848a3dd421d91a9204d46be2f7844d22e146b6158916aa327444410d514188a2457a882c44d0821440e2fe8238a1eb178402a802d1ff712448814fb3848a3dd421a843b1ff51eae18387aa9f5710e43014f6b9ed6107a486c03504fa43c23f7c05d064208723dac5d3041d092616d83e7069909167d587ef0f6a01a44869005007a091410785a1085d09163da80691f661fbc4869005007a0924122842f0bfa17d480490330d020a9c0908c1720d216841065069877e41ba7d9d0030f6909263da8069086a3ecc1244fe182ba41327d9c7b500d21fbc4869005007a10d41228443205a1754090820f041a05741df91af052e13341c991291f6305ec09d47ef921a478a3dac90d200a09148138fe1205e10f47d987ef048240247d890d10f693ece08f82448fdf1fbc4869005007a3ecc10783bf20d13ece7f0890d200a174c7d950698fde41bc14b90271fc240bc21e8fab121a401401e824521ea40248348fb0a1eb0e341c98067046a0d8c1a68179225141a61528c169fc33eac813890d200a09147f08437205a419625e90b89fc309147d882450f6a2434802824f0b923eac8138245023e124c7cf80a5238e40cc2f5860e8fdf3eac813890d200a00f41228119024a3eec816805b086e124c3f7902f049e172410647ef8bb6107c3f7880d232642e27d9d0f7205d3ec608c8fba9f5711647d8902e9f4742dc4198602921b091408c8fb3048a047c7dd805703ba07b41228f9f052a00d413e80a503263f1409580990332406c179890d21e905ce02b8779238a05cc07d47b5824a40b23bdc0610bd2461a124c787205d09160c68fd70ef63e7c01c82491f76015c122902700d23ec481784530b0e215c050900909ce0944152901b0642085c3da9161237a3f823d5c289041509167eb82491f761dec7cf8039082614243d58fa32012019c2c380a1205e09147d74fa389de015c01c82a50bd23e8c81790650fea1ee440c8faaa0cb3f347fdd02d0b8e42d27d1c5e9087a419421047ab8f56115c81647ab9fae13bc7dd878389262ab2124c77b1f3e00e47eb80630492028421a878320120174227902709de17a421087f50f72450414e821a8f07018c124857f0ef63e7c01c80a10f061164817478380c6180484c868084931dec7cf8fd70f061eac8048245049247523d5c43523a20174055806309de17a421087f50f723e8a3c1c77b1f3e3eac031803901563f5c378902f206e0924804805d06421e0c3da87b722c21fcc33790330bc61eac33d902d1f9a10bc8134fcd89de10dc21047ab8b5a17bc0149027025213bc0bb4783a35a085a3bdcfd70ef63eec88290690332064c80d8fc5025600cc8ec8fcd200a0bcc0f787ab0f06051a7e6c1931f8a066480d8241049e402481785dd1f9a45947fd9026a3b309f48ec51e3a00a092c12791d5a3aa406a8ecd005049e4756378902ea20b44148e8c44f204d44167eb809f082613bc2848a34a1ef1bac81a477ba20a3f5c0c98fc5025600cc0c98fc51f56023c04f8097086a029402b8f4d1e9243dc80286f1205e114c8e590270ef640228e5c5f10b92472611d8239041e3f8c1065105a20a3f828cfc38d052d44160cc80331fae04ac0528057203643dc802803d220a02840348067204e3f348045105a0363f5c120824f20120d3c81783210bba467a87bc033016e07b40ee827d05e60a5444190f5a1ea07ba84cc03f08ae028281cc5d50419400e03491d8a00300f41054fe183263f127e8c355069e0c846144fcd8bd206640c6819320363f5c4d78fc49f6706347eb4fb183323ebe378901a9f57066480d42f18ed61da485b810f03ea43c410d821d07560bc413083d506fe1f4c1974fa980a646627d2c5e900c20a9c24890f69f4746b410d4f878c7e1a023f8c5db0872107c3f790f3101a20c47e64725857217dc84f457f857240e2258c72500ce12c42bf90991f5515fe25887250afe10d404f8f871f6217840c68fa500be13bc3b787f122c2019c0c981991f463ea48de831d064a08ec2fd8fb29f0f027c03384350bee08ec18e8193031a3e8c7d2805f09de46f48b087f10ede176c22c8fae8edf017c3b744b18afe1164258477d87c20ff2258cfe100b63eb4249872500ce15fc21a84b1220a) (ReplayFast.packedGroup 6 0x3f1401780810ed243cc21084e7021e454418e8fbb07de061a175c143205e011c09882eb206a1bbc80d414382863f1409890f68287050c00681290afe40242f482451eea014c017808122e620dc8b3830b206a16ec30151678baa40b6025820e82870034094857f201217a41f782451eea014c80d8fbb02863f140178081109a1da414e810f21e64544210831d09ce42ac0888128828704c40a143ef848a3dd4094806f204e0fbc8178441001a15fc80485e900d63f5c2c9c59301053f262c980809f770034094857f201217a47eb82451eea014c8ca901a87df0034094857f201201bc81385e900d63f5c1228f7500a617ac2e483ef2036183c21a919487df00542e4812900d63f5c10782e9001a17ac2bf9009048a3dd402983ef1e963f14095860f086a02047d9c76b0f02051a2bfc06d0afd195e3b48337821e209a094c3371f3e3ecc8178599205a195c0944fb3848a3dd422481299f9204a480482451eea3eec3b4810f037e209c8174337a2ce0cdc3c3cfb3205d0cde7dd82451eea00b40949009009e1e1c81385e9087e47cc22a902d22020cda8f9d1670b8e003405b80490822137c8f985c722ce012420882451eea1e1c813843f1f7600b40949009009e11ec816910122f51e1e8b3800d0bd6113426d91f50a621e1c21580730a0d47d68b385c70092137c882800d016e47ce338848ea393010c10641ef85e607ba8b3cfc5037e40bc0949009048a3dd40178fbb009e1e3486d50378ce240b20dfc1bf00193d2e02382ea8f57090c10744d98d220b9a19bc2451eea013c21a844d22ce409a19ac5d500964722187c2391fc608ea138c071067208ea098c0470ba60c3c1074129848a3dd47dd804f026209c4094902720660cda0a1c6ed206904a619a87ab1f3e011400685f700ea44940f382451eea3d347a48fc90ed645cc85b88370de21bac80d9035047e40140ee80310b7a205c26e84d909c6180c1398fc50b36050c094812b00523f5c05785411e8f13fc21941438f021d440a180a3035203b219ac40506691eae00685f700ea44941228f75005a01fc3b590b7066e16de2de890c866f401411f8fae866b01d400685f7085d09c6105800c82633eec0068131041740bc0dfc66f206d05ce03f876921e613bc20e41318de209147ba800d0bee013c7a68f49203604c411b91d704760adc15a9027003e005403890331fae40142db839f06020b9c2d2820e8263406c1228f75001a17dc0278f4d1e920c7419c8337066a3f5c138829d056a08b41cf813102e6012c8024173805609147ba85bd2066409c219842f09ce10d403f876b0ed242dc8e2890d1f3e01048de8fc482630e8480d82451eea013c7a38f4b0b6e409c219842f09ce10d41059005006216f403f876b0ed21db485b91c50f8643c4167827502e605dc0df813106fe1f8c1f8420b848a3dd43d583071f3e082c8e5827323c146fe3e182cc8b6f09147ba804f206640143d585b71f3d40ce2ed8441206509c619c8fd7066a0cdc00685f7048a3dd40278239003a005403a90270882176c1389005206700c441fc5bd216509c67a68f4904e216dc7cf87ab237d16de2ed82451eea11048e585938ed243cc3b742718416083418385a304e20e7a006d033001a40bc2c98f9f107e16dc80291f18b7a17647d1890ca39700b4027807e8b6f472c3b4810f206609147ba85b72012478e02980a68b6f472c8b98837107e40cc006902f0bb2180c2db85bb0de2012c81a901b061608fc10747af847e1eba8e5c83f1f9309140418f749ed702043b590b7121920fe1228f75001a11248174593801a40bc1228f750892472c1228f7523c63eec027808123c63eec7b590272066003481785d90ed245cc41f88370c06164c2db8fc9230e125481651e39ed6409c03791d1822a44aa8e5cf6b204e00341228f75006240142ea91870d0146fe143839ea30f112c3aa5175906e3fee8b980829ed740cc006902f0bb209147ba8f6b22ea3fec8915175893612447dd811720593dae0228f6aa16745d43014f6b848a3dd402a90331ed63eec3a787f50ee202047fdc00d205e09147ba8fd9805e3f147d9c4e321ed3dae05582451eea0154819800d205e17647b5802f1f8a46fc2348485205a12447ec4f6b815609147ba80552066003481785d91ed640b424291bf1f8a46643b491f3201201b40844f6b848a3dd402a9033001a40bc2ec8ffa8f7717642488f6a8b33171c22a8754801b09147ba8599204e10fc8198599204e17841228f7500aa171c0069009054e3e9410d902d0f6e11548b9875500fe00b47cf400da066166481385e1048a3dd402a800d1e9a3d240368fb3200a1eec01891f120593ece02585948f77171c22a87551f3e09147ba9005006201fc3b590b7052a09f448681ef18121704123903520360bcc2718fc48eab011485a4657848a11147ba4599801a01bc85f45958486472a07fc5c72209029e2f19186801b40cc1228f751f76013c154800d20360fbc2ca810f21e61de405390090be2091c2cc80fd014602947cf80ff204e01d48eb8239066e0b0c13286570372010407680e508d2048c81691d100fe12bc406876c8caf3eec006901b048a3dd48198595021e029c804824721e61de402782a90b3203f40528f9f01fe409c8eb831d0be201d48698fd7238a3f14095865582ee139c2194599892a)))) (q (q (ReplayFast.packedGroup 6 0x69c01481e7057e4a84951928f254a48e471152a584fa0a0475752a3a5460aa41528ed4a54714fc29a852d0a7638fc15390baa543069c08852399c1e380c70582a504fe4a3a2d8d239034a069c2d8827f05024a7e8618e0aa2d7069c088829d22d54a661e883f0a52f06940d389350051239608c908a8b630e1c1cc8297252e06940d3802911ca16c448548e5870e0e6414b81a7034a00a42d392970a7e14b4208848f034e0694014890b11ca24dc861838f0ce2095c94c927b251e19cc07c8e5ea533046c8455295823a422a91cc38707320a5c94b853f034a14b40d38e231da200a40f285a70b5a3abc13e890b253a3c1491c8411091e4a643d890b70b6e4a5291cc38707320a5c2d8c5b10b5a16cc0d281a71102027491c529d885e4a6e227844d04ad4a660d385e900c2466c10d91971ca54a5e0d281a703ce00a294ac6711e554a4e3388e1aa523176c859528f834a069c4948028a51b09fc70547158ab20f0c38a43358bfa01d419a528b818206d2944c221250f0d9c12d528582ba0db40cd52398c1a095c0f28029040216d231bc62b0c6e16d23c3c4a90a8a03040da878724714a0e2a390630e114a061e6832b07e21f963ea87e4a4ff1bfc93ec61b0a8149ee0f481e7057949e62b486f7033e15243ec527784d60b0a91cc545247149d631a86290b6949ce35286ab0b693dd61ec8f74a4e320142c2526f81be06f2936c5370a62141a935c5690ad62f62934c2210581499e30c8466a4cb0f24389523d8ac248f2931c155062d49861118252858b0d9c113825285830b141c682c08f5f11743d7525f84420d3a92ec73b24b7198492b524b8d9e492a684c35d06b63422850c22121420afa92cc7650a45495e1f587308e8b15543a242378bf608da92ac5470fd5494e26a813aa4a30ef484a524f8a4e141a926c06d0469492e0c0834ca4930f7c2bb871ea48f173c10651d5827a47523a2c74521291f7637b86bb05aa1f7438e42fb84ea0bea854c0f1215149160388234a48741147cf524185aa0d6417e523f8ba6173c38b4f758ad23dd291ec3c92129204e2a58812a4770df413a82fca473117423a5237845a40a291ac6c70d9a48ce31c862d0b6948c61e992038ade480a917c3d30e3948b63509212a45707dc16e8310a40b0f1c902522581a64892914c26507d60b0a913c1f7062148960638028a44707dc12952218a62123a90fc7f710b948763598167069d486e2bb8f9ea433139490bc537091d11be22e846ea42b0574272521385aa2182908c213065921861d788610e0d07261eb857102de1af40e4832f241f1f543ce52058aaa4812906c5d10821482e2fb8236a41319841f582bf00da0b0a903c4d1027548163a0919ca4071ae438e52018522173c10751ff876a153c8fec6210e1147ee3868292a3eb07dc18951f3899a14128eac69b0629469e0368028a33b18f484a50ff8c7e43de06d829689434294250503787be1c7481ad047038d40be2fc842aa05b42543108474a04f02dc3108296a037193c38f50098aea05bc20a90a70391218643082fea00b219442a87ea9fb342e423880b705293f5e2b98f9e9f8b41e43834fbb87c60b0a7d7c6c30e393e7e1ec8f758d761c720dbc787036d1ebe23a87878ffa1e4a2cbc5f922fd114e233854087df189440980c110b61ff423a430789ca0124877424582ce1acc1a641bf84420af20a1c053087e17a404090ff084104a622991a68217013c03d400d837e0032051c5e9043500361228f75205e042c802800d00a2014c02a8fd72012409c3d78fae801b40bc1f790270f0e3f140859005001a17d4094806f224a09147ba802f060e45cc41b8769021e1dac0a186f1203608fc80481df0bba45dc301829d0b2e063c7eb812b0ea2028c08843efa05e09147ba8fd9048a3dd481784410bb60c1c3b490f30ede0fba7a6c06d0e490fbe81785db048a3dd422083070ed243cc21084e7021e04a47eb83ef201245448bb831d0aff0a74035919d030d0fbe0859005028608fc8ea4307848a02047ba42bb8062442c2db410b848a3dd4085902700aa40cc817410b83da050c094800d048a01bc15d8f9f0156095c15c810a857740bc00685f5025201bc89282451eea00c40f681430b6e097412b87ad0e4a45cc19c807f00a23f5a105cffb0f59050e15d82451eea0034094857f2012014c0a19005006201fc3b590b704160bac1f78f9f0b6e0c1a1f7c3ef0252082c03780ab02170454085461d8b7a180a1f7c2bb048a3dd400681290afe40240298143200a00c403f8769021e082c175829d22ee0c1e226902e8417409c006820b0252050c802800d0afe40241228f7500a640ca15dc129001a09147ba843505d6409c22082bb205d0bae0378ff4857700341228f75087640da0a1c00d048a3dd41f78143086a3fd48138441087640dc817414387de050c813800d1fea012c2ea844d041e40bc375903506163eba0a1c3ef0252050c81785c91f760aec175830700960834861912901560a5a175c143205e172481642bb9f7609147ba82eb1f8a00bc0a1902f0b9200342f581290afe40242f483ef03ca014c7a68f490032083c180830b060e0aec7e48fd68577008c09b86990b6a18741cf82bb02213eee1228f7505d63f14017800d025215fc80485e907de213414e919d001a04a42bf90090bd209147ba805305d6) (q (ReplayFast.packedGroup 6 0x387c6f58f171d9a00b402990af1e5e430c1488eab04ae09f4512812725363dac2c8916aa15f014c0d281a7054e029c3d987c3059a09f48618eaaa0674a5410592bb1c3e4ad47978399034a0e1c1c781a7089642bc1618e4f0552430c1488eab04fa40cc601529584164aec95a8399071e3c0494a820b257637ac95a8f2f1c3e069c21f88390222393a95dc67700114ae67078ed51d8a20e471f5295a52a0b0a95bceb51d46178489152b58cda0022959c031005a382a880c0551d7b44041a2420b9d7a082c22484431bcd3af610584491d7a0022958c0c1147942be1cc838f034e0444857915ea1471dac03d5033a146095a7abc2eb024d3d4e2d786489deb382c70b8edd80aa40ca75ec6791bfd211e030884690730294392c49b238d10c62038028841700240d281a70416372c8618dd723e20a6e6f9866b1bfd082e00481a5034e1bc437586e521860a6c1058e2b1dea3ae415d91f100a6013c7a98ed91cb20cec392429b9c5e3af415d91f100a6013c7ab8edd0862396a105c1a7034a430c14d8e3304163afa14dc4e30d1a069c0d290c30b9a0e1c1ca870d0d620c4433586792562020c2ec853f0a6a14b429d876b22e61e0441b86030b7a382c7d68e63005a43d441c91b3025617e473f850105354ac6713820b1d694a4e94985f70be63b72949cf570bf63b52948c055084146ee30b9112a35f1734344516f84060a42808c1a5034e4042344c483082116c60d281a72375041e2d48648801316c41c38399052e0024015804b007e012491c8eaf1bde39c420581070d1124b6028807a8d13020c085843f088a11247298f051e36450479541079c461dac3b4876d216e043c87987c321e216dc0f785910b823cac7778f43020e3c148d782471da20b34029919b053a4a84729410780aa10fc1a28c0908423d241b384e722dd00262d8803f0b62041c004892d25224a4c7fa8de30d1216fc0f990b7106619c46f585db087a180a957c0a501854a4e2d88107001224b494884350d1216fc22a844b1bd6378c2ed8fa303e54a46140838707320a5c29f852d091e379c2368a47024e102c64582eb086e378a414c66f1bfd0a0e3388dea8013041c2d8802b001220a470b85f52522387c2dc92a705061eb42179173086a020a948c107001219bc71948298012041c2d8802b23f2387c414843b252520a6015805500fe1dac85b92a71c1616fc141d23921e2382a004c1070b6200ac0048829255e015414191f91c9e4a8414e82b91d9a17a410d87b1216e07cc0258eaaa3f301542dc844125210a0e02a802b0506012c75581f323f21eb2141c5b90882176c14191caa55f00ac957828125621dac3e082cd053a4a840858e46a56314fc0d285350a5a14ec0d390b703e6430c8d952af8bea112c217490da222472a414c009050216c4015882908da3c5c0258fad0b6e1ea43d687c322e60b3414e92a10216392a414c8290a7e14b42478009050201e408385b100560e1c1cc8297034e291c093890d1e2e3bf4175843502220ae476480530bba45aa486c281121a4a6e21a844705d63c02486c04b034e322c486811105724a6c605490d9d463c04105c20b0b6d20a629f852d091e002414080790b620e1c1cc8297082620a4486843b2167116c645490d80aa06940d38f172066430c7d6482980aa11b478b804b20663eb2004c1070b6200ac41485bf121a1eb48b992af255616fc48687ad22e61ea43ba828100564ac421a807b0012013c061846d21654ac62df890d0f5a45cc3d4877505023dac8e58009018611b47258efd089a0baa957c671020d4aae02a807aa51b030c004807aa3c710fc2228efca167392c1758efc9053041c953866f1d7d10c60d382b90221041e083829d0b6210c4414892d807e372a414c281059a1f0485b81f30d13012c01f8dd688630e641c78107057e0b0c14e85b100564a9c91c84310b7e43c4326d1bf0f51177e16691f90f8910c6015853f0a6a14b429d92390c9a0b343e29173010601ec21a80550d11041e2d892a724724aac95781071bae10c49528e9c88634a9c95781071bae16c495592390056069c326909f08621db43e192ad0bbd10c6041802b0a7e14d4296853b086a01ec02a8051236639fc0c084308d13457c8d9464d8bae17f42f88ea31d5601542dc84412165177e0888e3a820f16fc2ef92af0b624a9c95586112472069c0f987a910761f0c31392ad08da19346f381071b9d19362ef85b1254e4aac30892390b7e07cc3d4883b0c4e11b43e192ad0f5a0b3416882a70c9a45cc0d386890222392a344c1a702220fb42d8802b03461a240ec858d1cbd1a26261807b00aa428c723464d834e38fc7648107823a041a2efd2af070e0e6414b85b1254e4aac91c852d0a6a14fc29d88290056382c6e585bf21e21e94087928d0bbe478c70745df8c22382c2df802b21e242dc41987a52562387c2f88247213e384c70581dd00360e1c1ca80490b8e381418885b505e61a244968c570e9a177c3268e2f0d8e31c2958c5d90892180a946c38707320a5c0d3928d18054abe01f85b0a55b0aa416652ab9d6a389c01581f30f5a45cc01f8df30a7e14d4296853b034e042c954c11121754a9e0d281a721854a9615385e300a61efe16687bf043516c60d281a7218616c2946c2a90222380a91cd2a5251a388a2d8c5b1070e0e6414b81a5071e) (ReplayFast.packedGroup 6 0x7bc0268dcb0506373c0368773126e37bc14088291bb61efc6f94937a5361dca3dfc2a7239a029a3b9c1ef0506373c0378de300da376c2f4806b1ba6372c02680211bd61dcc1538df30f7e379c21c881d1bf617cc49b8617230237dc2dd8fab1062043c879915108420c742738fdb1bfd24de0f782831b9e01bc6f18deb0f7e379c21c8dcb0a7e0e641c3852d052e37bc247828108da42ca3dfc1ef0506373c6e58773053a24723b9cdcf00da37ac3b9825b1b9e1dcc0368ddb009a01bc6f185e904361ecc3e189371bde1ec485b85b71bae173c00a87bf0f0709cc3c147bf9b9e01b46ed804d00de378c2f487be8ee701b46ed804d00de378c2f4821b0f661f0c49b8def002a1dca48ec11d02190a0e6e581ef002a0a0c6f180751bb60a9448e89531bd6436c3d987c3126e37bc3b9c7730599254e0f782831bc601d4039838f01e20e6415e8ddb054a24746ef8dcb002a0e1c4a987730b86300c1488cf5041d377e6e98ddb071e0e546ef8ebf86920c8460a4cf58a5a14ec7a5830b09c9323e7e7814692a724740f782831bc601d46ed82a5071e03c41cc82bd1b960e1c14b8def0502300a48ec1ef0506378c03a8ddb054a0e3c0788399057a372c1c3891d12a60a5c6f78281147a049c33d8dfe92a724740f782831bc601d46ed82a5071e03c41cc82bd0cd219dc6f98de7024e125452e493785020b3248ec1ef0506378c03a8ddb1bd6436c3d987c304b6095c1528015059a09cc2ea878386da08423bacb6901f230323b9c2730ee91a262498a5c8507104c07881ef0a6a14ec1418ddb00e2374c28284ef0d12379c09387828d1307bc1418ddb00e2374c27785350a76104c2828dcb07320e1c34482a91be619b414b8def05022e3c07c8c9e8d1307bc1418ddb00e2374c29a853b082614140788399071e1a24161877309de372c1cc8387052e37bc1408a4b0ce2130c6f5843d191d1dd613e92471bad1dce1cc80f1071e19b4161468983de01c46e984ef0a6a14ec20985050d1237cc24d8cf48d1307bc0388dd309de14d429d84130a0a297c3388deb087a130c672428383de17a46e580a5009a466c84387b70926126c3f98de71be60a0c210919109ce37ec3388deb0dd637dc0c88dfe850710f4141414389de050a105c02f032a38120f7c00903de082c326c5cd007e115c344420b83de082c0f3891c8b6319342db420b8416422c105811903dd10c629f85350a5a14ec70b827d2365082e105838707324a9c14881ef00121dcc49b92a30cd2254c01a827d1cda16dc3d487750b9a00fc48e8881086202742088469255e391c01f85b11ffd39b672782a51d99254e74e82a51c7524de3b9838f07320af41058387254e0a440f789370b5a24a413e8fff1d4524de0f7891d834a069c01f80288ee70e3c1cc82bd041607bc70b8e0f1c060a940d281a7007e16c4014842f121e0274442420b841607bc1cc81a5071e069c3b982bd123a383c7018493054a306c4a98a5d012600a248ec3990ee60e1c9538291041607bc21b81a5034e00fc014891d013e24cc49b89ac923b242c48e893784fa23962498e3a8f8b2a5c4fe80c114891dce47281ee841707bc0d281a7041619560f2803d0051082e1058ec91c3607bc1cc8387071e0a447d6827d02320af472582a51806024c9474431834a069c48580288417422c7648e1b03de0e640d28387071e069c15e8e4b054a2214014803d05223eb413e8a3c83df40cc10581ef0caa10c400486751e4d10c621887731d7e24dc2539033041607bc32a80090a7e069429a852d0a76069c8618669215e46dc8d98f0904fa39b47fd87c4a36f14fc29a852d0a76069c02a849109263ad485d827d022201fc14e91e0a15f42bc70b4ebf834a069c86192b2926f1dcc0f789371c2e10ec81980090416195489185e1252924de3b99033041607bc32a8009073206941c381a721860a440d381a5218614fc29a852d0a763afc8d9827d23c624da75fc675034e0694861843b126e09f475f4937834e069449b8c8d081600a2218c4310ee546961b682528ee707bc105903325761952218c009041640cc0f786550a7e069429a852d0a76069c218843b1c2e430c8d9827d0ee639b48cbc6691e1139b60d392ad059a465c7234773805a1f043e2877322e64a32218d033041607bc32a84311cda385a857c4911c4d39b60d281a7253e0154004803100fe1db440690af252910c673691a5070e0e640f68291086246dc94b840b191546de1c3839903da0a44819820b03de19540d281a7081e00a43068932886306940d3890b181610c460451a5a066082c0f78655001214fc29a852d0a764a9c8d990f51dd542fe29f83990a6a0e3c296853b034e0afc95450af892212ba736c27d2066002410581ef0caa39b487a92a71dd719a475a4e6d84fa06940d390c31d4501f6016807c8cab387c6f58f171e02015421d802d034a069c8618eab04fa01fc7b5876d0b221f0c8918493236e393a0f7d033041642bc85f8deb1e2e111470f81a7034a430c755827d03ce00a40248e6d0056195474680830ed642dc0f7818f1dd519562fe8655125a0c743b6909f0f86469232ac051025601f43b491c50ca93cee3358f3aa5774a6c00452b58302066a94dc6751bfd4a563348e26a2d701fc88880a68f1b014c3c680a6a15f42fc209903304160e640d28387034e))) (q (ReplayFast.packedGroup 6 0x474037808b1c4600b40b641919da205cc6f78009009a003c78d81911d2201cc78285e9059e022c711802d2396448c50b876901f2043c10d42cf801e3c6c0918e23121a207a0c8ced102e637bc004804d001e3c6c0c881231c460a940fac02d239602942cd8768832305cc6f78009009a003c78d808b1c4600b48e580a50ed2413c2cd41738012003c78d85350a7601a403281251e0a3a442828fbe82db3b446f78f05009a17a40a18e9100d6394c8b4881e82170a94190810b2222085a004c009001e3c6c091800f1e36022e0228485225d02161cc83870346069c07380eb00860a4a007c00f010a388c0458399070e0a4c08f816c801f05cc7298def009e022c7578031088a01fc0fa876b0ed23bbc85b90f3001e3d0c1678f050926448c3a7841d0bca3cfc2738f4903223d3a167c08b1d5e37bc01881731ca6013c222807f0ed2043c0428e23073207d4022838f0f123b4415e825321b60a9460b844d1e5507d60d380851c4601140d1839901160e1c14980ed08d23abc0b98e53009e00c46e4819d071e01fc3b587690eda42dc08787c3101a195478284b30f123b4415e90db23360a947958591042e0b3c166844d03ea0b541d283cd04ea2c143eb85490f1e06d23c4c1a5034e079c03a80288cab022c757803102e6394c027807f0ed243cc249913522461d3c20e8ed10bca3cfc2738f491e9e0cec7ed457fa21643c20b9c08b010a388c1cc8387052604540b6c1a3034e0114072408b834a069c861808b0caa3a42045c57f1e0a05cc0b68ed107320e3c0b387891ca6124c15e808b22191e260318def02da3b442bf8f050bd201340b980851c46020c3b4810f04360a743b9c115021919562bf8f0502e605b4768806b21a2394a045c399071e03c424982a500ee0af40458ce28aff01cc748806f1ca601a46f7804d02e605b47688399071e15fc15e82a516d6305c2128c1d02de1e222bfce531d2205cc0b68ed1010a388c021857f1e5617748ca8eef054a209c3d987b70f8645cc166807f04e600bc8a783091ce115fe7488e531da20e641c78395089a093415e8eef06920a941908cc482e705cc2228dee82e74a9c03484371e0905b60b68def00ce19520b6c16d034a069c21d8f0500ea430a0b6c0851c46010c953804d00da019c03a80711ca637bc7828e91092605b42bf85c90f5605cc017815d1ce115fe7828493094a116c61a416d84863cac2ed9126810b02dc0428e5319da3f342bf8c391bde021472984a5016e440c7958009005a014c03f876921e6043c3b5821303be14fc29680b7091e068c037806b1e0a3a443b983ff0bd24544210824d02de05b45ba8ac101761d42881cc390afe021472984a50a7e14b405b848f034a069c30090c3217201bc22d457f987237bc757857f1e56111c8818ed100a60aea881c0851ca602dc03680088aff021472980b70afe3f36768806d03dd15fe2bf8ced987237bc05b91b68aff30e46f780530b8e00b40428e53094a14fc29680b7091e01fc3b4810f21e615fc88184108aff113478285e922a23f34210821b063a3a44273857e9873021472980b700c6002232ac1a5034e1952042c0b7010a37bc61c84931e0a01a40044c3998723b4407884a50a7e14b405b848f07320e1c0d1838f052e0af41528b0919da030462f4c39810a37bc05b80670011021607884a50a7e14b405b848f07320e1c0d18079010a07bc14b812700ea30e47824085816e02148dbc4a50a7e14b4247843b088e3c1479585c7220a440e00a8008810b02940278ed1010a3a4401691cb21eb1da4152859aa1670c2427240859da2013c22291cb0ed243cc8bd8f052166043c10e831d010942ce2ee85e71e563d242269106810b1da4879804f034a45ec7828073030e14040068085031e3bba2cdc1df0ef2043c10d821701f6166c0b4874a9873124c61c50af8aee071a843c06f25412dce81c8eae923b01b4088487d96e621f41cc838f03de01b415f891d16e607bc031828300de478c5b98399071e21f40f7806d057e01bc29a810d00c60a0c035804d0a76075404185050ed2043c845908718921444623508b9e3e029c7645087a15e00b481990f50f1a3b12819cf091ff73a4c0a18ed49f9f153c1da87089e9705bc3618e969e4f43ac77ad04b07e12dce5b981ef002a068c77a81d9097e12ec8774ef596e607bc00a84bd098643ba73dcc311bff12542498f089bef01d48814ddf8a9e1c2261cca01149203045514c318a7e14d4296853b1c9642ec2488e4696e721f40f78199024e375a43ec87d0cd619b40d185350a5a163c0ec81ef010e049a43ec1ef0cd619a433685350a5a018c03782830b1e116c8f18c31145e19a4336862106aa07bc0d180870506049c037810508b6478c5708b73182e30e41d383d1250630ec31e82c9181121e66ef866b03de01341c381a3071e07641f683fd06d606540cc8a29050638cc0d189f110fa21e4016807b0ed61db43e18df7146218fc51280b90ea204fc73d4df781820b426efc66b0a6a14b42c74dd7941614fc1cc8535071e14b429d82c31466289c07c8e4b21764a8c24880751c8d372e1b583fc90530fb40ec45df870e0e6414b81ef00ea01bc026866d10524a8c01685de99eb3bd470f4953854a300a49bc43b21e920a60f7804d1c1e1efc71347739da23a447828eef1e3617a421d91948507) (q (ReplayFast.packedGroup 6 0x2a64550825b0aea18fc1ef8211038e0d843d08a7b10d2486a0d5c1ad00f2116a0bac25708b628ba0b5c1ef004200242e685b48287002433685f302863c0470b8ec51d0e3bf4787802d088e45a48be4143828600b40b5843f1d9a3a3440e8f3682d7110403f876921e605ac7408e8b10a23a5a0b5c5d70edd050e70f8e091c1e38bc220881c81fb002433581ef01f601ac03681ad009a3c4c07e802d1c3e382470784410bb646541058e1281fb07bc0d680fb00da01ac004866b1e2603f476681431d1903f62d580090cd6185c0f7804d0a6a0e3c22085db00fe45cc41b86670c061cbc2dd868d1ec103ee0d681ef009a002407d816b1e02391c70b80a50356472c3b4877902ea03f415481dd1e1105d60f7804d002a05d40eec0090cd63c4a0d5c44703563bf20bace171c8e00247848dff1dfa06ac8d68175257106ae21a82aa82eb0aa400485cf23961db43e182cd04e6083411f86f11dc505ae0d681ef009a05ac22085db02ea01c40d5802d00fe448c3b490f303ba1dbc71b41dd83de01c4004849309360774745866d1d2507762ed876e8357176c22085931c1105d622081ef009a00240ba802d1c06383c10f90d11c4e19b470d417583de110402680090a7e14d4296853b00fe1da408781751c7e029c85d866b1cbd05d622081ef009a01fc3b4810f0bb6110489184930012436c95c866d1d9105ae0048e4f1c3e10fc41c8f3b1e5d03ee0d681ef009a0e641c7911525660abc03f876b0ed242dc87981ab07fe05d414e82bd045a01c411180fb1d56387c7278e8d03ba3dac13e80a50ea216445b4816b084103ee1ff81ef009a4acc03f87690ef243cc2ed84211dba38ec7058e7f014a03ec0b5816f12261d2a0d5cf010862205c751417583de06ac02692b3035a0abc03f876921e60b3c2ed912302ea3b74178417580f200243368edd11ca05d2167c1ef00f2095c1158071009a4acc00481ad055e01fc3b490f300423aac70f8e4f1d1a3dac41c881b0b823cbc79b82bba3563cca157c43f08923c020d5d115035a06ac21f84311c8e1dd460141ab835a4acc0d5853f0a6a01e4157911503de01340d1852d0a7601fc3b490f3059e0cdc15d82f123650cde5138adb1806305c26084b90762307c3c38c18857744540f7804d19ea0aec13e87751c9d0bc671d874f1d690b3e9598c0d256e09f467a41ab80f206aa157c1ef059e00220d6c1ef00f2002403a806f035a095c15782cf824e21e46eb42af83de0054004844b235d06b600481ad03eb112c15541ad80f207bc03a81ad04b60e3c0378399057a01cc026812703ea0abc72784471c950abe15784471d16386c764802d0b390abe70f8e8d1d9a39b401680a508a107d6037807300ea01341578e1f1d1a393c7668e6d03e90abe026807500e601bc16b82cf254629741578e3f1caa380c016878c855f0abc24a8769066e3b5216bce4b1d16386c76482af005a029487a42cf8042002430b85cf0bea16d4037807300ea01341678e3f1c6e380c2ee802d00fe1da48b9810f106e45f43018e5b0b761a3472c42cf809a0abc3b687c30012173c00a87830012068c29a852d05a20fb408081d8855f01fc8e5820a835b07bc00a80090b9e0834139838f00de0e6403a82bd00f206b49518a270bbe049a155c483217106b60f7806f03570024336812710f1067676482a51c9505b6021816c832347740bb417389c61bac75c416d8b9e0a34106400f8346069c0f7800f225d048608f808703dd022e00a803903dd0226243912e806b0ac424d87291741003e31f80e48013003c78d80091c46048c0454009801e3c6c00484571bde022473880351d5e069c0d290c3005a112c782805507fe115479585db086a37240ce81a301021dac3b4810f21e64a443b7841f0ada13a4748806b00e2394c76880a5092e077c8a8821b0ea20b5c15782ab01f20b3c4f781ad03561f6a044c00f1e36002422a8f2b0dd6138c7a14035801e3c6c00484571bde00b422a8f2b006a1bac7a14035806a138c7384035801e3c6c00484571bde115479585bd08963c1402a85db086a37240ce91990ed21bac37886e521e63d0c7778f4925221dbc27382f10ca23b42004c00902da00d4729806f00c605ca01ac16d001200d4748806500e605ca01ac009002a003c78d8191006a37bc018802d1d5e388c2ea90b4806b06440048015001e3c6c1cc8387090a02240908e23052e00d45b94191883a00240468def001e3c6c259808b1c4602940c88ed1001201342cd44b3883a06447688009009a00540078f1b011237bc2598e230b3b02942cdc2a508a112ce2cc90b50baa095a242c00900d2064478281671da214d41c783950a7606642828eef069213bc1908a8088a3166c228441d81e206447688009002a003c78d8399070e0e3c15e82a5144e048c14b90392472300a0c8c16d001201d403381739e0a10fc6f7416d801200540078f1b07320e1c0b98def02da01b403a80711ca63c14748819102460a5c711802d239602943b5876921e61214111841d173a2e2416481d3179912166049039247110761ff804d044e088c20e87510b3a476c4a5441d82d205ac66280f908390646004816d00ea3c141ff80711d2201b472981731bde01340078f1b0116388c01691cb014a285c44b8a2f0ed6089c3a8816914f505b60b98def0012003c78d81911ca6) (ReplayFast.packedGroup 6 0x373c14180090346069c04587891bb60a9486d87b3091a1f0c07682730599022e02282828113022c0f380890006003c14181a5034e0114014408b8006003c03d8dcf0012376c02c808b1bc6042c6f5843d043e19b46f9410b8cee0022045c0fd0505022600780030506002400a817280f7000c0078283001201ec00a808b022e0222045c003001e01ec0378de300da376c0048de7086e3e9414d407b8006003c141912b0006003c08a8282809b0dbc129400f82420024045800f011e01340f7838f00ce0e6403182bd021601ec0048e6d0286023451741438c9a110c0ce410b811a289a03dc04d03de01a429a853b00ca14141c780670732018c15e80090cd24a8c03d824f144d01ee0f7806900c60e3c0338399057a4a8c03d8a5914be297420a843081f7066412a404d8116013400440a380c2087a03dc399070e28f4513824f052101360d181a701ca00ae31f80e68007002401582cf0006013417891e2809b000c167802b00f200241cc838f0f12028c0f7807300de0af433492a3066e049c6eb8a5d01f601342228f1e809b01e4093838f07320af40f7804d072a029c3db917300f60d2452a810b092a3a2c1908ee6821738dc1908e4280f707bc026824d256601ea07dcec91c7e125476a40a38416000e004802b0cee000c167802b0012028c07d810b083a3a8c01882af1e12079c00481a50346069c246802901da0134036827300fe391c3b682a9237d042e00180fb01460b3c004810b03da06b2085c0fb00063b14029800900563a8c018807f0ed2043c0a140fb814600ac8da80088147000c16780090056170c0f780fb01464414167800303de03ec0268009005601e470b802d00fe1da4087810b00da3b140a1c0a7232d042e1cc838f1c8e049c3348f091cf60b0c7c140fb809a3bf470d878900e601bc0168ec91d160b5c725810b1dcd028e23481ef059e0024015807907320e3c07d80a30f1201bc15e812714b219a495140a383de0134001802b0146002207dc46903de0134001802b00121134051ce17005a01fc3b4876d021e2034334804d1e12029c2578ec500da39ea001c02b0006028c01680090cea38ca001c00900560b3c05182f10062000c07d8fad091a44bc08a81750926471c77540fb80120b3c0d181a702d5028e167802b00120bc415780a300aa104c167802b001203ec20e841f00fe1da48798143186239ec3a78f1e8287015403f80090346069c15d82730285107e03691d0883b090c0b640fb87320e3c15f8773083a104c8918c311cf603ec76440a3801200ac334805500fe1da408781ef001200ac20f80a300e211442f086751eb5114602a807f0ed243cc891842108a213bc7494451893613bc71b441f80aa01fc3b490f3021e07bc036806b083a108420f80a709de3a0220fc1ef00da01ac7fd441d8bc217a476a4337801219dc01540a388264ae495180a285e311548d742cf802a01140f742bb8ed61da485b90f3083e16442f090f11d690abe0158669001103ee029821300fe1da408790f3014e422c8bd8f08805700ac07d820b801210d47f4417382460222015c0fb005605ca0eec1e5008600a20b9c009034a068c0d38045091a3fa4076912f04e60a34755803102e63b340f3878900523c04026806d00e201fc7278e8d0ed61da485b90f321e21d3c40d85c11e5e3cdc94982ba82e700c403c805300fe1dac3b490b7021e43c42c8881f0436393c14e8117210e116a07ec5cd230d00ae07d804501f6002424680fd0f1200ac07d81a3034e03b4897827302e6205c3d6917300fe014c02781151c7d05ce00481a7034603b414687891d3a014c03f8769021e209c0b99176805700ac07d417382ea0a7484340fd81f603f40ee802b805600c401780090346069c24680ed051a05cc73141dd83ba0114004820b091a015403f876b216e00240d181a701da09cc14688170cda3eb2105c0090346069c77e84870112045c0768e4704e60a340278ea300fe1e9c40b41dd894a01e400481ab88b63fa207ec0fb01fa079c0ee81ab1e12176400481a5034e011401481ad009a20fa0d5c0090346069c02a85db224601fc3b590b7041601140d5848d102e09cc076420b8012126c2488edd008a12340d181a702ea039c0768117051a3eb20eec1e7001206940d3802b000600c40d581ad0e4a469c0ba41ad8a7e068c29a852d0a76069c0b591b28357068c0d3816b1d6905d60d181a71c7605ae246828d01d903f607e805307320e3c15f80fb02d605d400a802b00fe195c85f417582d6014c00481a3034e05d4243808901da045c1468e551d6a00c432b807e82eb05ac784853f0a6a14b429d8f1f21a21dcc85d416b80a600240d181a7014e1efc3db827322e601fc0158143891a03b207ec0fb00f200240d181a71d8a3b5402a8edd1d3a173c0b6828d0086096c10880ed0616121c76c8ec90b761eea07dc1ef009a06b407d806d00d603f4157814302d6383c7628e81005a176c7e4416b83de03ec03680fd035a0abc0a1816b005a00bc70b8e271c0a211c2dd84e31c5505ae0f7804d00fe1da40879177054e07bc036806b2065050e0f7804d1c3e3b34797802d22d503f6004861703de03ec035806d035a0134336866b028605ac78980fd020a198421f85a503de03ec03681ad00f205d40f780fb00da03c400a8079001206ac5178a172172))))) (q (q (q (ReplayFast.packedGroup 6 0x35aa8bbc6bb0d7a37128b4d0090fc1453e18a80470625450e00e801501d13a2e0fe8e8a85070f64141878ea26b15dc1ef81c4a24f0f0c35685590e2d448e1ef8282a237064c88a50af87be42ba88ac20d007a0c42888c42308b5443e1e9857307e240fc7cf510d8426442e32580f1058108261048316a20b39ec38f510383d2079c15f51018afa1cca87ac3c10602438e0b19038a06b49241ef85772069436616182bf00da44aa860c10924f508361889037041942fe11282c0a1771bfc8d050b5a10e01c415e432787b215dc1988327038942a642985732485244e37e8912a11701040218316a10f0b0c15e85f7047541ee2ab90c09c4f157c1e08e26a09f43ac6c24e8d89aa15020afc3c102be3a324dfc9bf005140e681b91c9062109162bb83df2092411412250378622174c18a478d82c6167418b82df0f1940ce3258684a04f21a4390501b8aba18ec38b5009a08a0cc27fdc60d04b50ab61ea90450fa20ab43eb4feda0a21fa27edc5f90da93f363b188689f930b6c2ef4efd87ca3bf279fc7971e7d3f061ed83dd17fd18ae32c862a9f7f18f43ba4fafa0c20fc27d5c06300ce0af27d4c17d246d3e0e1c9830505253dae1f1874307f93d8639c83fc9ce31acc0b38e709eb70ed48294e6d87be15dc73692489e9f1ae46b34f498a7614d42824ee787be3b9a729c3b51ca53d0e16d83489cab0ed42a78e549e7f217c385402b80560a4279dc18d04a53cce3cd81c49e5f181c2da4f2b8d76170278fc5ed0da93c6e2b883df057605bc7364f1387ba480a181c303073d391e1da8e469dcf099415e908501e2192c77390ae9e130f8c77e4237a41608dc3964f0585860af42fb8f0180ce08ea77ec73d07f93bbe0c983109dd7097412a806722793b9e82392488603156c1804ee38a9611b43844ed9846e425c11a80710a113b562ab92189da3155c8264ecd8a963b261d487069d8b1b3c3994eb981e249a275ac18104260d3a757c6b306611c6e1d383a515f10ab6156871a8c5718ac8f44eab82ba0c5a751c6b30c961c8274ec1f705293a5e292925a8ccb199486a4e938c7e0a52748c7e1209243ac6e04e8d83fa0c42745c15906213a1e31d90e29d031cd45b24e7f8ae6406a73dc83f10d505268eb8508828b05fc2128508800b052400281449ce30cc4736d0470389091619882450389398e0f58dce9c870f4c7214e5fa49242a48574e5b81e20b0a72cc85523f93956384908102d5394e42a87910a9e05ac38480b70c4241a2727c5252441392e1c583109c8f21543c883bf0a9e0bc40b587090726409a721c85310be38fe141883e9c77018c0504ced81c633b271bc69b0b3938ce0fb82549c5f13348ac437d816e431a156c37d055a0cb2715c1a505ba4152711c54f076a388c0d9431b84060c6a713c15f24dd388e84087e89c370d6c5964e13896e3e1a707c69b0e0d382e03882389c130d6c61548498c1a2122702c4b9062d380e82581c69bff0f3c1e88ba49be702dc0b54def86b62f1a6f1c393070a0e646184ddb87260e141894dd785be1a626e9c54b0a9e2d3a6e7c2dd005137261df905520e20b7c2da4cf5a092071a676c55f0379323e0b6831890f31b3443c4b73857e2dcc1614c3987d61bec36686c7186341c47f6839e98330f441e68bc6925b0f3c4964b7380da08ea56dc1f704ad24b61e68ccc92270b7c1cf490d873e41c413485b491cb081414a489784060a52180c16303790a66180829890f31b1c2da48498442027c12d4847879a418a41fc76507e120e633088278c1a1a0240dc571038d20361e881c68fb70f1407182968f93198c8f447c783ee05d418847bb84d2187a3c3c60d0f0d1ece0b787ab8ae207123d3c1ff04b91e360ff85b48f0f027c3c1c1f704b91dd613282928ee7196c32f85b48ed70f5c80441978dee065a228c55d08a101ee2f4807a8e9f1774420474587524a0a394c3b10f0d1c9602980808caf10fc8804655875648ea21cc4390f7519462ed8faa8bcb012442445df87d2492a162c08d05891766017892c8b8315dc81b459d8782450a2cdc3bf23e9164e2248fa88b23100c3e3456d88061f22265c40309950b660f182d888bf100422f441f8762107a198c57706610aee1ec82ba82d70ed40b5452d8b921eaa274c6e52235042e2e7810a8973012c81c44b3877a1d1224bc56124c9121e22c9178890b012c8a744518df2120c23d910f212910c61ef9049208a15dc19881c50d66059c283441f8a9a4a2a20ec54d07e241849454337a1723fa4148416182c206f2199c2a924910cc61ef871c85e30ed42a7879110aa06cc8ea87e885af0f0c0ae86ad06290b3e1109028857715bc7d742af8af60fa4397429b8aa612ec2c742838aee412482281c5064a1c7210fc73d21c9082e1c68381052506fe0528033191d06b61ec907a8357436438e419d87ce06fa0bac393070607dc1494173857e0b0c05591a682d7153c0da41438c7e0a5a090c64721c5045e1f586610e59042e021828d0421022e23e84890a810226199837b066101ee3b7918d0fdd003e0d281a703b900267e0821a80070024001800f0506022c03d91b51bc501ee045800f000602246f3807b1b9e0a0c00481a50a6a14ec0d38413092610dc8688ddb03ce01147f4802900e2374c28284ef0c1a311a045c00f0006022414180090356000c0078deb00f6) (ReplayFast.packedGroup 6 0xe3c1a44fc785e60bd47e353a1863a043c8a840c38502030a9cfc03100fd44662f491189cf739ec91753638ad24d8c917539d8af247ca9cdc52f0b1d06ae2b481aaa73315448264299877e0e4c14c53979eb6468c0e2539585b60d8c8f75393877a1d0c743539187d61cb29c7c5ef08554d662a493590a2a10144fe462f8c5e47a29c6c6410d521c5a9c5c3df24054e261d1923aa70f03e42505385875a06ca424c36710914aae01892aaa6b70e9c9ad51dd86ce47729c1c36d22b91f2613687c89ba7151c6e94e7f87ba39fa881c399000618841c3829682e7440c0b947dd87b21f727e8c1671fa121460308850a703102c7e98028a6ef0e9c9bb42e5834a0b929a8c1e726a14dfe18984e306214df61d98706a6f70ec40da4b7f8ad215ac5bf535b87624d6a9bcc01d002a03b29bbcfaf036913560a684d4a6eb41147ba5081a102204a821c2f102d60e4c821484b87a2212a9b9c81314854cc69988a0ea6e34c7c307536f9046161284ed09d0b094db62fe85b4a6d713943579369808a10427c2cf850a054d9e137861ea6cb14dc29484e4a6c74c0c43441ab835616129b0c569245d4d4e0f29352a6bf158438b535d87a6065a9adc3b5190d0c061e08300a3e3111c8f84fd389a23f4a9acc5490a8a27fa896c2df225910761d8841ca6af18f48934f838a2a30f218dc3bf04060c6c7c18310a6ab0e9c0da535383d20a4a845d08b227d3ec60b3850889ab13547d84b3f8a2a2cfa582c51516094d462fe8636a69f3dd4657534d84fe3eb29a5c1811e854bce9798a0ca13f181c84f53498b8a17241895347a61e2a2a9a2c6bb16553e0e1df8f829ea716947a9534383461d2436d85610a814d0698d9298a63f079498f47678ad61d9c0e1533f910a0b24440533d813e4a1299dc5151ae14ce628a8da8a66f2f3c5c3841f15954cd606a8028a6670b6c1f483489f630b747d841078b42041a998ca550f66297a997c6af06254cb62a385490a8a2d42896c6a722594cae1c5912ca653151c2a28aa8a64f1734340490d877e2432992c4d30d8a141a991c90f0592242a990c5150a222d0a98fc1e704a54c763c8841ea5270fa43639292a6370e9c1d283a915f54c66034803d0141427684e81c49c070f447015317807a38ea97ed2fd14294c561c9838506313f4e16e8fd2a6271724405531180d601b47a1530f94b64c361648a46a617151c2a28beca6131ecc53c515987820c048ac86af0ea94c1e28a8a58a5d74bac51653058a8e15146bf4dcfa0e2373c1cf4e3386da38ca981c7df0b0931362888c4ca60301ac031819aa34b07dc8d252ff90aa204a97eca0d0592283a97dc56b07a24be62c2909d038d4bde1e6832ca5eb3bd40e352f390262882978c35b17092dae2888a3496d32dac1648b68a5d74bac51352ef874a0ea452752ed8c4a1d12975c2c91449397e822904904ca0f9c72f52e987a60f445ff44c989921432959c55921d21c4a6efc3b50f2221540b58ddf016e4aca973d0790e114b9616a92bca5c744ac0de52e182ae06f296fc22904b54b762e986b0a5b730ac611835718654a0e9418d42a5b3005c00a8108a5af083c00f85a505cd4b562be8730a5a70b9c1cf52578afa495a968c36507f94b3e1b681fd012a094a966c69505cd0cbe1eb832ea597067c0d08ad4a3bb05e48ee4ced878a33b2964c18f230505862ad83c501ba0582963c3ad242146fe1f391bea58b0e8c1d28c6ca5870ea4384451f8f9a19541bf42ada08a0ab428f8f9ea5830a7c19546938bf21a4a886c721215e443419652bf87ae0f7c6b552bd84c20eac1bf52bb8c7e1f6a8c5c5ab231539c61f3822107be15dc1678e71069504861e381208fcb0b541e691ab0fca0cb2860c0250042430295cc1fb05293cbe3058f2ea3eb0ee48fa52b7a2961392959c62105294abe34886b08f2b0f5416a8794a5531b3c8c152a3a0fe1f8a8dbc3e3077246da950cd11253f0e9c94dd1ab252f1aec8b45295a52a34741ad8d10a52b0d741ac8d50a5270b8c1a5529184420f9c77342fd85aa0bf2882c3d322094a0616a92809e9f1aec7a7528f8332095a940c35725010b9637e82e5073d4a3682490451cbd4a2e1d19242855b0b54156528386ae35a2937c3b524dd49ee0fc809504b949be432886b20a620fa932c1e503ce0952925c2e10699491e2ee821c855b1bdc35d82aca4870f4c91dc35d07e148e63f090452405484635d9210a433059c359881084f709ec3eb44b7896e1834343521187b20d6416a81a10aee0cc42e087dd10ce03c412f87d524220af2907c6b901e21702905c68d0da947f61f191f586de0ff2762c3e91d89478e2f785b4a36b1a6c8da51e1833a0e4c1675053876a414a8eec2e1059d476e078819ca3ab1acc908475b827e05043ad51cd845a0af28e5c2e1073d472602191c78b92083a8dfd049208a09141c98e5ea36f099483f88650f36397a8dac1ed05f946ce8339079240541de83b879aa15342a483351af8d66460a8d6c7e323570f341f8507f876a153c3c8885520fd397e1ef8e5e8f670f5c3d951a78b421ac28d0c8530fd541fe0b5907f0e11466e2a79199a00a486a829c79110aa414c17b87e8865f05bc2b8832f241e07128cbc5c50d6146561f183fc9e7f153c1da8f3f02d5463614b829300861ed28bdc0250036039a020c04300820c428bcd1771e9e)) (q (ReplayFast.packedGroup 6 0x16ec78686930dca3d7a73ac6fd0df2086c73a81f50dd63c3273ace75086a112c3a78f069ceb17541cd83890a5614e43aa84e5052e3e42726ce4d088e180a726c6ff0a7a0e74299852b1dfe3c8c34986df1e49085e09a8449042d0d1686d80a71e423bfc1758e4c86131bf437c821a842f014c09a85dd06a2029c1a2821706160c247aa8e750b7600bc10ec6031d4e1c9210bc053014e17542ee821d063a1bfc29e839d0a6614ac37d81e5042e3d643498f0b01063af63b490f32232139c36b421780a6029c37e86f90dbe085a40fc5d50dfe1be418581f71e8a38b42468648868b04d41a885dd00a608747c485f3068a020c2f3c5dd0dfa1be43b4917321e620dc88c86030d7a16ec10d8f5e868b3e242f985f50dfa1be478886df1e1a086e18592dc842f4b747aa413586a2093402e81e51bda3b3c7bc8f7700963e242eb85f50be63c0c79c881d1d1e086c3db881f1ca204d410b421b8fe60d1210bc0530dfe1bec10b8f390bce086c14e86670bea3af478142178dfe1bf437d85f320fa199c18e829d042d3dde7be8f7906a2093402e8ded0edf3b3c0298f31014e1edc8b9807d1c42010c3f985e303ca17548c38f03223a126c3b78e511d1e04d47bb4f7d9ef20d44126805d1bda3b3c0298f7d1e62029c3db87bf22e609cc03f802f1cde3e4618484849efb0d441268f191ef23b3c7be8f910bea3e227c8cf89049a3c0c02e8ded03ca17cc79c881d1d1e012c32b813580d600b40178e21026a39ba7bececf0dfe0e6c1c886fb057a394433390d10bea3c0a7bdc43f1e053de61a8824d1d9e01746f68f791e06381c1b684849ef3093402e843f1bd93dde767805322d63cc2703cf890bea3cc413992a49ab31ae47b24d099a1235241ac8d1699a3458c88c4cc98dfe1bf48f147ef805a00bc703435180ba096c3038f8884970e6c1c882bf0df63b1c7858323054e332c35c8cd081471bf437d8f1e80bb0904125805d086a06340518597072e0e441a485330df614e4127c5050dad086621e8ee48147028c12584b2836f3bec3738f648147063412782411d9e092c7768e8f01463c0c2f48193135e39ba051c24f04823b3c02e84350496063405182a7054a3cc41758e5081473b3c7768e8f086a028c1758f310bc6064c737916509ce13c41a88f3881473b3c7768e8f06420e5c1c88349086a0e6c15e81b71e62028c0c98e6f0432178c8b284e706a1086629985391e7a163466685070a1e332a0dbc6ff0df6046a051cf191ca23cc424a8cc880bb093c120824b036e028c0878eed1d9e01740c68e8e80bb1bfc37d805d0fde0c8405385d7042e3df479841b78146043c12582410dfe0e4437d8397031a0d240db85dd21b6356437e85330df614e47428e3900c6086474c8f771d12141403086dd014e17cc74a4f778bf23e2210cc5330a721acc19191c30a0e086474482a71fe23a526acc05d0fde45f410d80a71de63be414e8f8e836f09040c680a321e63a0c0db8f790ede3b1a0dbc18d04823a0c1258ec3072e0e441a485330a7206dc2fc8edf0a0e13c4192809f1ab106de37f86fd03ca16d42e98f76823717d433340a39062092c120824f036e3bb47678f7b1e06470c1278241049620c40db8ecf1ef63c0c2f480611e723e4410d87b70fe6446427380a30be63e4a051cecf07360e4415f8f3101463e947288f19023604327c9c6fd0df61b4a7c8c24f1e72090476786ff0df60a741538f311f1f17cc3334f898dfe1bf40f285d50b693dee127824104963dea7bec29d0ccd3dee7678eed0dfe0e6c29e86fd073a14cc1c8852b072e07942ea844f0d2616d479c834b0bea0c8c15f8f31054e33120dbc6ff0a7a0e74299852b03ca06dc2ea869309653dde3768eda836f3ddc0db4f798bb617747634f778dfe1bf40f285d50b6a17cc2594f678dce3b7a259c6f103e31b9477c41b7836e1bc477241b7836e1bc477941b78bb6180c2dc81b71f4a1bc4778864d1dd106de3788ec2806f12ec26286730ce203ac7ce84b3098a12ec07580370ce63d9a07dc061001100de26284bb0ce212fc0db803700c642e407d9098806f06dc25f8ff9098a12ec075866d0ce600dc7fc8f7c806f131425d80eb097e12940f885bd1eee177402c86031ef620cc13f90b7006d3dde2de8f911f1e09fc2ed8fa3006d07c625d84bf03e242e47c441f18b723ddc7c78f7900b301640f84f778b72176c7c98603106243cc0c6876f1eed3e4e2dc805b1f2607c61528008836f12fc7fc84c5097603ac33686730ffe3df47cd8f8d0bb603ac25285bd0c0620cc85b803704fe3e8201bcc8b15e232340f890f108ba15341d68037036e11c27bec43d1f351ffe033803d04820282259cf7d098a12ec33884bf096610fc03c8a2f2172095a259c4c5097603ac33884bf09661ffc2fa8ff50856007400a857921ba11247108e1f082208f47ccc5d127311ffe2248f988967131425d866d0ce612fc2528899148a2a6454b89fd08ba1ffc3128a9f0aaa12cc3878a890592296432d865f21d11ffe2a684750ffe1e5c20f4f7d898a12ec0758673097e46147cd84bf09761314339866d0ce203ac7ce84411dba28bc5228a97275608fc7c491f90c4a00bc54f8f7d0aaa138c38753ab80f242e412e40098bba0022813c57707ba43ac32787a1204d4ea625e863f0d054e9e1ad91aaa74b14948f953a3872a) (q (ReplayFast.packedGroup 6 0xf47c485d7006a0174055816d00f238647728ec7005a213437382a71e2217cc78540798c023e242eb805d097209cc2ea80350dfe14f41ce85330a56079434985f500f2044c77982b11d85044e7b380530dce1efc7ac40ab80ba12e41398f891e0e3b4c2fa80530f7e3d02030c413094a3e242ea86ff0dfa01842f8911308b6017425c84a51f0e42e2030c0351f120184089803d00ba02ac2f585f31e5a3b3c79c816d00f22142055c03d00ba02ac01e8f8900ba00d47d28f411e6205b42f681df1eb200b4428411387360e446ee8ded0bd60afc6fa8491054e18146714061806a01840898ddd1f4a37d2089c60108263e242ff803d00ba00d437d80550226120c03f802d03be05b473c44838ed24e8475e41df9f4a38a2089c03d00ba02ae7698ed702da24dc70840618c0200f47c4805d0be601840558ed31dbe05b403c865681573e242f9803d01f600d4055872481f718042ea805d005e01e40b6800d1ce61b9c1258ef081573e242f9805d097209cc01a87690eda043c87987c322a24464168835b0d7a179c77c40798baa017401687ef04962b82030cf890be601748b38dfd0dce37841858e74807b12947c4862100f200f403087db1bca017425c862107360e2414b80350baa3e2403c803d00c237b42dc81130156175c37c86fb0826120c6ee861101f617cc301829d1bfa20c440e81df1baa036c8ec4483807a188425285d50dfe1bf424141139bda129437f86fd1ba201642418ddc80c300f402e84b90c420e6c1c482971f1200d462286c30bee044c0308e491e063b1c2dc805880c31b0c02e84b90c420e6c1c4829702263e242f985f7007a175c01a86890926390472e8e5100c216e4301883121e64642344cf890d8617cc2fb805d097218841cd8389052e3114089811f031a0e441cd82bd0a660e5c29c850d06a629fc62a8689054a286c556816f1d0531567208e3906523972361c621007a1b0a622c05d0972113c98c80db2171044e0318113225500f602e84b90c420e6c1c4829700f23e242eb804b006a14cc1c886fb072e38b42f585ed0be2184422c848701b6028498b806523060d4c622803d0926124472b4c459b42369c6ab8f1b17b918466f28df51bba184424882a72242447261ac53307221bec1cb8539031a0d2412740798c4201e2570ce211c621b9c70a4079894a3e2403c8e2d0fb717d4340407980ba12e41cd8389052e3e2401a80790c0a42e406d8a2e80f3017425c839b07120a5c05b8079094a3e2401a86f90df6116c34090b90cbe1f6c5708c35182e30ec61e854f076a06d47e68e7e8fff092c272421d8bba08723a6d1851da51b0e2528680807b00f478542859dca0e441cb85ed0be23c441428ec685630a9c426403d807a192c01a805d07360e443ff8e3b1d8e392416382b114b11afe3758f2280b7016c249918883bf43cc08783ff03be454488c86bf0d861d3462a862318891c9e37d8f2d0e4e003273ccfa51e8130963748e788b93064c737449b8dfa1bec19dc5fb06761b52142c34b1849092e023828483eb0a9c60b4035886a42e401a849b00ba011c0ae91c6828739146f284451dfd00d624d805d0a5614e40a191c90b32139424d843500ba172430785eb0bda17c401a81f50a660e441cb853906160d2c2818e451e22092c7724e45887e10dc6f4414380ba12e41cd83890285126e24d803503ea3dec6f6449b806a07d4224843d1bc9086687d8de908823bfa01ac05d22ce0e4476d806300ca019c0fa86ff07361bf41cb81e5010e00d47248ec71d12086478185c90b6a0af42f682a506a63c441948a5484333b6c03281f51d12019c763808700ba0e441cb821906aa0c841a48a2a806b10f401a421983ea14ac29c821921be42ca01acedb0722018c299806500ce07d402e839b0a720af47c48e8f0bda17ac286819907220e5c1a980351d063a5471c82a50936306a01ac0351c82391475f8e5c806b00d47618edf1dae13d419282a9199500d601a8ef31eb23afe27a8fd09d1f0e441cd82bd1ca23b3c15281991d1e3b3c1c883971d7e3bb276dc43500ba00f477b80a083eb10d476d81f51e8b017498c8ef787360e2425c90ff21713b6e2248e079c5a07942ea83511d9e017470384b883eb10d47168ded088607d46f44e758dbe37e20fac05d097217541cd838903ea399e3aa8296903f37d46ee839b07220afc40f4e2d83ca1724664481f854e30523f8c6f10dd63bda36ec5fb1dca3c0c3738f108907444c34043518dfe1bf49b641f18bee1bfc37d84930cce0ae46e8405d80ba090c0f8823f1dda3e24184c5fb0dd23ce20f8c6f100ba3e242fd823f03e104d637e86fb0bf60d1c36e407d8dfa1bec2fd86d280bb01f41a8813500ba3b1c083c53303ca175429586ff0a7a0e743498edf06121b7c76d405d9f12012c02e807d1bba0d4409a824d08260154083845b1d961fc42488ed70be61b9476f410780fa04d402e8ddd020e00bc73384e30dd63b6a083c07d06a204d402e8ddd1f12093437e86f923f23b4c24186eb020e3b6c56d92dc8e9f45d432842178dfa1bec7ed407d80ba01f409a821704371bac6fc421786120d4203ec351026a085c3db9173021e20c410d84410612014c03e874f0dd638b440f810b1e89086e10b810f106204d42ee83510dfa1be473a821b1d4f175437f853d073a14cc29581e51c9a) (ReplayFast.packedGroup 6 0x19479e807b1eba17ac37f86fd026901ee03d864b04260e6c1c882bf03e901ee325821300ca3cf437f839b0dfa0e4415f82a7129a3cba02fc0651e7a014478a8063010201ec7ae85e100be1fd43dc80fb0ef63b8207dc5330a7203ea02fd11908423b8402f90d31d3501ee0328f3d00a23c5403186ff0dfa17ac03d81359232166207dd0d30936143203dc02f00f63b02040c0651e7a014478a8063005e3b0461b807b848e09447708e01223200c43fa87710e49019603d80511e2a10f403186fb09363b8403286d7063a0cf40b68cd080cb014478a843d0bb6139c032911880f71b947b24065805e3b043f988370c39014602880650bde01ec7b2406580a23d94032807b8dca3cf2032c6ff0dfa171c88f842e80a3014479e85f91ffa1bfc37e85c7223d01462fc805122fe3802028d1071d36018c0178ec10062014422480810ed2043c24d82171dc20c74923406380c63bec07d80a31c69018e03d8f3d00c6079c0328f1506a23bec37685d11ec501ee03181e700ca3c542e3835080cb018c0f386ff0dfa206420980630dfa14cc1c886fb072e14e4032884f069901960318347036d018e18e802f1d82018c7008391072e3b841a58349220e3c548a887b722e64aaa031cefb073614cc1c883970a7201ec031806700d2019473082bd1dc23c5474d8349054a0c8460a8f650a1a13d4665407b80f63b848c286fd0a661bec29c8135109e140a09acf1510ae13bc77d81351c6b1ba47b244ef9e2a3bec0178ec1071214cc1cb85391d36141427781931cfa0c441798d2690af079c37f86fd087a206679e864d8be216662e385b480f73bec0c68e9b0b323c5440c807b0f6242dc0f9459987220e5c1098349042e3a6c109802f1df614cc29c8f650a0e13c442b82551fa107ce0178ec1086e10f47948f3d0b32193471a81f31ea1305601786fd0df6305478f8eea88ff06f427280450ba211fc2084ebd87ce099416d8fe31c56069c881804100524c448e64ea787260e1418845b184fa16c2068c0c92669031606880c49d2b173c8dd4e8f82aa489a744c37507e13a0e73f904721d539e61b182489ceb0d548df4e73894a4c0a735c3a7274d399e08e92288bcf4124822903b0bce48ba72ec57b0e55395e1d383089c9b0fa43984e4b8afa47ca718c3e11c6120d61f288349c930f8c8424e4181ae0a4271cc73921c938c61af91e49c5b151c9be4e1587f60972703c02f269930d61cd8c349bfb41e44094df9894a161232bc3b70cad378613f8f8c9bab03c481a4ceda5ce492262ac0f1188b02dc0934c35805e0a4a570d271083d21861d8828103692146017839b07120a4a41ac3bd1ec1209616d820c903f1ff4412481d84ca1b761f586dc8fff12a42c247ef876e0dac77e47db8c7648f23dfcf3b06911df672583fc8edf0f1c31e87108edb0f1c8ce437b86ba1a841d487eb10c2217c1bd883e81b30364180472782ae33b2375c5590dcf1d0c31e92508dbb198416146c38e861c52349d051253118461e986108d130f240de465786be1df2300c3b70c0118461d192392485166e16a83590d7a0cba0bac1750b35180e83081b28c030b6c1af83148bcf059c2ecc6b30a1116ee2aa857b0e6e163a2c9c5790a0915fe1f190f889271554241c5790b1d115e2be854088ab15ac1eb909c889f0b6c1df9226866b420420f432386c64d2a184c3d307e10ac61da879110aa3b8c0b542ab8d3604f4711424b816e39520efc6770529015602a80310afd04c698f891682271ab49ca4107a41a1392030d0b901b612e202ec5bd0ca100f62fc9180806b012c0178789066900be01780351f1201748b380611dd20c2c79186eb0dc200f2030c6e90de200f679285ed1e3100d602e85d509720e6c1c48113007a01748b3830b02623e2401a845708aa112c083845508ae3e2401a80610dd21bc43398f391bda17ec3b7416d89de3a6a089c2ab1ccd041e37d8e691dda378477284b30bf63b0c241859281f73bec030c6f11e7900f602e803d0baa092c295853909c900f602e916707120e5c8f7402f80c23e2401e85fb0bf230d4017403d80c212cc01e40ab876a418c7e74061805e175402e852b0a72018203ccf0b09da3d6201ec02f00ba17542958539007a018686f87fe807b00bc01e845900c23c0c7c48035015500f60178061007a3e2402e9167097200d485c807901f618fc78340fb82ba0e2429983970a720c5405585ed0a0618fc39386e91de102ae77680ab06123b3a055d1c31f4a3ce42f98f3080f342e4017805d0baa14e486f824b23bd01862278f44805f175402e806100f2092c05580fb1c0e3e242eb80351e0639ac2f585f1005e3c2c1588ec681f702ac02e85d500f2092c8b3830b00c212947c485d7097209cc01a86ff0dfa079407d8f0d1cd616ec017821d1c9a3b1c41a883722261f0c8b98f0b059a4ab42ec829d1c923a2419c924c81f707942ea835100f2041c7c4805d22ce02ac0f285d50a6614ac37f853d073a1a4c03c830b00c200f425285d7006a014c07d807f22e620dc75340ab80ba459c03c830b00c237946fc8e2d0dd637b203cc0611f12175402e86ff0a7a0e7429983910a560e5c0f280791bca37841a886930bea37741a58dfd0646207a03cc0611f1201e42f885fd0db901e6030805d097209cc7c480791c0e3c0c76385eb00a61efc785407980c2)))) (q (q (ReplayFast.packedGroup 6 0x17cc28d9094823701bc216410f8c2e17d42da40a390ca21a43c887a1014503ee429885d20921d8c051c1c701033d6c0df816a80ff15e482b407b82f205f406840798c3202bc2334069849a4c4a032c3b70ef9018e21785a908cd017e0348ffe80bb3fac1a68234809f411473f4001809e000401786f907120e5c25987f109c60c448a5405b86ae46aa029c5330df614e410b824e80a31bf437c9148809f013c029805080b34c7c7974055a64604c2028c0510002171c37f86fd00aa33242da85f10bda19ec0a1860700ca0a1202ac5ad26e1014e0278001005e1bf41c4853307221be41cb8539031a064c18880530072047c2c383490146141c0948059232e015202cc5390a66141c017839707120c4402c805b1d0a3b0c77c882f1dc9016e1c883970692016c3748e9880b7016c76f8f110bd226ba02dc32509e2343a02ccc251cd1014e028867500a5015601780551d423aec17b8e6480ab39dc17a82f91cd1014e295853d00a2121c33d848e809f00040178389072e014c027805500b20c440178ead07360e2404c805b1c420a4413e8a3e80b700bc75680811fd23cb413f8a3e80b3064c029405580a600bc75680551dd9013e0178eed07120e5c02c937f009d01660178ead05ea0bcc79a84e31cdd015617985c880a700bc7568eed07120e5c12e805306263cd417a804f805e3ab40408c0504fe09f40274053805e1bf41c486f9072e138c2e883110d61013e7108fe91e590006000805107f6163436d4031a5fe1f8a016c54f26ed00060cc808100be0144017802d00a601640008fad1d5a3acc6ec8ea5088e16e43288c090d0220c412b90f300b6013c71e4001805e1bec02a82190b7a3254604825700ba20cc41890b721e6205c00080311bd2379421c918903e237d202ec05d1dfe176c30e405d80ba187435b849b1e21015678c8f2d1bda3c0c2df843b00a9016602980810dfe1be42e68fe90c9219ac02c8f191bda388478189371e61016602c802f0dfa1bec10c8933192a3024646863704ae175c112861d18ba20cc32790b70b6e38a202cc02f00c5014e01780531fd219ac02c80639f5a37647528e0d126e3ada02cc27d1c42373476e8e1880a700bc029806300b23acc7968edd1e0d0166031802f04fe3ab475284470b721d3a027c6ff0df617dc15c8666805b017c028802f005a013c03180591d5a09fc7964063805e376413f8df080b3014402f802d009e014c017844700b23acc2de8031043a1d3202cc053088e00bc2dc827f230a3a7c02c868105d638f2029ce071e39013e209802f009e018c7d68de90062205c3d2810f00a63b2c0f383510ba21afa031c02d00c60bac3404063809e020403191851ba200bc1cd839104ae0af44a98ddc80c700bc2238c09230a095a027c063005a00bc37f86fb1d5a3c647968ded0b7e00c487887a90f5a20ec3e19173059a0a7402784692382046c798404f808a02040278e51022a44fa027c02f1d5a00c4027844500fd018e01680810a7a14ac247806300f23c647968e2108da291c7ab868080f300b4031852b0a7a123c040802f00f201ec6f88dcd08da03ec60589350ba20d4412b407b888e01ea07dc06300f6111c10d4063805e03ec0318eb281f709fc13e8e2480f71a047ab8a4480f3104c0178fad1bd238742db87a5021e014c76581e706a2174403c86df1e45014e0298344805b020401786ff0dfa1be42e68fe90c9219ac9a8825701f600b47d68e1d1e423b2c15385b0805b0e6c1c882bf005a00bc6ee8e9f1dae47c4708402d805e177409a807b1bb23adc7068447054e00b4426407b8b7a09f403d8dcc826b30246018447054e37d207dc02f1d5a37b47108f311d9e09f49524081805e0e6c1c482911fd230d203dc4470062087203ccf2509363b2a02fc6ff0dfa017c0f3864c80c70a04706405f80a2017c337867b235200bc1cd83890722094433a82bf052601e46fa8f2100f61114499806280f301e40178fad1d96020478e4079805e01e46ee8dd91be20206153827f1252018a03cc02f088a01e47698eb3054e178c0299193273d01e6031802f1266253413f82a71d3d018e3058cc880bf0144337805100be018c032825107360e4415f85390a66140c37f86fd0df619ec303860b1c8a16d44d889b9135a2534327807880cb14e42998503005e0e6c1c483910cde19d433d82bf052601947658edf1dae10dc24884ed1b410196032807b054e305c60d8415183901ee0178eb704fe3d02032cc0d181210546074063805e0e6c1c483911d4a3b1c031866f0cea0afc78582931e0e0a9c13f8c0280c700bc75282511bca00c402986751e0e16fc13f90f10f4a043c053866f1e15017e299853900f5014602f80651e7a014478a80630a661bec29c8081087e10dc7008f2904a2121c8f38f830976140c2898dc48103019479e805100c614cc29c808100f7028c899807a8103014429985390a063d94040805f00ca3cf40288f1500c603ec74d8f6507220e5c21f88571c023b841a98251065230a207dc05f00ca3cf40288f1500c6434c77086bb22a21ec485b843f03e63802040c0651e7a014478a84e700f613b47b2407b8dfa1bec2f686d280bf019479e80630df6017c273807b1dc2091c03e8d59187901ee0328f3d00be1bfc37e86fb00f63d742f580810c1616d44dc84e70dfa1bec3698d588103) (q (ReplayFast.packedGroup 6 0x231446a836d0b36230a07fc0ff07e51106857910b249103fe2d681e7004207941b3818f253a16b42d991f30b621422072c05107e601340f381e50332075412b899f0c1a14544c6405187e60db42cc80ff07e6039444485a7003616cc0128367031e065444786b100a221d41e485610b3606f4453844101d10396026889301fe0fcc1aa85a703ce006c2d981e5004a039443883670332223c35882570c1a22642a983cd0e82126c2db889e81ff03fc1f9835503ce07941b3836d032a066412b85e30bae17842e784970792158433a87168b9f178c2e7861d118623ac4b6895d0ad60b340b785f28c3b178c30e88c5130214442f9461d8c3a24042ac84e5099a18be28888fc8c3b166c2f988d50ab24132301c56b0a920fc49bb87e10fce02dc82487df038e161407884a5024d17ce2ac84e5099a276449c841d137a101428a89b08bc30754444888f10ea166c9cc88a68baf17840e781d50bad17862e785e107e2072c3f18889115a22c42f4c85524a9178e1e883cd11d917862e783f10fc621542f0892b117e419c49f45e18bc2279446e8511083a277476889c48bc30fc43f188550bc2230c92a88d88bc30fc43f187910a9e218405545d7803607940128881111e039443888b10a7a0f342eb80aa8bbb198415f45db827a4e6207fc3f3009a224c47881e7003607941b3809906da063c0ca897904ae25842cd8999099a477c27280ff2749173e1d183a5125516e62b4871e89eb231446188d911aa166c27a44418b5a16cc2668405091611042d8c57d0da90fce0f59265263e14ac0c6809f0b620fcc167933e87e722641f985538a2a22b21f9c88f06b60f34440818d03ca073c43a85db10e20fcc0b788a70b6e227c25d85528b6f107444045538af216b42d98553053619d439d848f0daa49b22d8c52b009a224a248c5610d110fce7e5827d1efd09d68b48e5683df05bc7ea404d809a0dac2db931f009a07940f7838103d63bba026c27511c6013443a427583de0f9413a8927009a22d213ac1ef03a615dc0d083e107ca16b42d981e50daa0fcc444888f04ea2202026c09900990fee15482a71f6909d635d83ab06b21f7413a8fe687f309841d587dc87ef1a8447543bb8d4225920f7c1ef0776074c2d385b30df21ac429e80011ec60fec248887a877707bc1c481eb03ca0dac9bf41ef83d207ac0f783bd0b9d07be1dd85b103d200840f583f703dd0eee2d885dd0b720edc49f85a70b661ac421c83b712560eec45f81e507f2388c8109007027a3f1a2dcc5b10b7217760f4802103d607be1cf81a30bb607ba2dcc3f9077616c42dc85db03ca0a046f045d78502175a2edc01b004a047c07245d784fe3e2a2d8c5b103d207ac2e7c39f03a616622dcc0030b7241c22e4c6a111b916fe7f2827d1f2916e62d885b707760edc2d385b307f21ac42dc85bf03ca0264440853d1e7e09f480345bf813222c22dcc09910e116c60f381e50b6216de0e9887a8b630fdc129404d83ce079402645998036008401281a301ca07ba29ec8b10d422222015c3b9003607a40f2802500564d4a29dc1e703d6439a295c099263d146e1ab850d9bbe46b227ac1cf117113c6202842e89df0f441e9890689db15bc9178ddf10c912ce3b292988937155414d84bb0c764882248c60d24c9121e2d681e70b6607ac1a4834f07d21b4a220c5ad004210ee2178508887324ac350893e88432444350892487fb15ac2bb85751b810e561c08348872318a41c887310a4a14c484a83850c3d0e461c0838d212a14a430f434790f21e121a2c6cb036d0cf604a81f904a50c16330873285971ab47f04173844240aa020cabd0d762a0a007c1d3053a0fb4139830522060cf41f18e2b04ca0edc1ca804102e60ff40ae8315062207dc337800f1f560d140f28ebd228a0b2c1c88efd068e30bc35e8c4e872314d429d8502868f45141a386bb16dd0b2e0018dfb1e6e3c3c22085db1082442416543478c9614d429d8e6d02ce143451a8f4b14550c1619e83e31c5609941db907112260c141a39041040a010c3b98172868f0f8c1db83fd02ba0c14146831704ca244c2e583510cd60d1c8e84351858646ec15e4305867a3f8c1f18265076e244c838906920be0a442e7835107220c1410185cf07c6165472486170bd637221c8c10f23ae3922182c3e3076e0994148905f04060cf482a83511cc63f8c84381030722075c0c680a120e203c418290690b9e244c1fe8efd0ee6384c33c92331c9217ec284900f084210e421d8447943612a450c443b9e56144455c443994fe12a453e4421943e2af454191770b810e4619e83e3076e0994148820320be3f8c83485cf07fa0e448eb867908b618fc208439187c60edc83483fd0cd639221a8c3b707c641a41fe866b068f44ec0368e48868b01bc03a82bc867b0edc1cb802f26fd0ca6017839b186a0a4433581728643007400a80e685f305bc1ac86bd07ae20b2166cef5038909061208f00850b05749cc425185b60d8c18a424f82861e3a126c26d0c5d052e2b0814b037908d682590ea843b04a4397421b8d961b142da4219a406085e81f8e5683eb099484d82bd20de3a5414841f3874e180c72b41f182ce06fe824903a836f15f4395416d8f2221547ad905b0e0d050e82490ea826b15ec2aa872f02521cc204bd38721d5023e04b808f005104c6356904c8253) (ReplayFast.packedGroup 6 0xa8c7ef866b1fb9006e0f281e90d6e086400d8021004e00944e28951137e0f3c3a2891b06aa14aa147c89f000616b42d381e703d216cc0f581e5051e0e7c48683c501f6001444283cf116202ac43d851b06aa1efc447428f8df600042ee88b110f60ea42a5860d0e12499442f821586aa20fa0edc69303b618f405b86211346395446480d71125076e34981e903ca0a4434983c5119218841e389a31caa038c1df89611f9e21743b18f5b0c7e264405d85a7027e00cc4a485b30d621a84449886f03ce076c0f2891705a214ac04c82570f820d9c33a875112f2085480640e38d26038c277889311e2079c0f481e5051e17cc148428f83ca07a435b88c90c9a188405b828f1caa3efc4d1464d91e2079c9a985f387023b9c1fb89a68bc3232429dc54f02d61e5c42f87ea89df1a4c015c1d3039a00aa071c69303ce0794071853b0c5e0fdc277843906aa14ac49288e30be6249c326926f088110e61d381e503d21adc1f887e31bbe10e449289050132180a29dc1e503d21adc0f381eb117a22e4002852b06da1be41e3835511864d4c1d1862109e2000c46f83eb073d0eee00d8021004e00949bb86510a9226fa071c0e30775146e1d3851a87770eec31f9353070243021ddc1e50c5e00141fb81e703d245ec14a82910c420e0415f866907760d549478925124e0f4c05543bba4ca21ea071c1e5078a038c1d483a30c5e24944b8836d09d9038e0f481e5078a0a4407193530c4218bc1fb83bb21820f9c29d835509da178229dc1e7253213c43f189c913d6215429d43bb87ee18841dd890707a60fc43f18855120a23dc29dc54b25850eee1fb862106aa241c35f853b10ca21541dd89048d7f0fdc4838569039e240229dc355245e1acc29d835b11d90eee0f581e50e0a4b0c34d854b06260eea35bc3c51c811a4e028890a89e313c494c468983ce07a415f82bd0c963752199c333215d19462a6937687ef079c0f483f68c5f0f1c7df461d878e18f49a945e38e6a18f491e45dd87a60f3c4ad45db8af61cc22a9c35b122914f633682c0890f0e9c2a681b2887308644f240fb81f625821fbc3eb0bb903ee002821912da25c407d86ef043225b4002897101f60fdc1e8843881f721b40ed8e230936214c82488eb07a215ac0e3903b00ae04ac07d44218d36176a1f9d24f0b1d086610c800507e60d54210836306da178c142869b074e03fc49244218b4e16cc358848687e7169c2d983f30d62086400285530842176c711442187e61084295853c8873153c1d381e507e203fc05593770fc60a046ef84388bc30d741ad895c8aa7169c2d986b112e20d742f08579074e0fc43f087e30f2213349cc813d270a15344e2855313d610c448245e187a20f4c30e8517120d0fce27683810bc108661f98219000a18bc28b81e503aa1934451888521d621d2326cddf0f3518be10c85170c5e0754442462f85920754440461d87a20f3c47345f39222242c2e7c3bf0b9d05ce1b081728bc30efc0ea90c1267d173e0f581e50b930c4c155831087e70754458434b81560a049bb4219800a0fcc2e483d30b6616b436981e703d608641aa835d069e0d2c0b3838109da23ac4b39203208e44d2276c1eb03ca4dfa10cc5c907a613b410c89dc89db17241e983a703ca153c2e780ff03e61a6c350813d09da259a2e7c3d3043117262d985ad0da627ac2e481e703d607941aa835d0696173c4ba45c9874e17243f19299120d17262a781e50f2221547ad87e90fd604f434d897509db0d8c18b43f3800a0fcc4f089891cd61f8482487b3120d0fce1e983f31cae1f84822920312f63f5c4e643f386aa07941ad898512f6245435c84ed07e5154e2bd85528a2f15ec92e44f18fc20bfe8249045088107be1ab80e58752211c383400581ca231417f80050d7607bc46f42ff81ca16b42d986d503df07bc07288c506b623741d485a70b6622e427886b11186172416a85b711b24e6409e82ff0f9a13d63f193a689e322e40f784f501ca231446e81e502ba0c5c34d85e111b215f41ad88dd079a0ea42d680210c5e14642a582cd119e059c278400583de13d407288c506b623741e681eb03ca3f9c2f982e902ba0c447e183bf000a22fc3c088150a2e09fc3a2451789ce16b401088d90a2e449403f41ef89ea0394462835b0b5a008401385b311aa1b6435e818703de22e22f9c5a70b661ac446185c9203d13d646e80e5118a0ea42f993a70fc6215430e88c30b92126c27a45f3831e17ca317c8dd07524e9c3f1939910aa383a2f9c8dd0c5e23642a385f28bc30ea42f0849a8c5f23742d680210af217cc2a588cf09e313c48f945f38be618761b688bc8be7039446288dd0752230c3f585e190be175e3b293a6890f06549cc40e591ba22e424388d50302175c46185b701ca23622ebc1e703d607941b18f430b9f0e049bf45b78a8e16c61d4835d0d261faa243c8b911ba121c1b188c30b92144446c83550752184494c88df0fc615ec42a87070a96233c2a9c73b0535121e273848702ce15c41e888dd0752154c461835d0599154e0f581e502ba0c441c083bf117e22f4164852b21822302072c1d510e1014602881cb01c9126e2a38ec881ff3fb41f840e587e60d9c07f80e500a20fcc24d836d0bc60d540cc81d50aa618bc48045538b3227642a989808b330e9c30145538b3614444b6449b9172))) (q (ReplayFast.packedGroup 6 0x129c4184249896a092426089bb0e820c94241851313c50c9619284c18aa2130412487410b1e158c40a86f7033e20b2260c6f70492481426284c110ee220c40c81a9102920660d08403080220644394325898a22da124c1d5116622dc40a83d30a961bd42018401033e21dc2bb883b0fea1fdc3ec852306aa059c434885d0f361e5c92483310fd242bc24386b3064a0aa444882f7110e092444544c18aee1302420c3cf07a223a241fc577101d1fb63f681769077068420184010a9649643e0483783aa21da418c0f9106120ce3f0928a905f0e3c1c380269007075445044b583aa12d23dcc7410b1d12d625a88768f6f1e446f945df85b60d8c2ef45db8ffa11da260c57311f512d63dc83ff080220bc2dd8737094a12d426088a1114a15d43db888707d6176c013864b07920f1c24e887311064c74401483187fe10042ba90a7038d20be41781d5116d20be0ea882f080a2282417c7b90aee1bdc0d0882d880610040ea92051106205440cc54d1fde107a40ac1cf03aa21ca3fac1a10806100429187a303891f061d492988f731f040ea87f50e7622943dc8517110d1fd60ea88b70f8220543e187f5039e07543e0854f10e5205e2a787f2902b15d42bb89d70ac61cec35f4807a0921e843f0886925321ba491747f58dea06842018401101e1f6442988651d921b8419847f387521bd40d084030802203c3f0885325321bbc76447f18d9e14223f2c09b03351f0e0eb81d511291f060ea88b28f7f072c45b47b9897e10040d087ad0aea100c37a87d90a96150c07c83ff0b1e15ec875879f0ec2128c327840513951ede2ba80f907fe1004252849f100e1e8c87547ad8f3643aa3d4c5f900bd1e960fd860b04b91e3635381e48f0b0c040b183c121ea0a1c1884781955212a4558477da24e1ab464741dd84ca0e0c170829303ba41ba3bdc3e704420afc278839306aa39c2199d049208a0cca3b9c40108061f623b8c3e7214106be7d781ae8ed3151c8028f748ea70f4c1d4854707e21ba43778fc526c11d3e32781968e9b18fc8464725871641ca382c3eb210907d62e5861903c9001600281f48b2b00142ca421d800a0872176c00505d90bbe00282ee85e700141794347800a0d1a047c005011d01ee002807a821f0014087421b800a086a094c0050251009e00280268ddb001475e40c5800a0312068c00501a100f6002803c8d1300149c04637800a4aca30ec0050f1916d600288788b5b001491a4553800a48ca258c0050ee5056e002815a88f3001493a43f7800a18da185c00524e50bfe0029224843300148c041eb800a43a20f4c00508f1079e00290e083cb00142da4029800a00a202ac04b061501462bc8432800b00143768050809b1d8c0da400580aa001448b861d0099001643d88e303ce07940f48927000a0b2448784f10d120f9c2a941e9800a0b241fb890e83cb07a40f283a5074e242c35b88bc80ab01540e5887a80ab238c3828917124a079c45e82190a9e24840ec86ed121601540f582c90502243c96183f710a60bfc49341eb87a2153c376890b066a246c25e856b075216b40f281b51caa1e3c31090491c9e40ec0e3816701e209fc09384b100be47ca02ac91707a2153c376890b07521bd40d081e703d602dc08f81b51caa4ddc3c78355209240ec0b3827900aa40a43eb831f12291c1602686ed84e6001236fc54508a914d61c785350e611afe2a884bf0b1d193682290490aee19340e246999f8a4e2a2edc3eb0bb51a4e7ba903f1cd519a68249045226a193690e83308be707ec3ba45e1a3ae3e121a1c6850c2e1a1a19fc343067e0e7a052c057014a1d4a2eec2e124a514ae03a852a8b9f068c2be84cd091516ce1e4935e8b4f17142e1870e86170c2c3da4595834a4894881455d87ce1bf484d86ff04ca0af4889863910a107d61f38265057a08b437c83c703ea48940d291ca83eb0f1c37c83e704ca440c86481f48a7715f429d44ed874613b2098c559026114ee0c092a88a5700bc2ca44838aa2120a1c8c7350721146e1dc9194860b0fac18241138786044a277c55d271912062e2914c85eb0e3417a4079890201e2276c3570fc910e61e090e28637056418d43fb87464a021ddc36d1d150bd61cd8de285e715f486a824d04350bbe2be821b0e5d0bb62be821d877a0f9410e42d185c61a6210ec739043a38e2150c15709210a3e8df87e083b70f2409ac7351d0d03ee2a38a390a8e1524071c1cb15c900ae13292ba804f1cdc09a4025878e191c87b402181b63a4a002c6930056001200dc3fb1f7a0a94805400581c61a4c0f481e500364d4c14a904107420f1c1e280b701f600142f089a2800b03ec05b8005043200841e7802701b60eec1aa8025033e02dc0f381e50dea05ac3c7879710be1fa417782f50fae0a7c15081151f4d009e00288b10a9e0d749bb4021800a14ec4ac401b81c61a4c0ed802107020f2c0f481e5052202dc310863d0c7e006c458889f0752152c384885f0eca0fc41aa835d09da222200dc1e903ca1adc00d80050ca239541aa80258a562492010c62103d2079431e863f051e1adc0028219004225644aa8e55016e0a441df80fb0b6e239a010c63d03ca07a435b8005079e0084492852b06aa10e2010c3cf0c7a00141d3819f0c42079c0f286f51f9e02ac429885d06aa1d8c2e78f5b01f60bb417987d7053e) (q (ReplayFast.packedGroup 6 0x27b437a83b508ee148c3fb8773027a1e5c42e8823036a1fa43848585016e3b8c34d8621094a3b544e5400787fe13342ac8007001615f400885cd04921c4c351810f036e0d141c8410f8252043c28142498afa0e041c3873124fe0bba008c57d099a156437c870f212a1aa41c0838705de49f4398400b800e1c542ac82170bb6054c4bb8515137610144e5800b24a242544d483c706ba0e3c4a1400b8bb60922003c735107e0ffc40082170ad6176c0a985490a2a001c4dd84050b0a272c25489d6800f0f441ff84e702a6085c2a480110016001c4108823105641243c88765207606cc91d93a70fda051a41fc7350bb61d0c4d448018ab2176c0a983a7075a200439c82cb12ed20062ac82cb12c50ffe10b815307fe20044cd83a707a2210428a89b3115220c604d86029003144410b43ff842e14441ff45db8806100410b815324f22194400879b249215a42a488230b0a42bc24a85db03a62292400c5db0ff3074c43b45db8bb6085c2b481530a92100c2009279104616143cd886511e649248578495132d176e10b81530806100493c87e310ca0e9c1e993610dd20fc2124c153042e152420086210c7a092225ac55903d61c3a1ffc1d3115109264a180c1083e08762ed8792842f092410e89e910da092440089a1043a27a40a983a707a6085c1aa84b5059a395c88281670fc2192c824904507fe42bc91792030a9a03c435986bb13b627044c1850913a643ac4ab8641a0ea10148c242178492085c49144b58492240a10bc249043a27a410b895712063a0c4e942178492085c4c18249120608841248801134208744f48153074e39c427882db1061085e1248801134208744f4815306b61aec10b922e88ef054c0cf8403080212d217bc3bd0e721c4a10ec24905ee279c2ac864113420ef439c87130e2a1a8c4b7824905ee279c4818739077a1c4c92885cb0c4208744ed815308024e4c373862908f2270449e865d0a9a03041a3847713061fe43e882f88c83092417b89e7043a276c320883f13061af439a871512de0b541978902907f092417b89e7043a276c4e985590a2626d4124883f2092240c12482f713ce1cd48758957115e045c33084c30d9a1b1c23c8682907f1e3c0a9824905ee279c39a876d127a0b2420f8957138222bc491925b0cc249a408291dd0c76034425e8e4e8c8309241ae835b12de044c4c144ef874e05bc2b882cc871f153406083d126ed087612482f713ce1cd4124821d0afa1cbc1c78381036e0bdc4f386fb099a156438990950a821aa4351810f23a50e4637d87310a6a0e040f3854105e7186484a42c78cb20e4210ec2490d9e260c17b89e70afa08744d083cd10ae156426686c50d96054c48182c7108e44e41c383c724fe24f40f5821b083a1c3c32089c0858f09242be86b30d9e260c17b89e7043a268442b8153074e4a643f09049079a15644e9857521d6071c4ab80f107d60b2c914896f127a13b420e821313820b1c179838509dd0bde124890313a6092440089a102a60ed42a786f5033e100c2008575101e1f643c787e110a61e6c9aa8f5b21d602dc4ab8ec925321c2417b862110c225bc834893c906f1b843834801849221ba229c0af0051054e1248153106e236a1ffc1a10806100437b883e86f302548ee808d00510dde134826708a5054e1bc81530a2a23342a2840511a1054e1bc88d306f2054c25484ab11a21014466415386f2159c20184010b0a208441588010eca0ffc325851111ae054c470853b0afa231c10f88cb06ee4e9a0a9c5670b0a20841bc840308021bdc40781a11175052e1e484910296054c014487182fe037c0c4849081bf033406f8028908f1c8c094481f8b8a170c2d946df8ffe207c077437990e2211c43886df02c60de428a81cd039621dc0d088791142101444d48798ad21bdc20184010a8a203c44a883311151efe2a288690fbe1ffa1bcc3790dbf072c28888a88d13207c2c2449d8a22277a1bcc8790816101424e868902ce05fc0bd818100521efc26681570ab6068c37d857d0a8202bc24889c7130e0de436f48798a2a38bc2e88157136e26ec24882a126d11a263df8e2f0ba2068c37d857d219e460c8f986c5043610942328689109e1ac2438c8710396073443c88950ad6151c3f94879839a151c48488f310f221ee28888fe90f338bc29d869b11de21d61ad80e490e3144443a85690a8e1bd4201840111fe06841ef880f0fb22084432879b0b0a1c7c43890ae90eb072c0e685690a8e1bd420184011c5e1a6c43b88950342487c76448738ab64132438c495139d21be0e988ae90db15cc4e9485784920d541ad835d13063f244b7484f8e6a48f424b862903d6213632e834485431be42e782a0908f072c45941638ac21334356816309c921061ad835d12fa044c4b4483b8d9e0c1241bc1cb115d12760e5887687ff0ffc2008567093920c61ae896e86f312a44ea437786f20ddc407482d89c641aa3e1c81f08e108762ac821c849309243e14819a14a127240bd249092a42ba40ac46103c912d67ad854f1fdd108642a87911eb610843f44249896a09240ea889a90071d0438a4249906e075445288150aea092428984bb03aa22a42418741102e22ca260c579230509261248802885b103c0144325885610b42d0801508210926124857b0e76496c25a81d51136210443b88a5110e) (ReplayFast.packedGroup 6 0x411475741dd8aa607723b9c79b0f3a0dfc3ea92c08b9315a425484a188ba43ac07c864f0941054e0a98a1c8a471f8c7354477877e07dc16d85c888030aac189431f8a8e10020f4c4b105850746254864f26b9054e0a981d1063e178c0a9831f240a07640a981d1063e1ce40f4431f88ee2adc18f8ab5039e280c1da815303a2145c52f83db03ae2a3c291879b20921e4442a87e102d63f3c1f880b70c42414c51a8e9d14e1148e0e885170fe6297a18fcab702a6148c52f8265063e074439e8a8f0dba0f441d480f119ea1b9a291c7730a451fce8758aac8ee70c7c39e81d0863f054c0e886fb063e068c1e2877314be0fac132839f04ca0fac3308117210a436434a85fb0aa641ba3b9c31f039a148e5478aad07520f6c875834ba0921b9a18fc58102a607440ec81e987ca47d451a415383d2054c2b5852282a707a429181e906962adc525831f151e0e940e887350fb648f455286350c52054c1648a5e82a715143308347155a2a040a987fe869711dc0f4852314960c7c54783a507a20d2c373c7e110a60fc4377849a8697292c18f8a8f07a2151c1a58a5f03a228d437382790b6e29c433086f5074a07a40d090490fae071c16980f124d22a041ad80e506da38da373c1d10cc2151c1e892c30e8a214c1ad904915023ae40e34401902642443ff434b863e2a3c1648a4a863f07340f4c1e9151e292c0e882c914be145c0ec41e9863e280c52581d103d22ad42b5935903d22ad49c98aa5155a107c40287fe863f280c5258ab708022a3c23b854f07a207441648a5f0cc21bd41d881a10bb6412451a81c7038a03c436e926904be2a043eb831f06951006525847708022ada300c69b23bd10060e88aad0e7a10045388a03066a2a942a786f50762176c82490eb14be145c3308117156a18041eb8a810d9a1b1c1fb90670d0639cc42e4601955a41248758a5f0342071c07886dd04be0e143eb8efd05aa0d9454044018fde074655c81d114be3a0c556432787be1bdc0d09049208a0c9c3eb43ff876e0b6c178840083a32ae40e8860114e21b9c52583ab07fe07345478a350ee62a041ab84f104261aec276477384420d7427846e78c020ffc53883c90ac2481431e862f0dce2ad42d9906f0086174c1078a8f25164a443f09375150118069ab8a4b07fe0f242bb850f151e0e9451a852d0ee62a020e8cab9156e0744525860114e20ecc1ff8577039a2a3c51a835d0f4613c41108a808c030ffc2bb81cd151e28d43d18a810a5b0b6c1b08e7083a32adc55c87f314e20ebc1ff83c504ca15dc0158aa50a96074454786011502390c1ab8709220a13c4310864b02c20a4c29681cf0e9219fa300d2911469074630081d08fe70ffc1e281a30aee003c54787a3093a2a023d1c3a90ee73e7c81f93a6893b09941f38fe31dce244c428822f0aa50ffe2bb83df07fe2a3c24e8a71146a20cc824904508821c7411086bb150112763b98ab714060ffc547849d14961e8c55287ed8c76449a3d1c3df083a107c060828306aa1e3c8df8a80893b1274501477394060ffc54783a70aee0f7c3b98a4b04ca1274538926f0e3e192c3d1907f20a60e0472b928d0fc11e8e1ef879b0fc642bc1f880f106ae0b0c1f38a808ee7280c1ff8a8f074e0f7c37b81a10bb628d48249045088208845408e43064e3f3c13c87d6893b127451a43ff94060ffc55b87730e86280c53883ad07c6484454083bd25a11dce50183ff156e1c3e1de850e880744d420190ae8bb7153c3c7885310c23f3a1ffc5db236e292c19a83ff154918062a383e30aee0994015928d154a20843ff8aac8bb7075c55a4523839e2ad2287c74306d64652007c36b001d12761df8265252207dc82f8a810eea02dc3108e55156e191c5528283151e0da400742838a9a0f7c328828326a911de2ba8aac83a3074455a4403800e1a8402b90671c46217409581410ec605dc0b591ed0f1510063cd8865066244d435981671c610ffe28a840515350e463a1865686e71cd43b64217816e4dda0a9c73f274d043e3c7882110a605ac7718584800f001c10b887b000e043c47985db1212054c1b9800702a6085c2a487e70fbe23ec2b387ff0b0a23e4255840511e90dce735853b11dd043e00387f88017026409340078016001c10b8153021e1bd41b989df0a2a26dc29d898713aa22cc1c8882b0eca39ac0e989a487231bd400382170ad6054c2a487ff080a271a1b9c10f0dea001c10b84e70939043e0038153033e100420182170a9215ac3fb885d06e6043c34d87e90ee6208c28a89b7080a0ffa1b9c153033e085c2b585490802100c2918797000e04f423b938502ba25ca087c153042e15242b584010806067c29187a30016001c0878373074e0eb41da87f5134a25cc0b38601130e1ecc4ef836b099a15f48c1819b0f521412087c153033e100420182170a9215ac3fb885d000e043c3108fcf0722271c20291df136e133428789de8723054c0cf84010806085c2a4856b0fee21743108fcf0ee6208c0038390821f054c10b85490ad61004201819f0a461e5c0da80b726ca1dcc4118585094a1fdc42e8007218e043c7e783ff938e0e463ff89d4821f054c10b85490ad61004201819f0a461e5c0da877310461614003846d138e043c4c981d31141043e0a982170a9215ac3f9400b800e085c2b585db02a615240cf84030802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142493688070c3e02dc8c3864b0dbe404c223924910ca21a43c887a102d6237a493c08f0dd6073439e9359119e18ce31984a5124e2112495ca531d0629ba490cabf14ee248483b8a08924f24a404f860d212e116a319c8bd0b0a2084411904910aa248449189250c6606ac74186bb14fd233e46e88cb260e193c74183dd119e249a494c09f0c1a2452493c19714461f0c5328a2301f22aca42bc85510ad2496531925514a5248e5089255144118ce1ec863292432484532451b8f0607dc719819306220b6c28d4845944e28cc51d8e8314150ce66fb884506721422490cab321d6288a42bd1ff10ad18ce1ee8a548a37019c0c688ee866f42e419b829284e309c403792d923a223ca138c51b031e0ee444a800f07c6099428480532196248200fc51b07c609941dc913b0afe17dc1388633001e225484391d70a12007c490d2cd1e920e7a43bd2d910ee003c479491b8cb2245a25bc63f096d23fe47f85089233182c0f2491787ca0bba48ac36f04b5077611681dd254e0e7a489c2652106088c25882e5019d2406107866b0525223e11789008be7099411185f3111e0b94889472784ca0ee4393491187c609941dc839f0cd62142042c62101090776171822f03b91fc60c087f088af1bec22b490f87ae1f0a485c4230bda1422484c393027644a2483c57d1d892416269808a92070a5c34082691f1d2406368834e91ff134c36a48fd83ee23ee753905e87eb151c2a4883c869b156431887170c3e07aa18bc39304d20d34168c6c903c90a1e26982d08317062c28240e783ee0c5a011c1cd07ea0ee493d8e150f0644bc073828700464b4a03bc42500ed23e68c28597069d177611380768307060c2ee42d18d920b4247bc66f04b51c9e8468727052518ce37e863310a123d68fb850291e709941dc9201211923c60fb8ddb20bd23be84b913d0a1123b634283430ccd23ae2a3854519e523a6163821b03ca19740db48e7875e0eb459d48e381f21f0a165c559059523862be925a91bf28044fa90eb13dd237628a8aa08c5709a431547c7877e1f1a46dcaab09522aca46cc4cd0a0601cc8c148d7a50a027c2cb48d587a60f345e548d386b62cba41ec515168d1dde2028a8a8c4f1ddc41e862691a30d6c9bb42f385e6079a467ca170956286a466c515142d232e28a8a989193145453548c78a2a27f241dc57d1075231628a8bdc9187151c2a48b3a9183141c281817f1fe922fe2a48545167d229e28a8a889103182c3404727808644c2214c82310561d9444043718f3641243f08880811f160404781d8834b0e048cf4161834a3a32067c429019e00a2047c1a3078a023c37d857d099a156c0b0872702ae14ec2a081b9037a032c44d91830a0a1ea4212844b00f2066c45388b506e11e1e1b68786917b15ac2b38a1a9177295c8758a8c91730f449c448b58c1a1a1c3918680900f0a5c14a804722511f0e2b592f88f7f095c1b84185830a060c014416383ee4102077c56b17cd023e3df8a95011e058c53b83a30e4e2aac1ae81571446124494c80b70fc61fec0778ab28f7f1c9c04787c311421a8c354816302c215a43df854514da286494583a306ba055c0dc87e1220a12442f3864b230e113421186310d011efe393808f0f862284351816302c20f4c2b4815703721244065889b100e1efc9b0871f0d66192c9368509084607ac31887ba8f7f15a443587bf0eca22d2403c56914da2a8c50c928b07460d743f38807220a1f7c85784950b0922d69458a6e8f87023c3938a8b0a8a15a40ab8a8d09221ffc254845d016e1f0a3a7c3d3104238fc41546dfa6522aa436f8ab08677298c7418ab081bb12a43a7408f8e4e22d406e83c50ab605840ab8e2f0ba206f4065889b011e452c957814524a6223a047c161078a156c0ab81bd0196226c71784d5114e1a9c0478425028a01dc19d819a914f0f140aa84d5114d03761e280dd00de156c0ab92e2916f12a497d4873a29621ca06ec72701ba22d60b081b9a41a38ba06ec3c501ba156c0ab81611c5e06f48a580cb1136142206ec0f10602032c06e81b909aa226c047850903360db41b18e2f241617b422d84a5145a03ec97d8a0a8c8b0b6c1a946338c8a18cc0f24429885200a2459c6d10d92447a181c02f060517fe0318540885344a48dc42eba30a0bac842403b80761242115c429045617fa458cf751a9922be0c08e78915b0db40fb808d24c11a2634480ee80b70e8c02d48a990561d949c4489b82fe226a453c1bd111f032c44748a58c7a41ba451c4670b5e16a436a48a18c7a16ca44fc2650521226e0bd802891330f14747489587c24b4218bcea723f60c5a449c5b5022d22461169074911f0374014488b8a2a2f7a444c1770c87458400946318c8618c40f24887a2d239aa442cd8f0d76353a286c35b0a19220e72d81c691030ea4829929890f7154c33f4879875a06d243bc321225521be05b8e4e86f3182c1bc9288907f1cf492d47578ad620fa2cfc7570b3d21b62a385852122204a42bc7912085211e9a28b609083419c3cc90ea907f159c5f848338ae64412400c6fd219102965b08e7f16a9001e00380a48147001c0514081800e02023adc0070eb5004e00380128e97001c3a5459f800e167a3abc0070ead1d4600387508ff341248758dae87ff192c882435f86be0ffa3fbc5751b791fd683c8e2c8fe7) (ReplayFast.packedGroup 6 0x5660a6815900510b4e169832e915b23ec6244085915a02124dcc36723c126de1d189b586ba4bd2200c087033508161028401206d26ce82b921923e523ee0fb836d11f526c61ad841c935f053401449ad990a030459c49a986b613ba4d3d29907e20f3c5d249a58b6a43f24d1c1e103c61f5a4d0c6a1075e1a624cfcdfd2405009e1e18026933721943e98721054e0cb23adc7d525ed132e3ad84ca933315442724997a5461f0224ec3bf0939264e2bb83d10d760d6c2e0922f01e2219c43582c10faa1d941098e89065905b61da816c91e3188405542ab83ee417c47882ab1d4d2646199878e81eb15341e98651017e02ec72b81f30fc241248228f1301e90abe2da82ae931b18b410d411b823610aa4c4c41f0f1e0f4c73a841c930f11e484a4471892a11c24c2d2972515169e39a85a6849f093c20f4983875a1f724c0c5b50e6522262a6935481eb44d48578331025603d435d8888910f1aec443497d85fe049a4bcc3c70e2e449c8c6411b823625e24bdd1d1058125e62fa8977a30a0b024bac12b010125ce1aa87c092e31a841ae80fe8b3f059c26044478e6a0b1c223841b8b42106a0eec6c70b6a11e40ee441b8cba0d1a20cc4190836167a449cb0705922bca26cc4d91669169e163866124b6224c29286350b4e19fa4b7c2c70e6a224c31a909492db159c39f87fe92d30a4c8da871692cf1ecc63949658df60fac7158265077e1b7490481030b2a0bfc8b78dce857312a415c496384d624f24b0c393070a0c524aeca43083e27ea4adc813140d25662548b0892af1a14340863d0e91029678980a4906f176c1d48e43064e09e47e7475387520f4c3a986e70fc6411442a883726c103be2b380ee92ab0f4c1e88bee8ce719cc9d34403a0ce214c82484028bd317a441149538b9a00424a8c3a5074628fa4a6c1fd04b9252641188a4928743548ea82c08cbf197c85f493fa6e62a4a0a4d045209244d42208167029124f61f3911680cb2ac40328a0091bf130c32f88de9273040c0828028926f08848d8819c819f00bc067493580b62b22499c73511c124ae452892795a22fd419a8b8c924b15f410d830492470f4c20e43e187c22cf2002c005022a1d72087c3b50a8a043a41fc57d107d24868758d3e923712b42548b40922b12b454f491387ba1bdc97249119d062a8a480c73d21d923ce0b38f3291d3159c40287fe91cf159c2b48bf691cb46147d846318c7223922fbc5f71c15082635781650411081e17f8631052e0a541349129040e07920c5c18b0a05238e5ad90eb15b1237e30286848b230c2c6eb40138b22004a46aca01083e2922467d2b113e922f650480c114a122962b387fe83a315140e844ef87ae13ba3bec3c30ef9173e37d85ce8fff15143ff447f8a6e11fa19cc3391db1220631c8880861b1cd44744303861a0c0a44cc3bf245521de1b6889890e305ec438478587261e12428c3a311cd201e1e888d48ebb0f1c452474d801e054a393c265033914ae3c4852a82e70f9c0b940ff874e03fa166c3d1059911fe294847e8bcf15a42f346ed877e1bb236fc3c70c7a1c5a348c3cf07a60f445d44673a07e3dd2319c735058e0f0c223830b0a4e1c4431a84790436375a2f9c3a9074e2d422bfc2b10fc5146e28d8d79095635b228dc4ad095235ba26cc41f1901111e1e1830b0e250f8620f8c888773035c18043419aa6204c63943298ace15ac5e842b987b6238a138c6bb035509061e6841c843f2c0402d8afe83bb0f0c355871081c31fa405f812f028e1a74047c75d0995021617f905e80cb0cd45244047951612a4546404388ca4d9a01dc211008e010c2484039807200ea011d31b11ce455a00fd35b0369003e04783b900ca008c00791fd039a22540428271003d02161f1826510ee421c00a832111e5008e0478065010a008a067c26503b902163a6826507c6436433783b90c7e0a4c007808522560ae47d5891522cd02163a680e10772099431f8293001e0f8c2bf891322cd008e0478065001e0f8c13283b9010a008c1b28181039a200444785530e4e0a4c0ce91668047023c3a18065010a1cf400783e304ca0ee401180f121964b64194839f05ce136496685a50b56033c1b781cd0e4e19d433c821f201e1e0422391b721261702067c26512022dca011c08f00ca1d0c042800f0e7a0f8c13283b9227615fc32d865f0cd619cc3378911211a214414980430482033c1b780230be61a54348821f201e1e0422391b714020c5e25489fe843f236c80940cfa5ae421a042c003010a440a032c08f0772033c1b5815d1dfa087c03281f7108908a64fa8e831401087e04780cf02ba087c1dc836b1dfa211210fc36b07721f1c33a851a819f023c1dc80cf112a07349ac86eb045218cc047857d043e102448d4229819e023c0e693590dd6233c2be821f123618e411484a50b8e1a1a114c8bd26b21614410882320922154491892521d6232a067c08f039a4d6439e88cf080a023c45e81cd26b21bac39e892104521614067892703020d941dc84470f0224ac18b8df70a121b243688feb0aa600548b39136862f0f7c32691a084532084411904910aa237c4918925125643ac8338ab0819f023c1dc892703020d941f086eb039a1cf44909359119e22f40868929013e183411382290f4a38540cd927b254e0c5c017814f019e20041a0855303ca)) (q (ReplayFast.packedGroup 6 0x336c4e38d7d0a4630ca4e6c8652715262602280ec8e37040c93b45238aee148c20f464d8f7a0acc4e383ab0ab20d7438d863b0c9a2dec25e835d075615dc72b8275059a44143f086b302ce192c82482e1215e22b40788891183d193625e863b08364ba42ac83670c9e33dc5d285731cae0b343f081670c9a0b8411388ac8e371ef41ae82b3039626240a0871b18811ef6159841b0ab2340c4bf863b18a6193e25e809906ce08848ee928904a622b4305801504210ace20d89bf1f8209841648bd518660d9c6c280f90c9e43ac813879f0d661ae43de8d8b1d6a0aca1cac38307290b86170814f240d272e824904e938f072c59c841b16ca0f4c56a89c703960b2459c49c9965a2b544c28b648a47148c3c749c7961a0d741d5828f06ce2b8a4e2c60d1383121412e49bf8592364a4d3cd51028235824d2cc33028231024c4ccdb137e33c24bfcd93028236e24b4c63b097a22b217dc3ab0f9a0bec1bf44a7969e2d5c2538b448a470f7c291471b84421c6a291d049208a42bc89a80f102ce49a475185228e370f4c38d84f117222b5420e8bea894315dc25048ad81a222b249bcc6d0c22329a496ce831b09248e1648b0c91f71a6c9c148ad891e1fde207846300511dbe2b887f68eb70d74611452387ce24da01dc3c90ac248fc01d43ff8c7a2edc5bd836302c607dc3e382ad858a099c0ac40f58282078c1ff82ad01ea4d5c65e40f586a21dac3b786f707a2067c74185231aca0d6c07a43518e6a0d42156c3ff13960ab43ad876b1d0626442438889027a02dc456476f9b8243ac3cd8791090e222409e80b711f6314a3b5cd451d0634ea156c63d0e6a0b1c1f490ed03ba1db43b78d41197a34ec29291530ae2117439885b50c960ab23add3571a891b4e3c182690d4a01621ffc1cb26ae2c7a0f1c14103c60d42156c5c50d0e129404b4235846a269a0f1c2e903c64a540a081cb07fe0ab2223c7cd088e0dfa156c2e9252a1b4c1d18bc7174a0ab43f089a68da71cd45ff444784be25a21ffc735125a0e8c1e3863d0342090432889a7016e1f843f18295052e1f340f6825f07fe1bdc193852301ea33321ffcd6b05fa156434d86de848306841d18b2d161a2d9416a86bb0aee48bc3ee8867053e1d6a0f1c14106a20504120873503c62dec1208bff01320d9c1ae854d07fe06040cd813d03e50ffe3088bf883c715340cf831d07460f1c31e83d107fe1bdc2bb835d0ca2269c0f982cd016e02ec05f87e1027e0a5c824825f215e1f5c02b81e30ea21e2c308817687ff1cd41d18d0306ba3a444d3424183962b540e58b0d04820d462ac876c8483072c39a8b651d062d5a0b9c38b07260b7c1a841418282111c0b9824118ee31b40e5871b17220d6c1c78cad0aee0ffc4c9438f8e6a1c52120c447028205cc3b5838f178e0d6c1208bc6871f1dac1c780c10506107c3c7904506620b2c7a74283850634421c7c76b0da60d6c1c7486b88f2010a369c41f0f1e41241e88d6b0e6a1b4c615476b938a27243b583a50396386c94d44b3866212cc435476b92460f0c0e58b6512661cd4330811703922d745ab85ed0bf6117434282c1094a130c0788b450ed62b52491c1cb163d05ce174929502e631dc0e58af9124632b45c8893b87464b1c4c982b709e1248e4998b910b36329a0b9c2e9252a05cc491817305d24a541c78bff018215341749295178e2fcc16a845d083e1cd492d8525022e1acc1f586610f1e1e4c3e887fd25ee084c15f8385039242542f686210d0a129423a46d3a4b6158c0e380f10cbe1b741c281c9858e045c92d852503cd05ce0b981cb165a261456a4173938a0ba494a817303962b8a0b9c1cb165a2d9416a89330e6a0b1c08b8b5d24b6072429280f10dba197c1c281e68283111c4d289c1028205cc6368b910a5a30420b9c5a725d205cc20e42cf9cf23d0c91b86b3045e1c8432582c324ee09b40ac830b04a105ce1aa83e70b4e26245db8b7b07860b6c04c822123ba05cc94482cf07760c8c129860702fa00a436992a704d620020a0c6f7134a15340e592cb0e36169c974829d138e24ec5c885770c224a2c1ae82cd0fc225fc0f986512092411422e8141027e02ec8578331101e015c35a8012938f26941ae85a725d210724e0c5a71382044c6a249c185d2314c04c83670442121412949a5839626940898b1e851f0a3c1f849a5934a072c56a871b06ba13c41108ae2934b169c4e34447934a27046818c61139a333468183d306b6111a4e6c9bf1397044c65e49bf87a626fc63049c983962cb24e3c1cb16c927064d282c9195a27047418ca0938b072c56a49a58836269463081cb161a33345d2841f0f1e41243d9830d19f5269620d82c918ee2e4439a89a50e2a31b24d2c59b194e0c36163873512a60c34177821b0d464caa20dc2c70e6a106c1638735096a07ac31a89a508f118ce39a8632909b086c0a24633909a18ca4e0c2c9172126fe1ae84478396107458641dd858e1cd422391530d9a077244cd0eb1b6105361648cf0810b0db4042814d11311fce05b888882931fcc0a4497f8aee0e9c2a683d31cae4ddc16681f30fc202fc0959049000e071a291c3a703c2078c4bf837f0a451c9e1ab82fc867b08848ee872706ce0cf24dec10300510cf60828103067a00a24b4c3c712d1021613280848bef0fa481591e50bee1cca4ddc7512145) (q (ReplayFast.packedGroup 6 0x156c180800f2286150420584528fbb0b2c3b5851102a6072c1c78113161633fc4438cca800f15ac8249045224640ec0e3924926ee07cc0b48495000d1f363c786e920111f2e5d3851105962e8a3dec1cb14ad1dae2888cd8800f00cc003436986d23bf2390c3c31d0d1a5e2d591a685cf1a5c17346d38816193a073c71502ba0efc1b680e682cb05947f9465583fe4cba327c5112675193635c88848c8f2cd42558b308c031af454343418682352a23ac4051b41054682285da826f3f4c0a8813723bd11c61648af4888f07dc010443b85922bea1ffc68704d217ac33343f98ad2159c5ad43d9895a2d021bec2c918d50d362a3875285fb1444165815285f714440a942cf8a221d32141d1df155509ee8b3802084f3153c37a85db015609ec9bb407b80f60b84068424182f2492a115c62106f9085e863840d1029006600c8015030d07e67b9843d1edd078e024841082fb152c2d84175832a4ada090c0d3112d03d602e8348801b00349ab800d01ea008431e84bd0096036c1e390ff04ce097c83585d303da1a6c83793930242083c0e58099024e03c448e8111259601ac0b1929502ea347459c8d51042e2f520bac7190482395c1d387e10fc641243e690af176e0bf45e34163871a0e4c1b3834881eb074c006935701e9053631e816301320db4369817481eb00340e5863d02421bdc07a862f0eba07b405b8005252a4b2c2ac814d1a3a2ce46a88bd50d760eb41ec82d502fa0cc20a6c00d0dbe1a6c090814d178e2fcc5db857303b9053609083d30396078c0a681210aee003436f869b03b9078e59686511ac107761d186bb05fa1f2c917414d963e0a0c69940f583c603d40a68c3281eb053407a8c4082fb111c432414d83ba048c0f1800d03ba034c063817d0c7a04841e3814d0f4221a42ac82b30dbe0ffc92486b31e9e192c44d91830d0214c428485ef03d609a41a641dd83ba078e5ea81e317d50776006863d078e0a5c1338269052a07e40fd817d024205343d088690566079430383ff24921acc7a7864b113608ac266815b121105f600682fb02fa04840ee814d0f4221a47578278829b048485783f9029905f60be82ce84f30d9c1a782e104f10ffe090833110d21e841fc8d85204e336a1fcc0f5113233c217dc00d0c7a0f1c14b800d01320d9c3d28269056601660f2805925bd0b3e0bc82fe83c7078c5db424195aa090458f42b38ab21a8c36f4279844e0bfa0eec1dd17a908d62ac8978842f15dc4c1412182420acc0e98d928243048400683c7042e036c323906f026a2ffc6b58dc11a06072c1ad8b65074e08d210bc12118320fb4006827905662ffc6dc8d6b0a9a03d41ad82170eb90ace1a8800c84f300340e583ed15aa2d945a7873501ea3a5c3b6412182420e9c00683c704f2036c323813520de2ffc6818dc1046a0d743b58e9d18a509e613c82b307da03d40ee42b3800a003213cc41b1b7107761f6800d17d6078c1ff412183ba003409081cb1d0107761f681cb169e2d9456a85a701e905366c280f919b505062588992801b00343f6814d1936074c0a08c84829b074c0a681dd1aa22f5413c8d930d7635f42bb83d703962ce44d6854d083e1e3c3c99049208a1ff485787211b0a11742384279871e00320e4c1c90bf60b020eec14d17aa35f40e58b39001a0d8c0ee8d9307be15dc16d83c3083e1e3c8249045038a42bc0b380f11396336c1f382ce849b24b46c9414d839605045a78beb029a269c1ad929f06b60f44006824d0e290536006814103ba25fc620852d0299093639a8db9083a2d92006c1d3001a09340e58af9097a31b4642835d07462e4433e8cad0aee2614945893704ea441463b87e103021acc3259049215e03c465085091d061904630424d990a050464d400d83a600345db800d1a3a093425e867d1a8a072c58f8279252a4a8213cc00d1a3a093425e867d03962c7c3b58cbd1a8a15dc31d83b10ab2193c3ad82cd09e2059c11682e10a45093668e81411a6500360e9800c835f026c04890ee801b0acc0e592cb035e2f5459c8d51049a12f433e8d930aee0fe466d898318661aec25e863b0cfa0bec13c800c85f715dc1eb86bb0e3a21a43d092c7215e0e04078901b0cbe482a126c2b3035e2f5494a824d134a072c59c8d7d1aa20b5417d8621087625fc35d857707ae107c3c79049208a1f44886443b8e6a0b1c33084b50c0e19fa17dc2fb12fe1aec6be83d703962ce46c2845d0aee03042a6841f0f1e1e4c82490450ffa42bc390849508e90bee186859b1b1509360e581af05662f54965929519b6354416a83d70b36362c186897f0aee1aec489899a835f072c159864d097a19f43de89c9252a06bc5bd8c2b1276314a0d7c4bd0c7619f460c81cb25960eac0d786f7049a2f1c16a86bb17e615cc3ee871d04f2219400687cd05f61b5c32a813d099a1802126ce570fc24114824857704ea110416686b31e9e08941118167080a10ea0d7c099097a19f460c8d6b17fe26a46e2884b099a1f841fe840d2092071c078865f024e02dc0d7813d23be1a8c0f584b104991ef6159864d097a1ef433ec63b0e6a0b1c09a84b50702197439685ed0cf91ef616487bd056633344c28ba48f7b26fc681464d934e05045f589850b3625fc1868db28a4715644b442b3856615643268cdb0a4618ec3278c328a471ef43268bd50566) (ReplayFast.packedGroup 6 0x14542028a16829b0edc1b4405581c2100402a834b029a10ec10a447588ea2d7a21dc545057214546d08787188d08562a282b901b105361e78153029a2fec1648b8f03962b4c10a88a517e105361648b8f029a2de21a5c0e1080201545e985450572360a02ac0e102a601542008be91af60f6c0e58b4d074e0d2c6da87f90dcd0d2e1648c99029a30fa19ccad903a22b42134c43b1b0d04865a58e8316a50386070812108020154134834b059617cc3a6854505720f6c19c85df03020d8c28a815d0fca24743a98da6867315142b58515067220c448e8d57042a39ac2bf858490630e9c04d87870c060d6c61343398ad62ca45ac8b4106b60ea437382cd2092059c0e380f1067117ce866931b0a8a0ae41648ca30be61d4c2ef8ca48be72bd41ed8c7506b614544188c8c8697151415c815511d613340e5855b06024dac2298ab10ea62aca134c0e10242100402a826905960d2c3a683db0be621348248856909b05743f083f106aa21340fb87c701321e0c3d28eab0c5a181c3c6485787b615ac0e3903b21d603c40b383390a2a365a0c5d097031521363738c42869717cc20083db109a4124875834a909b0b243738c9c86970b2464b426982aa133416581cb0ab60c049b5845326522aa43a98aaa82430154165930501c210041348121080221341a582b905960ccc1ed856b166a043c28a90491ade071c0e280f102ce0ce2426c34b057210ea3eec515166110ee59a833519010d2e15c82cb1b0d0cce00789fb15260cd45214121859613546bf8b33151614546b6809b098635e474190eb1b021e6c824857d0f2221540b58fcf0bb602dc3108c7f077e215c14b81270242063c894806f23e509a6165815d099a072c2ad826906024dac2298a8b127e2a54199885284d3072c3a640e188020154070843b05960d2c13487dd079e14544268215114a23143c38b76842b0efc1d488231056085442b484d959a1e1c56047dd85920ea49858753172a177c5c293a70fce1f7c495426980aa1004070834b08760b2c98583cf09aa2b3c3a98bef0bbe2f041ad80ab26ee188405b82c917160efc3a681210c620a5c2088269109a44a22c1c2c9171510ee16582c9172614545f1878716f90d2e0e5800f25f9038602a8bcf059628545eb81cb15960ed40cf86f50a8a2f44194845d114a043c40788230f2221540da80e1036503661648c9e80ab036402a840108761fb41a544758ea62d821a5c3db0b060ea41a590eb0a2a11d22c1c405267110ee06c84050c9d0ffe1648a48821b3a0c6b740d981b2015420085810fda1f743a483ff0876072c08684cd080a38bc8ac869b1226151c49b85831f7124de07c8ab09227244c46543ff877e1d3425e863f21fe0ffc9d447dd8802015406c87ed0afa13543ee843b077e1d3431f90ff01b618ac09086312252086c46c443b887613342ab815d080a139434d8913125b0b2428a8c8c923b14546d2491381f243ac97d879b0956215476482c9192510ee2a38549087523ae0e582fc81b3015420087ed099a155c20288a701b2230c44c88eb121314546b748eb87b603e487587c30f3605b432348998a2a35d23eec5cf0601111e1c6838121fe1d3202ac40100aa054c5e982c916f2111c5c740558f9610143ee80550e9922162a3854915ad1f761648515171117ae33385eb0d0d1f2e202851517991ef61648b8c8ed702640b3928488031dac0e98401172e15ac65983d10f7a32fc2a383a90dce1d4c8248cc12076071c3e5851119751f2e02b83a9128a14ec65893a706b605a43f180e50f221a6c0408e2f15fd1ef6288840119661ef43b581cb15fe0e9c2a48b9707a215ac0d0894519761f2c66086f7110e32c40c087dd196e32e43ff845d09522084411880f25f606ac82487910d1603dc079903b036a04cc05f80128fbb0b841e3827b21fe148c11381628f9710041868cba8f7b10043de8aff18ae2e5c2b587cb196e107c3c888230ffe32e23e5c401080a145465a47bd83961dae52984018ed6074c16787cb0ed628f420083350a2a296c2028a58880307344fa4055899a13540ae83bf097a43fc010863f0aae477c133820303ee22b402a889b08011dae3e588850ad6151c3b583d10ea60ea437390492076071c0b380f10a2214543de815d219a22643ee88eb0fca026c19c83550c062c2a475c5150752151c582894b198a21d444bd061274d0ce67e9815d0fca026c26187870672225a44cc15d06c61f9467285df19d51f762a3856b07520f4437390492076071c3ee8899066a317462c809b06b6180a44ccb0115d20d6c97647bd8a2a14441d483d10dce412481d816703961d34975933d14b11dae3e588850ad6144428a876b19a6057426a840519aa1ef45818335021e316c824874d0f0e130c04d889906c606043f2489999863b641eb81c5038e059c078889780ee25f2442c54717361d4c1d48ba90a2214545d18b9d0bbe10145cc8b9f274e1f9c3ef88a5174121d602b897503651f7643a87dd080a339243ac05707522c1c663894f274e05a43f1879101011f76266815d080a477c662869b10e91f2e3e586c303a6298a3e5c7cb0ad61f7466e85110a2a33f4674840519e623ac4428d0519f21ffc2548a6310564d8c0e587650dd2212c587488587a2177c667835b08a62c3c1d3883114c5114e2be86fb099a101426a81a30396)))) (q (q (ReplayFast.packedGroup 6 0x2062c081d900e2052c266836d062e05741f183230102150c2a38549265a13945b38b2f0d761a9c2e080f10f1902061db84cd03860204038836d0ad605742c284a5012a0ecc051885326fa1c2434d86211d560c548ef81ff05be42e4258882681470c8c038836d02ba028c46d840511b902561918071029613541b6831702ba08943c78abf012a1e844348f751509025689a90af02ce03c40cd8095013e023441e891500524dec17e8aa8844b0c8c038836d062e05740518abe83870204038856b1042208c8248855044a054c3d981c314f201c41b6831702ba0c8c05182830881070e1b681c2888301c41b6831702ba0edc19180a3157e4df434d9395150d0896410808100e20db418b815d0b02076419180a3044a0a0e2a38abe844b13344118855104201c41b6831702ba0c8c0518abf10264df434d828281470f8c1db904520924a3422082250ca9020617d83170f0a15ac040858505d201c41b6815d0296293c05185f30646011a051c7850a2a2944520921b0d7621a48ad87a102ce066c04f8af112620ed40514169a08a3dd4520408180e20db42b5882120924114040815302d2070e16d83e7044247747d48349259e00a40b3826b23b6070a0b4c7b30a1e0c8c9c58c7a81032084822831700e20ba40a587f901020c8c52140819482208c3c88821208a41242b583d71eea07140e3894115fa015c0b480808ff3321c63c8323269d1c8e180855b06da057426685f10336027c9b5415f87820db40af802f1fe5195632a86a712c10c5e18b83010d5a0574038836d0e460b5c4b0838b05be1fb484581e88f9b208c42a92f3141617c450c415f86da0f0416d91dd11fe3ea40af80288f032afc55588db10d91dde4588d888be313540aa83c11c4e157c0de80cd01be226c2f8472386da07fc93145f1811a066a2f0c511190515964038bcb13622fba193cbcf03a628620f0c3d1083e1f3420e41c98cc21cd40e49390800f15ac2a4874f0b0a0f4400381e1064d052e1f3814a8a731ffc57945338dde1c1a287c96719050cce2be830511c21984199436ba30a179a051c0650d660f7c2b59135215e059c02b81690a12028c8c2844080cb456c2e0806506610d2e198913508821acc472433390721a04304872286470edc1b58f08830f21d489a414b84420c8a038c07102961be41e1818706660554248819920720e2c1c985328667052c18bc3c30a1e43320c3c2db06c6061a0a5c0710a720c5c0aa85f1039a2a4c45381990a2238140a9869b08a6052a18bd3590ff20d2c2b58317140e145454f840515521e04570431780e2057429c851102a60ccc1b58e050d4e1abc34d85e10ff20d2c2b5935926fa214c42e90450fbe161428a856513fa280420283168acb0cd43bb8405081e028471d85648eef29f47ba883f11b50cce45383330eed0d2e51089ef066a0d2a3fcc15d26b214e45278a4313e60ed41b585151c0a291434d84050e0e291c52487f590ba1f7c45247858a8e152457d45e186d60edc2f080708ecf15ac50a45f182aa0f0416d83632229061e0c391148bc30b6c88d453980e20e44180819908721e1416d838b0a673c147d591d087230fb486643139472289419a8a3085fb02dc1b442dd8d36381211dd31b059901c617e8070829729e454a8a430fea3dd2084c515021216142a28f751b5a10146dd4109950a3dd46d6840511b503ee0b782cc80e301c41b5836301f60b7447082fa81f701c41b5858103b21d2418082fb0be638bc2298045241901f68eb823b0be2116a038c07d0b0223ac03881551ed60762038c07d0b02066c16580710df223ac16d8fa911fe0e4481c814b03b101f60ae807d06260f8c0e68b6b147220c45bf80fb0336381435786a70962042485a84b91d4d04260bf80f1021214cc13582be8a6713340bf816723ae08ec2f085f10a4a14cc252845b0ff114ce3b38585158205b44114313906201f416ecb7f145628b451d87a3147101c64758019041a0e2c16e807080fb0b6c2c088eb123a06240c38e79205214e4299839d07361bfc03e8505007a0c4a48ec4b91fe5061e16d8fa911fe0562038c019030e08349808071239d20c62c088eb1e12160441881d8922715ac4734911a692183a47fc1a712c523ae1e090bc86830f5c1a048318cc20fac87a839321b20c023abc52509c90aee6c082bb1a950f861f08d808e2f257454546458e2619e438b45f38cc215f486a86c50d960fdc3e4840d043504d61d0931b074a04d457e4591845e191226bc56709ae20ec5e14565896217ca064c26b0206118c06480b489af15943ab409384b6097411192a70126096c0148e631b9e089485d82f509ae1642391c3eb0e461b1441845f39f760b0411882f481ab03542f9431385b624f4017831290af42c482c484d8a4e485a418c2f516e5024e049894c8c3b197c1e08655057a0b0c32d91130d5e18723c6c3b70cbe195415e82c30cb6103488946558726195417a4209a29e08243c647f98b0247ac51747ef91fe1412361c265077e45ba2f9c03f024d0da613591b880cb3f3443a4055801e01540e98152801f01541b481d3080217cc36181cd001e151415c80648e9b107c4ad45f383a61b0c00781cd13de28342bfc33514410da602a81d308020da402a87ef0afe2444555457f880a237474188ca887721d40e2436980aa074c1a5ca19042b) (q (ReplayFast.packedGroup 6 0xe9c2a492f1170a028c8d580e5099a1f9c34d91df0fbe1ffc5c540b98102024c08982cb01460e9c1c787ed0aca14443398bc4814714445c7407185f6028c038808101260c5c266836d07da05742c0855b060238bc2f8936b0d5e1a9c985860d08a612c43a487cd0d0a239c6fc40a38722024e040809303a6072c5c38acb01462f5c19a87cb179d028e0e982cb0a222f4a049c2fb012602044f781cd1429024e038814b0596133404085490126155c2f98a2102da21945098f751445024e04982cb010215fc1934093941a020604080a3017204240498363023e038c1d283d10396057437390492076059c3f2932081c7067408980e2812702040e580b9012607c40d7812b014604241d283d10ad61b9c82485150a22071c5958b4301e210140df41f18102072c05180b9012604ac57285470ea614540f885f3080a2d220f8c56b01460f4408483a50102072c05c809302562b943739049038e03c456f81bf8a8e1d4c0ae835b01ca1d1434d862516a612e498a86dc8257020405c8093014604ac08441af8a222d7a095c3a507a2072c2b581c302ce40ec16690490dce234a049c0a302120e94040856b02ba0f0c3568715224e0b2c049866b07a238141aa84b925324c5418c87e10716412444141098172028c1e88081039615ac0ae810926361e1457d86e70ea6412457e81c707d6198407882c105860e4c1c2826d02562bb41b1819d045e0824106412b8102072c05c80a302121e1457d875315fa2bd498d856b07a21b9c824903b274e05bc3f38af70fbe17cc29c41098e2a449c089838f0cd62bb44c98afc8173028c174808103960e9c09580b90226067417e8081017206740898109189902e6095810901460e9c04082e9039606fc0d782fd05d20b5c05c87e103e23f4a0d7c0810146042409581bf074e0f440d741bf812606fc2ed90490ed640ea0dfc1c302ce40ec3cd8791083e06fc2028511267106fe6b189a91b6904ae08480a3074e15241e882e90102072c2b5812b057606fc30d8355268208ec3f082dd04490aee05183a707a202040d7c15d0d5a449c3f68e0506aa06bc301412b8212028c1d3854907a202042b582e90132024c301861b0e4614ca084c0a3074e020417481cb09aa0b2c08f810905760bf405cc54907a215ac16b87e10fc61f9c82487910fbe40ec0e3903d26aa107c2c280f100ae04ac05b80bd017212940a381270efe0244043874b005203244e142d79cd630b215dc2cb09aa0e9c2a483d10ad602640e1860302ce05fc81d879b20921e4441085db26aa107c2c280b7094a049c081842d06b6358a08fc14b023d042617482cb01460e9c2a483d10102072c084903b02ce070c15d82dd09350aee04082e9014615ac0e583d10596042481d81670386143c63c8ca3110e1ffc65785f31939070e04c928482130e9c82487e10dce0422051c0810396074c05182bb023e0c8c04081d30576028c08f834105ae074c08981c286830aec04081d30146047c2f042bb814602040e581d30ad60aec577832305962cec1a087dd080a2cd43ff8b3286832084411814910aa2cf440985f316650aee051808103a615ac1a085e108e615240e9815d0ab20f0c3568715224e1fb41c786450cd619d436b912d08f20aec2c2851b0136116c27291d7084e1b4c26889bd05810aee4108823208a1e4420f82bb1af50d062a480a301020ba40e9856b02ba1334165935b0c6a195419a87030682161425287230e0e1c2434d862109ca477c292898f0a361b840328d81060a1b2c199472390a62174824876305050d069ad83411041195616581d30ad6195444c84051b0e1ffc6bf46559042208c0a487911b2a107c2f98d7e8c6b4d6c26685490ad631cc64383d70a2a31f42028c7f1902043c3ff834190460d0422ac7910449028e04081cb03a615ac0ae836d013206740518455164a0c8c1eb82cb03362cec0b381c50f361f7442a840510262cca22ac08103a6072c1b68099033a028c22a809308e7070c16bc33508e6193a049c19d01320db437c83c30e2a449c1c782d70cd619d431a86d707161c6c04944558102074c0e5836d01320674051856b02ba0b2c0cd816708aa0cd432a870387be0f5c6aa85f31a9519560e2861da092176a1a0c8211046412442a816d038a155c1a044558ad6354c1eb81c50f3622643c88405083e35fa051c56b02ba31cc57785e107ae1524165819b190e059c0e284550a2a1e6c15880a285fb0b7417e41bf8f0a4c6c1e8856b05d20574702869b0c361c1c16e81bf10a5186e2888ca88a1f1e1498d8821104641243c8903b1826126e1e8856b044a1b9a239c405088314446bd43238a222cda17ec54707a215ac2ed81bf844a06fa16ec15d0f221e5c3f1885f2682126c1aa82dc823f13540ae82db06c60f9c7d48181115e223c702819b0d921abc08f809102320bd40f280290586186c05a4283838a089682486f50342071c4d18874833b0db416d822123ba3ea49678029020609ac0ce41c38a223632084cafb1cd631e2051cc7d080a31fa040c2fb01020c0405b815d00e2057c0e6855b06da0c5c2b58581099a38bc2f88723008a1a6c35786a701d244fc9b58167096209ac32f861d0dba18340f283cb0e9219fc1a181c50c4212943cd90490f421fec42a882110d211cc38181091ac502062c0882901020bea04ac243057d) (ReplayFast.packedGroup 6 0x6bc44985450ad6047c15c8470823f1514038811f15d21614436882b161e1d9420d821e895b001c0d784ad0a7201c432283cf05922e0c5c688a9114919165c08565174114e60d780070b0512b65618acf05fb2b1405c82fc8673001c0d784ad01361a4419c8645074e1b4c29c837d8a9201c420082b906f91b4e36983a70d2214e2369c07108020b24634464580e21b5c090849b0f1a11c458443398d2201c431a83390b061e1445480c1114a2e322c1c583173d0ce656783391589186e5c08b9503a22e32256c0070d2206bc30d85490c8a15ac369877f1152161445284ad0e96338a3bfc5150e8b33846cf8e831b2d1b4e03884010e8a3a0c28a8d248c3701c436983d882430484583449b88023a0c58d413b8a8a0ae2003c1af00e2001c0e480230cc20fac93b813b0136130c1b5c989024d04ee0e4932d06d6078424d83d10ad619841f5927706661614252813b0f221f8c9c4449b8ad601c421a849b0b0a22942568d24893701c4410882320921e4481d841f093631ba21ac5151a450786996807103c210d449388a510461e4442a841f0fd62e4a21ac51517b50dae0e48071071615ac3bf85b71079001e1b581af000d0c9e9968b510ea62d4a14ecac3159e2b4418f8ad683c3186c56340078986026c09380b7086a01c43c283d1000e0e8c29c83a300e202dc3c2856b066607844528b5b130a0d74594910513120f9c325871a83c30e8c5a9867306ba2c9c88283e70c9649dc4c4400780e21e142b5829d064e15249aa878f0f22208c2c28007114a31ac0f08d3e800f34dc2888006864f01c458d8aeb16322c8c1d288a50ce614441938b1303022c723c2c47307b24d543c887e310461dac3c288a525162fda3c2c95527111dae5d888a517650f665638acf15b21e34568436b835e1dac1ec878506d614546458c95191a1e364b6928a86d70e9c1e88515062e367c288835d25160dac6cc478580e21e1428a8c668f0b145469681e11a450f660d783d90ed51dfe0388aeb16322c6c18f8b2087b322fc3bf856b167e0ccc2c288a507b11dfe03887028ed711cc10485f08c372e0c5d883351771082647380710412161446284a909562f6a104c82310561e443b28309041212be9458b9484131e449aa903d033e107c1048bee86132e0c20f8bb0835f06bc257840506110d06038834115d50c2618484bd0cfa186c3b58515059216dc649476b8a2a19562db8ce88c3701c42008515059214ca184c4bd0cfa1014442861b0ed60c242c2865511890c262b383088ed7208c3c89355016e002c5b444af80e212f40d7867d0046032425783d1080a1dac2a4813b0f221e5c3f1885f25324e243bcc5150dde1c1c695476b80e220f42db87038a2a2c5a356c167059912be25e80c90cfa22141c5813b0f221e5c3f1882310be12bc2c2840509af23142558baf0fd62f8a257c56709ae016c5d9438b910a2b1c56b86a10a2207bc25741af87161ab43818405035d1d161648c70835f06bc3a28e8312591d2e1648c8c8e8b14543a241af8a9215ac23484010e96144428a81af25151d2e28a8cea8e8b0b2464a47038d5a0e2c20286d3960a1b4c36bcafd05922c42369ce8308e11ab61c5866b880a191628a86448cab12ac322cb9d05922e2231ac07106822e0a30dcac305922b121c5c38b0c3610142a4856b097a032409d8791104616141d387e325321e3c14e846900e2144428a800720d9186e20280710716144428a8af116922c5c5a183a525160d741b5c7e106d613c21c5c0c9097a01c447386030a9204ec3c887e31046161420288c509562f949458bae8277152481e9355027a02dc0058127010e02440c6802905c2134409d838b0726421a301c4050be31454566457f8a2a334a2b2c8e9083d08ee0d3823a8a730d743014533880a319a287c515169112be569853b15910aee3c882ba892b3eb40938099200111ce2a48545159d114e1ed80f909561f0a213d0eb114a33521e1c8a5102e36021c8cd19114a346a1b8c37121d506be3f087e7000e4c0a0c8c3a705aa06ba003c3a707a215ac8249045000e071c38f849503210e3e5a988a516b50d06164840083230f442b5903b0322071a199c3d111510c9e1d2882b0eca2b744dc8323a74e2c4a0c8c057095e20243bc91c503210c66359821309d90c5e1ae841c86131ef45d042fd914a2b4216ec09b188a4dea16bcf751649072636e838503910aee622935484f313646bc423b8aae1fdc2a0420d948a12ac524420987561bdc1e99147061107c650489f70c2227ea0dfcc7f257a33520d7c35704f1052e1b3925e825712a40d5411f92b22c1a084c01926f242ac07640ef85ea187a05cc8230f220b2499b40938e461fa2040ca4905922a32038c2e900e2144402a40718102024c03881cb01722b0c1d280ef110a2b5c3a98ad915a2159c18f8acf0be6144456940ef8396044c5648673071e2b6205cc07101de047c0ce8109017202045be833516ea144409540ef8212024c04080ef029614445e2414b879a0d6c20e851117d204ae202888a81df133408480b901260e9c2a4808102960f34735835b0ce610743f187e7025605b43ef87450a4a155c3108bef01de0c1428a85850d962f6c2528332829715245e483350ea62f042f98bca825730042f98bec821302e40498071010205745c98b8d01c6047c05140e38ace))) (q (ReplayFast.packedGroup 6 0x337a041c04d159615ac577800701e2020c59980a301722cd42a284a905721f0c58183d70b4e2c9205ccb3b063e09a2051c04d167a013456583df01062ccc2a2800701e22cd425487c28107047c026c58103b202e4003804d010615ac07883d1038e41243f0879b0a924bec03880a3271231a42548c6a81470f4442583550f2201c420f93891a5e30842558099138a348a041c56b01e20f440e3854920921f8497d8083271201c463584ab0a65020e1e883a70ad603c40e390490fc2212c3cd8791207a15249aa803325f6067c13b886104fa4e2442a8071010610143bc40838c761214758811906fe3db409684451f66020a026c0b9000e0134071863503222e2c5c083cf0c3625c45c9830d0145064605c804d000e038c2c182c90c89038e081810501c606445c58b8d114a20ac3b2805b037e2e1441d80a28323038c2a4819105c2078410487e30f22215420f87eb17d9082602d820910922dd419a8b7c85c324cc2d38209079a0d5c20e851117d108265e08565178506461d3854900e208243c280c117de19cc5e0813582f2102c01440e380e20c24402876a809b19ac25e80b90a92001c0388103020a04d4330804d03222e0c5c68b9306f6144409e8b8f1076038a0c8c4bd0cc201342a4819f05c20c8c3f182fd080a0f340c8851517c50c8e170805b053a14542028bbe85fb215414e87eb17910b8603884050a2a2eba0dfc071095e2e0a09ac8e7020a040c1d3854900e204d40df87e30fce21543ef8585080a231426b84ab0a462f940bc8673177d06fe0df829d82f210b20dfc807271105e60bc82e0826b0e9c2a48071177604140388b6d0ce61d4c5d58bb923ba148a05cc0b9000e04d42b580f107a2071c82488210fc201c40df88a527122c6a0dfc07127122c6209ac0b915862b3c09a82fd159e01c45638ad10ace229414e882b0b4e1d9449a4135817201c41ec40b9a19a001c07880710c0615ac1e881c720921f8405c8719026a03cc9c4834081e71f8425e8661009a4e243738b20817315ac07883d1038e41243f080b901e62bf45748e8315e903ce1648b112516100205cc56b01e20f440e390490fc201c405c938915d502e62b583d1038e41243f08071271215ac1e881c720921f841d287a110d22c8c56e83232492192c3bd404d8c761cd434140078b02001c0ec403d81822902009c78f0f220df49b74007807a004c00380b90a9203cc026842904d207240df836b18fd06fe37a8071066a0ec429d81be885301c4186841b0bc20ec468d8d830b3635321d8c3b1114a11021d8c821104641243c890eb083e33521c8cd19057210021b5c2b918b506fe0d08d1919aa352c1ed90eb05aa06fc3cd41c99afe0ae466e404d81e602e401e856b0026001c03881c9004609a40268823035f21540d78c6524aa321a026c5490722161445284a50a3635fc04d9255024e217405b804c835f1e4442a841f1a3249546bf40f3817200f40098007097a19f40798197832e10144844197880a15240d7819706730ce466990eb0f32495219cc54908a615fa0d7cd8719ba114c6ba40f3800e101419c8013097a19841608405230a19f405c803d0ad6001c03880f3035e145416ec5110d4235c471184cd0afa04f482b821fa296477a0d7c007080a065e038831681e7361c0d78d74817300f42b58013000e01c458a8aef166a02e4599854505720c7c58181c9167502e62b584bd0cfa230c59d84050c8e17a42c2403d800e2b2c5c3801306522f44079803d017103ce5e88329170e07245eb8335179e00f625e8405043e12ac5e64013800e00f400980bd87c202e421480bd01e6335c6bc899109b103ce741856519a902f65818b330b922cd205ccb8717362f3c5e880b91149004e29c8549095a068401e800724d601c41f086f707be02f4009892f18fe319445284a908ba0eb4288882110461f0c0d5880f20921e4407b80f30d6a44d40d98133099502f62568007007a0f8429c854924d635e426c878f0f22411441192490eee161432583e7094a146c93b809b06d5004e1d883df0dee15240d082dd0b0a1f0c0d581971042208c07b80f3093241244d1879124f244d49bd868b09e604cc05e801284d309a46bc42dd8a9212941be851b0f1e0b721f0c3e11b0223a46c44539895a00f4003926b16662cf459a83df0dee15140d088a50952117441087c30356203c824904501ee1a2c89a84f3026615b43c58f7502ed12b601e8007159612565c38bcf083e1e4441188a517a104360868cd28853316c7418c80835f12ac10f40d999be35dc2298d88807b001c06c81af007a101419cc51518f900f625e926b00e20ce410f803d080a0aec21489951b0e1444238c769080510a6255837d1aea214c92a403d897a18ec20282bb12120ec42a48557095614446b884cd06fa1e3c9bd81b3016e04f4093848f1c9e477c0c6846124da00f4282437da092411440b4339880a0c5e28a8d16857735dc2558d88843f1524038858510461e449bd80b704fa12520d7c007023f10143ee40d98f96001e0d78007067212b408f821f05760b242a482b906fa16dc6518511061a036215dc40105760c5c4528c5e862f20ac214876518c6016c20d8c58857710041e88316843f087c2a48471192e114c8758c8b0f36026c26182ba88e30b2410fc4010b6e33cc288830d19dd047e2568339000e) (q (ReplayFast.packedGroup 6 0x9ea106c3f90a2a1614287837d168106fe1e887e1271208240cb40a5a09241140df80a511c50826288805483d709940ed832683c30d8c37641db8c7a08d20dfcb1124062c2a0ded32d16762d4456b88b716b104d631f8021026a036c83441af96422d441df90fe832f2b1c24d8b22832308ec21641698aae22b204bc575012d057e1d18726827305540af413584f612e2051c3d10145046606986c2801f139c00741058ad61dba074c40119790156174805481cb04e417340ada0de240a038c3d50ee501ae1d486e6809b14a41794047a1ae235a003c07100d6001c0e6804d008e03945278a0d0ad602b451f906710ba1d8c3ef87ff11a90396035804701ca291a026c559000e0414176804702a6001c1de8559020a1ce484a82f70d460f9402680e5039a01ac08c841b08f21974302872d0bf624a407484a50d0903a62b580e90b0a208482487b3180d04660238007077a15640828739212a0bdc35183e501ca160426384790cba1cb42f68684820b013400383bd00d603940238a510e8629245238e83114a28f4410816906ca4652074c5490a8a2bca072c515008e01ac2028a4481c7466c20140ad80d6001c0e681d313e501ae003804d015a011c07180e900d601c42888153099a039441f89010afa062c494831281cb15242b58781020a0cd4072841e820b29b444e8471155103a602680ad008e038c00381cd0ab21d0c92886210a2201ac1de87130d4611e430280eb00e2054c17680e9020a2a8c46a80c10f1e3e7482286e5066104163948e8314da296c1f192c7112a29f2074caab0e522aca072c56b1562004c55f40ad809a001c02380ad01c607342b589ff063e2802071c40500d502b60238007039a281c0238007077a1d0c2ac871324a21aa431480ad122e0bea056c007008e01340e680710e860ef450489f704520eac1f19211112a27e2035c04d000e01c4023806b0a2a15242b58a6b015a2a7c19a90670d42144454b885310ba388c0a987df027a13342c291df081a2a64358837d0b5e2a8439e8916815b1d0c9c9855924a22a5c3108729153101ae0238007039a231a026c04d000e01c4035836f0c1a027c4e0406b808e282a026c8cd008f074c003402380da01f2003c06b000e008c5214007800e0134035802301ca038c0ab8047015a2a4a023c5450ad6124405b80470d122a32072c02300d62852071c04d00d6008c54540d98b961ac2056c0470ece21b2041c195092101ae0718023010601ac056833301b102b6011806b0159038e011806b009a291a06cc8a5149102b60388a3e810701ac0118a0c80d701c4056802300d615ac04180d911721f8c3f388550fbe204c4528ab08107020c186806b0ad602b42a2804d0106008c03880e3074a22e43f387df0b0a1f8445280071356236c88285e70c96232c21181571c5e124420586a303d621ac07440e381c61f9c3ef88a514dd038e1d282c9274e10045338a291092232206cca75063e29ba035c023015a020c03880d914221514510806b06ba0b243508a0f01ca20ec50940d9804602b4041807114220364164928b141e24cc51140d98fce1f7c4528a1a815b01340038071015a038c0e58a18815b020c1d2804d000e068c038856101b215ac1e8802302ae38bc26684910d46011407481b9015e02b422b8a6d06ba4e243f08aab220a179c325842303d611e430f4103879e2e9a071c02314da16dc55440d9809a008c50c40b997da12a45fa404d809a008c05c40cd8c2a194c22f884281731014453404d809a008c0038071141a28fc05c8a510b6e076c52740b9809a008c506856b00e228fc4a8800702ae157c0d180b9149e1be41e48491019a1844339928b06ba054c52087e1220a101443885e702f241243258a4908fe10b40378ff70c8243ac51e40b98046013450680b90ad6151c2c28405041902e61e8856b00e22544410882b0e9e412482287651482071c2dc929906aa0aa48df8a3c809b0134003855f00e2055c041857d0542173c7178405099a06f48a5838111821cca026c04d0046020c20288dd01721f84038928b119102e620288dd099a179c218918509fa13fc1d2867307a241142dc864b0ad641240e380f10592145452c907514f5020e01182fa80d728841a68a22809b0854011c1cb000f020c2a4804d0652008c00380470b0a208c3c88716800f008c02683290106001c0788071092a01ac05c8269035e1e6c4118427017b1e6c41181c7114a0f5c6a58511107635ea05cc06b009a020c0118495000e15641638735061a10a4081810524b6056c297864f09ca237c0f5406b809a020c01184950a92001c07883e1017a040c08283df215e1f0c3cd90490f42146c3c8882110d209e44528f75026a352a011c58103b202e40268083000e01c40358197004601c4003804d010602e40358103020a056c202864f0afa133410f8304804701c4003804d010602e403580230a2a10146b7810d1aea0ce4696402380e2001c0268083065202e403580230aae12f42a480f10206041406c90af0f361014207802909a205b444c40d98aae15246ca84050576038c2c2817910463964456406b897a1524078863b080a19f408c8523020a01ac03780d90c9e17642e041198a9205e418b83ad01c642bc2e0879b0d6619343c8817b036a21bc8c140e38576243c6aa40b9809a1f2a051c3df07b6) (ReplayFast.packedGroup 6 0x1c00282e9080a15ac00785490ab21b7c03780b701a6031c43c878f0f22412482288230b0a004c1e18d8880271e3c822856b0026360c3bb833102f21acc0a2802880df18f41e384c301360a5c14a812704ce044400a806f0a161ed2035c35d0b31013e0e9806b001e152402780bd041202e65dc87531775013e003800500d616043a482e900ee013c0074077896e09ea027c91300ee2f645cd8bd7179e2f44027810e80ef244c2a48691015a25c405c858480d7074c0358077017b08245d6407780d60014104840117662eec20281d1176101ae00780050a9210140358bd917362f3c5e883dd01b901ae17480070c7a0f1c00284c3000e026c00781a90f0a02dc14b8295024e099c088806f0a16459a002c515000e01ac00283eb04ca003c2a481d312ca1b741a880f105d601dc2b580bd1a2e34ac1d383d125ea1c8c3bc40bd8ad6001c1a883ad01c235d46b7906705ba215405e40e18ad60f444da4077979a2ebc5f180f30a220f345ef883b177d01ae00281d300ee15ac00785150a92043409f812108020f6c0a184e701c234ac6848d17076a212c166806b035711543f14121801e001428a807703a6043409f8121035616dc19c8d6e8357003c28a81d307b60ba46848d750b32026461d413f827e14ec0a1c51100aa349a09fc13f0a2214ec6b8413f8b6e144429d8da882431954669407783a6145403b8209175d01de0868515179a2e7403b8be2821b00141a8800680b31e9402c41038722346a056c82b0eca208c42a906702064e22002c1d30009015e83f8948800b145400380ad001e15242c080050e92015c6bb8be51b5a0e9c1e8856b0b6e34b439183bf1d921bbc4cb4057821a003c2a4812100ae04fc44386bb131635d4032c3b500c904fe6ae87531a91015e0078549000e04841ef851105d2015c13d80db097a4ea4223800b1e9a3b9a086c00f0a92001c09083df0ad200041f3833d1cbe3b9c09a8821045e08b402b85850b2a0c3c21a84a91a49001628a8007015a099400785490eba001401280b7122604346bb8be51abe0f44468410d835a1524086813f110e1aec28d81aa827f15246a48d5700264d52086cbcd0d262efa056c1d30a2a02b40868d7717ca36b42db82091a59015e28880571aea262c07140578a921d4c02b8d9c82432f343a98be2821b160405687490a2a003c003810d0c7e036c25e814308c2431a056c515001e02b46bb8be519d60e9c3488da70ad603e409d92f51b3e0d743f68d2c815b14542b480070c7a0f1c0078581021a008406d84bd1c9e009441687ed0566459c13382170016181c0888957015a4c0446c864b06aa04841d3864e821b42240d7810d0e8a144402a8057080217246924057910e152428883a70ad21bdc0cf835d25164ddc0f982cd25ea1f8405d80bf027e015c8de89a30c8506be5e68bdd173a07445ed41979802394c5dd4143897a18fc2f593a882434414327400f8396003a052cd3d1a6a17246a34077879e03ca007c00703a6003c03b8acb166a02944108823209221548758b0304ca259436e8b15022a49543ae8b3a81e74e24828925480ef003c0e9800700ee130c08f81af01e609944b286610dba03c41c5856b07a2071c3cd88550242183441c8e130c424b0c0de412187a215ac0e39049026a01ac0de40f381e6001c03b800f0986047c0e98121032e1e1c0a141af880a4cb20a1c3d1035e16dc0358143163506be1e8856b16b22c8407c89b6832f0484104827b032e16dc58c813b1635065e5ac80f90379048620085b7161d03ce0078077098603ca08fc3c70c7a0b1c39a83730e221a0c34385250b8a1974306830b03ca4634346838d0e5d03ce00380f304120e2a079c63d0e6a1a1c3068ac080ef003c003807704ca259436e80f1022a1d742f8856b07a2071c82487e101e6151c9c48b2081e7003c003807712ca099436e85f107a215ac07881c720924bec48d8703167e0e8c0794077801e001c03b854306e60fd203bc5f1160a003c03b82091636114c58b40778b6e4c8428a830d168d003e0e98007001e2cd459e8acb1d062c0c03b8821014b229408f8b3280ef411472f82d6801f001c106812100ee15142a380a5001e09a413281ae814b1014239407782420834003807716461e1c5734077800e08340908207001e09941e884c30136144405283bf0f0e046487f81eb032e135449c8127018e0bfc44d8077046201d40a2822d0daa1fbc90584cf0a4a48520cbcb5508ea12a40028847035502963a983d116362c841348005095209c4589400f87a204840df80a5001e065a103cad9158e14443a98ad305962b5a090c20d0986026c1fc800705d20e8c1ae82070a8a08541e892f501e2049c06d8b530242184411a420786ba0e8c174820d0986026c1fc8007042a0f442db92f52532144407887e10fce049c82287df01b616141c7837d130a1c745aa8b5916521acc2f383c7056605e40a28423040d085620283d8841b001c2f8821504ca083411d85450a8e06bc134c265004a18bc0f581f7163108ee2879321000e17c410a820d0ea61c0c165883c841b09942db8511041a151411a8b53004a2d9a11ac3d127121f841328985251a397c2238b26841b0f449c487e70fbe08343f04215800e17c41e883f9037e412405281c709ce03c402a819727121f9c3ef820d0a8a048406d84bd0016))))) (q (q (q (ReplayFast.packedGroup 6 0x1f44bd8490811b055c0cd4067800a00ac069815302fa00e40c681930922019c94a813b0306023406f913f000a04ec94a91e101e504860028c32814300140908aae80cf1cd40d7817d007200ac01d80f30256028450580a500ce04fc2788196825703cc12a82130442001409541af82fa1cd404f813b029106b60028b7a82930014069815300564bac50580a525d204fc94c87e1032e0a3c0a44197800a314a0bec005005600ec1e4856101a6054c0d18157099a00940cd804502ce060444d9295015e115c9a1856304ba051650580a5027e0b320a1d15f12ed04fe00292c4827700143ad8c32825729cc5488a83008213b2090c0051bfe254450f8a61023e3c9a079c005152203cc526411f800a29cc1ae8a90823300146b9835d1a5103ce1648a608057073401540e7800a4a0a067c00514c22af450f9027155d01ae3dd81e48057073c002806b019e29cc5488abb143e00ac0be8aa68197152c8cc406b800a029406783c5034629cc50f835d155e15d42f188a1157a1a6c317875d03da174c06581dd00d62a0a070c00519b609345ea40cf800a2a44539835d0746287c5308005079e033a069c1cd00e3001407981cf01a6024c03880e7027228da069c0f3039e055403887010df2124405280d301c20b6c09c83630871038600281cf0e021be40698a4d074a0382069c0f3039e01c40d18fe301a5043e1f3822d239e3ea2079c1cf000a29cc0e680f3000a101408740f381e6029408c8005154e2a0c350854b03dd04660028071146e2124087c5131539043633083eb04420d9c3b89293057e1b34135837905e903ce07986110149040e6b4859b17f903ee0028d510b362f52079c005143e2aec55e80f30b362a0a079c3c90ac225bc038c1cf00e1024e0028aba80e30014530807101e6073404940f380e2073400280a501460b6c1648a4d10ee28da049c09301cf029400283a901c3287c54180dd8ae20d6c07d4093839a001405280a30126034e0028155143e2aec54180e709220d6c35e82d30ef9028e0028a7280e3073c0028a1f000a028c0388dff075e29841ae80cf9e4e2aba05cc6b90c0102b60029178814b001454840a3800a028c0e78a608147073c0028abb000a01c405186111579028e00285e301270b245264077800a3702038c1cd000a073c548406f893a0e740f0406b84ca0f9c40084b104ca0f9c4009085045e033c2a9829280cb4c2450a405781e22032003c0f11039001600282cf000d00962ad92e0804712348dc40138f6605bc0d083a306ae0b54038400f9c8e1e6a002c1d30126001404d80070026003c33084c300461c12007c09300de003c012800700260994002806b00ca0efc3c390ff01461ddc03b8d9500ae360203bc5111eea01da051c86510d241fc3ef8d7f114a361a03bc56b1aa6352c6a78149021d0196037809300d61604003800509861d24012800f0136152403b80a312be341c68f8d210d760192051c56b0a92028c1ef80a520ce354c6bf8d870d7604aa051cd951aaa419c1eb80a480d7003c0128007000a026c2a483d100d616641ad80a30f0e30b43a98c2e8147344c3a98d148127001c009800509860f9c132809b02f2013c051402583a6001c009802501262eb44b280070026024c0568bd7004a2eb41df800f17b202e45de8f75017b41fc43240b9867a2dc2056c007004a024c9ab8bac812700940038013000a003c03780ad012625945d584051cd61cfc3b54093815a001c29d80930a222ed2056c00f000e152405c83bf012602b47358bcb0ea62f22056c7e10fc6411483f81971eea2f22049c11902f20d8c49c855d0dd900960128bd1001e01bc5eb906710ba1f7c0028405114a2f3a037c007000a024c0038013000a160413284c30c5e0acc0ed81fb0c1a12c44ab4055a4ae198c17740258026001c0128265000a026c33084c30dba1c14027802384ca1b7433083eb0046183441c888108b618b44928856804b009400782e900de0152051c127057a08b417f406f8b021d2400780070026001404d81a9098601dc3c2804f188901561d6880712e230043398bc8809f05e42058938804b001c002809305d2001c0098265004a003c0d4875d016e1e12009c1d3001e028c02780050a92144402a806f00aa0014009804f0802028c1ed800f013616641ad80ad080a34c429d8d0a815b0154200813b1a7214ec68640a383a6013c05e80050026013c00783a7080a144402a8bb50ed614ec41585d71755024e261811e809f0014009804f001e15ac04d8549000e074c261811f00d6024c1ed84050146419c052c85310ba41243b181c718aa21e2051c1c91b0d024e007809b00d6101466e8cd701463352035c3d100d5013e0e9800700260014261811f001e013c202809317ae2f445e780a38fea419a049c3cf015a25c45fa88a517d9013e007840517362e845cf80ad1149004e0e9804f000a1604009874901a6028c0078549000e024c288805500ee040a049c4010ad6003c003809b0a920e9c2cc85110dde015403b80930149034e2c080130e92013c051800f000a001c04d82e900d601dc28880d319be360409d8d8881a7034c741899501c6361a069c94701c63372037c4050205004e002804f002610040078549000e10149ab85590dbe01bc05b810326aa1e3c4c890491241004e00780050136013c051806b0a22) (q (ReplayFast.packedGroup 6 0x35421b9c0051ad10dae0028d6a86af00145fc4351800a2d721a6c0051b150d060028dc2867300146e24333800a2f82194c00515a90c9e0028bea864700145e3431f800a2eda18dc00517a90c5e0028a1e862700144ce430f800a3642185c0051af90c260028d7285fb001463642fb800a34ca17cc0051a390bde0028d4285e700146a242ef800a2932175c00518ed0b9e0028caa85c300145c842df800a328216ec00519350b5e0028c8485a7001448f42cf800a312a165c005183d0aee0028c108573001461542b3800a3142156c00515f10aa60028b38854300145b24293800a2d12140c005169d09fe0028b1e84fb0014502427b800a310213cc0051b7d09de00289d084e300145ab4269800a3592133c0051b0909560028c48849b0014557423b800a33c211ac005161908c60028cfa845f001467b422d800a336a10bc00517e508560028d3a841b00145fe4209800a36aa103c0051b2507ee0028bfe83e700146dc41eb800a371a0eec0051579076e0028d0283a3001465641c9800a368a0dfc0051b3506f60028d288373001467341af800a32420d5c3df0aee1084432879b06620714359859e830718e495c402d87a600b20bec73b21d905c6365866482c712c417a82c282a300140ea8d9082931bf437f81e4828b2354551413b83ee0efc82f82ad1fe5040e1df836d24f60c6c1dd860705be154a06fc5bf04fe0a047c040cd800a002459c800519b62f540028d851a3a00344208d90815f002407040a9800a364c8d98d90811b001466682c918ed020e0028ae280af15bc37b819f0a9e176c19a9049208a44d4857833124921b04279880f01521264066404f8932203a004c005001207540068d4116ba370c1ae804e801300240ea8057000a0034041808d015e040c0028c1912e102be0028c1906ba4b2c1d28b6315aa2cb437a86a105f20b5428f87d2811b00140068083011a0d7405780df17fa00142b883d1001a0e9442582cd0fc2059c824881b01e226e462840df800a0d74833885f0eca212c0868b7a815f00140868ae2811b0014006808d01420b2468040a1800a37fc4b8408d800a248a041c005176e350c58f85711352344416480e9021a04ea02bc1d5001200140068057010618445b24083800a4ba404189711b8d020e002835d0d72028202bc00525d235146a18b1f02a2480a004c0df0106002400280af000a0d740ea8b5d009f419c42f876510962fe2004c00501be0234041800903aa2d8c6558dc717fa0d741d180050ae236fc00283d110963c9c3f08d012092099402b86dc8013037c046814503aa00141ae906710be1d9442588590ebe1f3c429819f17222ffc00489711bfe099436e804f0a262f82004c0050fa21a8437a835d074630645e386bd05aa490437988110fae0cb42de851302e20a7c0044145800a075457c800515aa051400284c30a262d120a2c571117216c43f08dd32092036c13d880d01e2002a09dc13b01f9037e002808301be07546a140df800a037c0ea8d4081bf001406f81d5176e0e9c2a783d10ae21c8c3f486ef01fb0f442a783a710960b340d587e081bf00140ea8b1e815f07546e1408d81060754046800507a618445ae89711b8502868d9827517f9023600283d31a8225ac6a18b1f0d7215bc901886510d21e443d08bb7076a153c1e9843b0b81020e00281d50019019e1fe880c807700ec033407d839e00e2033c4e9202a1ba4818403b8d361b8427486ef202d00e606981531c5e034c0a98039031e00ec033808d00fa171406f8367015d01f67178481089a1422033c07d0072020c0338fe92479019e033803b800a028401d802b007206640c780d302a6156c2668175090a14248c287bf06ce28da050c0d302a638bc01d802b00fa00e40c7819501a6054c2048873080a1ac42848f5308961a1a046c0d302a600ac03e88e10142029201dc07d007206640c7802b01a6054c01d8083092e48f43518fe9011a444423c408d81fa11e428480450bf6095a03ec039031e06540698153011a1d242be807c827f15f41f58305057e09b410d412b800a2a72046c7350119037e8d4880b0a11023604680af814a00145398a1f1506261455e408d80720d9c02240678c1a011201cc067031a00e406981531c5e17448a586b10a1216ac02f407d90e6460a033c11f01a6054c717800500ce00e4069815300fa02bc046848102ae408c0cd8181008102360698153011a38ba057c0d302a600ac01c806700fa183405781ad024245540ab819b07fa1ab2057c02b01a6054c47092ea80fb38bc8a5807d203102362be86fb0346156c0ab84cd219e1744124847e80fb1b94811406781a6054c01c87490afa00ac717914b060a03ca022c005146d00e600280d302a601140339295027606043ed8157033600e404f81b880cf011491e8067032612447f480d302a6019c427809f0291019e022923d00fa019c0c48fe9092101f6022923d0c520f2403e86050c6d01f6069815300fa06242488167005600ec2b086f903460974266840b113602bc2a08563028901f60228067892e138c0cd404580ce034c0a987350cea19bc2d980450072063422c85870372400c28485ed241608648f3816323d1011603386750b66207c1e480d302a601f4271802503360114438841080fb019c337867b0056034c0a9860d01e602340bf81810312) (ReplayFast.packedGroup 6 0xf940ec8045076e094c6e540a381c6007a022c0e307b205340ec831704fa028c1d68045019e024a022c27d04a607640a680e3062e0f64051821f233607741f291f50089087e17783d9014613341d68317053e024c8cd81dd07ca15f439780a301261a842a7835924260cd409e821f07390afe206914c853f028c1ec8317019f156417681dd0082033c1f1921081c7053427381d904a60c5c13e83dd21da077418280a301c60a7c049414d83b2094c18b827d02a605340ee830d014611c404983bd062e077444a82be861b077432b82bf9e360f620a6c1d9057e028c0a68044860b07641298656857f054c18b827d0b360f6415f809320ce214c824824d21d6011408683d4857f0c5c2cd83d903b2094c14fc3bd1129094e0ec827d04a60c5c14f80a2857b3a0c126429f87ba1cf43a181dd0126098623880e284a7094c1ec831704fa1cf43a181dd06be024a129c31704fa0c741ee801f0e7a153c1da81dd008246640c3c187243507f63a0849282bf060436491828283125c18740e787520ecc16b40df81be0be41d3827e81bf0e8c1d682a880b7057c82e805a81a3073403e408987d60c14330826506320afa00fc071056601c40a0837301121d24049801f04c20bdc16a830f06b60f340d480090afa0a7c10683c3109619843f090490fa2250c078849b038d007e04c830f06e60d6c1b681cb0762039c129825d0cea083423a884b06821f8c26a8791003e0b9c3e38021072d007e187884b0fc61e443f0904904e6037c24880b70776007c0688519044620341e180f904f1039e0e583b106da02643a481ff01ce23dc106830f06e60d6c23a884b06821f8409f904908bd039e18781f705ce0e940fe837306b6072c9d3820d07621f84277849120920d041dd84d501ce088c22f40e780520324223408980e2050404980e701120aca130c1cb07610226130830f06e602641b681cb07620d6c15e83410d7a08340b787b30f3a1f54044851304263fec104426184c20c3a153c36d234a1e0c036909e84c30f0c159836d01320b2417381030f0e07dc3d280210821039e0388141061e024c1b982f701ce09841a081cb07620af41e1829f87620b5418783cd041a221c0f5857d04f243ac14f879d0faa0cac1968167235d0a7e0cf82d507460f3487580f90aea1e6c3cf879d0ec21f5414f82a706fe1484251841313650af647081eb110e0832152c265023a048c29e81a5057909860388141061e024c2738494828301c40e9809280e301c4375800d05de050438781cd04fa0c5c00683d527260e7420f878f209243ac1264141801a0bbc1ec80a3039a09f4022819f075600349c9839d077a1d0c1b791fd07aa20d413081dd083e1bdc3ca4071801a0f6405280f300e21cd4020814104fa0e9c2534141801a077407980a5079a01f418b857706621704156886706ea0e943ea832d05de0a9445083d50d561a940a04071801a03cc052830d00fa01c42b081530eda0c5c31982ef03ba01041d284b2861b0034052827d074e03cc1ec871501460b54253800d061a054c35e832f062d129e05281dd00820ab424ec5730499126e2ba8278892b072c004405d80ba4cca22cc5550019114e34b9170889f0acc15d8083066a09ea21fc2b31c46020a21cc411009301249cc44378c0e24621ccc6f70dea07aa1cbc13d08a500c61d2803107e100fe01f918e86a70c2c006849502a107e60fc8445088610dc7b8407380e60d4c459902e83f307e4224843f2049080e1f4898082cb0efc101816487070fe411683db06350dde1b192b486930e641bb4311867e4912167c4210fc504a611083e7226a04a485742c58d720ab61e98e7a848b13ec451854082970b9c00682ee825303c40b3814b06920e0c094872482b31314521413b855a07544f94139872e00bc18840c7827607dc081844f018e0b144d7411f81e600341ae811f0566067417b411f81e60f9c1aa849d023e20ec330810d00120b3c38d8083035a0b6c4b285711f520aec0ac85db2092071c0e280f102ce1b748f28385073240dc61c411f86ba0f9c1aa811f033a0b6c22c8197035a091403785db0575047e1aa8439093609fc09c833d044219a42ed811e893b072c07942d98eb20b6224dc35d063d047e1ae82fc807300e40ec40f3814a03cc1ad83d881e703cc08f413986ba0bca079c2db008a076443b813901e5125e185849585ae0cd415444918a9a0cd4060830f06e60f349bb447f8b8e173434344539eb6114a23ac20d13520dca0c3c86510d217043c887a1030d02a610383df062602a4071447387f210041f844718a9e268215cc2cf010606b415c89a90241117e1e190eb04f108e60438099047111661ad838f08af067404144558f460a82229c4870775111e16483c2888308b48758266836f06dc215443b87ce1b442c84011899a155437c8579105e00444a985410c32092410d86371cba17d482b4005800a37fa21cc0050eb510d600284a6801b0014006442d800a37ba020c005008110a600292da884f0014974440f800a4b2a201c005257d1006002929487f3001460c43f5800a38221f0c0051acd0f7600288aa87b3001454143d5800a29821e4c00518c10f1e0028ba48787001468043bb800a36da1d8c00516c50ebe0028db0873b00145534391800a33321c7c00516590e2e0028d6086f700146ad4379800a))) (q (ReplayFast.packedGroup 6 0x14408040798baa049c085828d03d2070c0ae864902620422023c5d5009600bc8c2844b007603940888035047e17f402f8047024e042c146817300f207a422585fd00be049c1108109250901e622581270f1201d403c80b501da1c6c1c080c5047a433c18a40c589fe4a1205ac0c503763f4c27f8160808f00bc0258789230a112c01d80e5022217f403a804500a2011c14680eb0bca094c2194047808a01442ea804b0aa200bc8c2844b0b1e00ec0728111006a088411f85fd00be01d4109822b04d602d430c843303ca032c023912c819709ac05a853724ee0fac7dd80450aa207a4104818909821acc3a081c9043a07742768a8b01962a4a104c4e503361c340b381c9043a08245458a9314f2032e0658a9484570114028804b0aa200bc3c49185089600ec072811100ea00a4268821fa4ce1502088c5fd00be01d4246847d0912049c1b48045022200a2104c3d107f62a144b889f883d3072c0a7c1cf00890396025852b230a053c22580e5039e07a2072c209005e012c2958789230a00d411f814f056e0ad422585fd00be01d40728303033607a410f84f9086507a6022800d03a61a1c330874881cb0adc15a8035044200ec017804b0f1201d42ea821105120e7c072821f008a0bfc17281e8843f1e242a8805103aa122c4318540841300bc2ea804b0a561e248c28035047e00ec110814f056e0ad4325844b0bfa017c03a821303da049c022855100a2163c0e781d70a2e1d040f4843309a6150410481670312435c10f936503921a6c736821d152a016c543420989a600bc0cd850706061acc34a839f074207241048a7714ce29a444389f6843b011453a8a77035627da104c1dd09da484454a41dd950a27e44468261150d072650a89ef142228844038970829f112c3404111886601440b040b1909a393c247850708c20b4201dc1c909b60874017804b0076053c3c48075005224e4058804500a2150201dc075005e012c3c4821d0392138c01a823f0a5604442fe8075086602c47fb803a839300d411f85fd00be066c017804b0f1217f410e8075041207740e44209806a08fc02591850bfa01d41049097127205ec219421d8096461401a823f0bfa01d42a884df008a087449c843302f61f9210ec035047e17f48c284df0aa2011484b82098fca060482c41f985160cfa0e4c4e51e8e07220eec4cd20b1072684790ce80a317f403a8050836313348e985408347153410e81b082ab0034022414d88b2155402240f38396011206ac415005502e605c815281a324141fb409388b6024a052c0c901aa00a2049c1f90055011602081a301a20f040e482db029a0d8c0aa859d030204e481b804501261a9405283e7087630c2052c0d1039205342ef81dd04120c5a022c1c901a205342ef81dd093a0114052831701e60ea43e082ad0fc21acc82488af049a43ac1ea41c9808a02941ec83cd00e2024c1d480f3008203441f887e310aa0c040e4814d1c5e173c34d8ecd0739072602281c884130af41ea41c983ba1274038809307b21e8c052414d829a06fe06981528257154c0d240d181a2010208cc5570a9e0ed43c8885502da06d47e78537045500ae08c802b025506e62bc84cd08a2120a095c319061104660eb81d3025500ae08c82ed037200ac1d38a59079e072454f8971059229ac52281bf145d072601581b902320fb490282ee837f06bc0fb850d04f906f6312841f01821eba02bc2cf109500ae015811900ae075455040578a2e0462015c1b9005629140de83d300ae2a642b9871d208a176c0e440578d6606f401581b907a61bdc08c8a451532285c2b982c9034229640df82930a9e176c02b8837209241140a9827d215e44d438f857901e212640b3864b20ea203c8c284c8837b08240dc8a9e835f0d8423b402b837a0ba40dc8209153e0f4c01581ae837b06e450b82f1037a09f2178c119037229ac0e7829304122a7c1b18477145d08260dc820905e2285c0de8e8304fa29642968a2e85e306e454c42098232481410481cf03721f14535829303720f4c1ae8651152d082608c87410e4212ec0fe81b902a6184453541c9852606fe0e78118837b046444382ec8373075408cc119025506be4b88292823306e413e835b079a04640d7800d04120ea49d387e30f22215440981bf097a072c14980ff015605ac7ad869b0c4202dc09e8ed4837300341f6820906660f440de81b9023e072c0e482930aea0caa0dec341023300341048001023206e40e5833305260f444b881bd077e078404283f5132d04660e4800d04120ea41e7811905e209f41ad835882330f3c00683ed04120ea408c83599e4e0cca178c1c9001a08241b181cb077e0b6c14982f10f5a0cca1a0c2c9035d0cb62bb83df2092411489a871d2716059c35984c102a50cae4b880fc844b0ea41e983f10fc215dc16687e30f22153c4b882248633075c0ea8a88861b149c9cd43058af20fca177ca89148a0b2452c42ed839e0a4e14981d513f90a7e22e809684fb0dec0ea8a7a84a701e4867939880630f4c018421fa25a038a10ccf99082107362e88219219e11842084187801a12f422741638db63bea071c65f02c502861ea80e3045a02840e5823481c7074c1ea40cf842e0f1c73f81fa8147074c022c1cd00830f7413e831701c60f6402282e90146153c1da80cf03ba01040c340cf83b2) (q (ReplayFast.packedGroup 6 0x3ce1b68008818f078c11e85a10186007421740c38b4610342334085874e0e9409d40718a4a149c038407b835a09540cb8e83059501c6899850280b3016413c82df007601dc0388031042e176c1fe9045245e1acc2ed9049226a059c73c82c9045d01c60188277042a098410b40598076109c018805904f1017603883c280b325c410a81af04a900ee022810d01860014006807b063a00c409a803b042201641e1833507910166164814b05be25c4875879b010a0ac4151829e80770114006805905660164022810d018600c401d853b001100ee1f482db06c6031c02e902b0d9a00ea02ec36307d203cc366823304820172079c3e91c1600ec8f240c7877e081201dc5ad0d8e0b6c1f485b50166196401d405d877e0d8c37d805d0b2a0c440b2912880b301140638367008a02640868009120e15f40af865900b1030e022800d10760434004819d12ca113c03dc045021a00c4006807b10760024174819d056606b41e88105023e03f203dc10d00f6036c25e862b0c7e008472785d5040616d432e81e50186057c00440c386c6031c2fb407b821a0014006846900620e9c18e821100f6052c16f83c9215a25c4875879b0f2221540428f5b02d61fa438482630c2600cc061869f0c4d01ee0868005001a0fa401882c9078601c42ed83630bbe412411884bd10361eac078816723ca4ccc366823901e60b2c113807a826b08ec164805a825b182c3d3410d808a003e00782f906360034187803120ce214c8248441021a0482007c00f12ca0d8c16d8fa907d2198438d829d06a50296006830f1f9e204c310830b02f205a2007c031001e099a042c3b50dea067c3c8885506fe3d6c0b587e9006604b40a3869d05b1003e18d822d07b6177c1a6800d061e03e400782d7045a0c6c1ed830f0c3a206a007c363001e206a041c0d5093d0106701884a8063021402080310276011c063808281130d8c0f0811f02c5021613f80a305520d7413f80a305520104042823506520f44138800d07620ea47934085808e0ca405182a9008200341d8803102760cf409a8dd30b61011e05182a9008200c409d838f014a011c042827f00120a242be8089046902160518041014a0aa41c782710652020c04c835b006204ec04281f70f0e0db41538235004210d412e80f90cf63eda052c0a5046a0a26138804101460aa400683b107520e3c194827d87a209d61ad8f26814b028c1548041010600c409d80850012238405182a9008200341d8838f04e20ca42ba8454806309d41c7803104fe01140528457046900c60188275071e029411a883b04fa0112052c0a305920aa2018c0a305520d7413a838f01460aa417480450012060400683b105420f4c1d283f100621f841409049208a12f40bc832900ce492419882c901e2192c35982351122029213ec2e9014600241544275863a007c05182a906b60ca41e683a5274e1f843f19049208a21543d9921b10260d4415082810afa1014138857505920b340e3823502ce03c4330897723e509be2a683ee8497092c155405b80b60c2a035c55300d509ae26184bf0089097e8a5939884a70e9c0b0423f913e0e0484d41ef85e61a840f541ed855e196472640fb81f60be2079c127008901f62bc907a80b708fc12980f30716016c1ad83cd07520fc402287e307720a046ef81f704f5016e1ad83cd07521bd417d86a105aa0fc44b881ef00b61f84140851d03da1f5c12f86b700f903ce129826b01e60a04137897105f509be11f825301e60a040d7827a84d70f44193425382aa0eea126c32d0fc108fe52381d505b908ae3a4801a84431e6c8248e470fc225ca109c1d70089084617082c9078d01761f482db00b908261fa812083f3074419a81f281a701142bc815301a610140c840d3951601142bc81530af62a5450a81f902224e2c83c80d283f301140fc89fb0a9a2a3422e8109240a290c060804514d215e40a9857b152a28541ef86f70342158c43c878f2092203c27581c483f301142bc81be81a701142bc81530a5e034c4fd87e920ce1a6c534815d1331077651682751475041e2a8810680f315e403c91f2837715bc162402b888a00aa0c8c5130055061621e802a82e7105c0154171889200aa0b6c443005505861ad910e82b30e6c1a4413f82b20b5a063c367018d04e6330813e82630f449cb40118e6e004204ec09d1ff500261f6800880fb0fb403e411182a22a4a084c80302a904061c4813881db15f40b84027804e0552072c54f0e45032e1da8874818b0f7c14740b58a9e05b2059c149121902862e381e280f315e426093990bf210bc00a81cc80eb110418d4071814203a202fd183099a23d2028c4cd11b2460c0bd8190808f01c43a4403b8a7e1eea01ac30f063605ac8d18440804701d42fe918500be112c01d8047212e008c093803502f20bfa01ac047212e12142fe8023006a01d486281c2804717f42ea804b0a561e240179185089601e43408075007601142a88051008e425c01180b50c3207942198467050e1b2405986a724da07e410840b5816a1502011c551086603140f2846102c200a413780230085031614386c90d1e49b4231818480f30114028804b0aa21e248c2844b0b1e011c2fe807500f249fc05ac4cd086501e639d8666808f00ec017804b230a112c01a85fd00be08840728111008e185c03c80450aa2) (ReplayFast.packedGroup 6 0x106c53e403384262a2c0228a1900661cec022835b09de120c0a940d58d7228ea042ca95274e2a1a008c0e7008a1d0406a81530426290c02281cf027602140088a51149e06ac5064011808a004429d8a4f1482108427a40e7808a03540a982131486039c52792ef039e04ec50681ab084229443f190ed274e2902073c21301aa054c52180450e2a28fc0088a0d14a20376126928a81ab03541098a4281ab011406a8a3f01ce293c97780fd0af628342b883d101ba29040e78363027603943f4869b144a3aac0ff873b03d903f65288a0d246221a43d088650f22039c52783d30d7215bc06a887f008a073c09d854f038a032c2e040e781aa28fc07381131481039e50680dd808a26a40e7813a81ab01141ae81cf01aa290435e82d5065e283206ac13b141a0f444b88611149e106c5284083810a0582040c8e3162101ae53f80f914a900f601e89f880af28ac5148a3b13e2466c51c4033803600cc28b8044806700cc0e78012808f15544c3401381ae006c019857b09761cec13584a5008e192c398872b1c9a0e041c6801300d64814040805711762a344fd81110f361e7c2a683b50f221d840da8083016e054c1a286c50255015e04080330af61cec023864b0e5639343988381003612ec06b838d002601ac902826b094a015c5588a0721d61e6c3cf8a390f221d844448083016e054c0c1898d0349015e04080330af61cec023864b0e5639343988381003612ec06b838d002601ac135805714fe27e4875879b0f22222405b90b90521015e1d48033003603540a9827d00ae280206ac3a901b9020e2b880f908ba020a040c0330af61cec023864b0e5639343988381003612ec06b838d0796004c29a826b13ea295c52a83a70102121c09e80e714ba15d437d81c52662059c03c4081912e2952035c0d7006612ec39d801b094a020403589f514ba233c51e854d08ba4d54137879314c61ff42aa902c810322ec8d1871680d7021403582c9027501ae00d83ff049e09f4520401395462a2c52d89ff14fa43ac3cd8a310f224c3c545920515521bd40b580b703060a5c82f862d14da086c0098152808f006c019804702fa054c1358190808f129400d80330976011c06b80fd021601ac01b858901aa0a7c04040d580661cec2bd873107021cac252826b003612ec07e8a5d147a15d422e826f01aa298c1a282c703cd042e00d8033097603f42a692050216295c52e8a6314aa16c41ad80a681ab054c99880d51031042e0199205094a006c25d80fd053e2ac45468a7f0dea015c0a98571002605bc3d98a6f146604c43cd836d027a1e443f988fc80af0d6c02b40fd95462a2c52d8a7d21d60e9c073d0490fc24e9a06bc1d7006501ae46780c1053e2922023c9ff13ea0a7c5004033808a006e01981d3098a003425e801b01fa035c2628047066a0432023c4c503a6006c01984bd094a011c17581630215011e00d81d3027e00cc26283c9079e0b7c073827505c100ce0e984c5001a12f400d84a5006601ac00f81250396011c0a0811d0242221c091412585ba0416185832703e604141c541238a9607440de80768243153410682e1037a085a08ec54d003e09a40de82ea8217074416e82df05c212841e44105906e072c14040fd85ce111c18740d784760b74164830a80d7049403592890396006c262818680d704740e5801b098a003425e867124d2113a034c255032e20cc0904033898a006c00684bd023a1b7413680330b9a1922019c4c5097a003400d811d04d6049436e8661058200cc03481cb0282088c1f5871b02b6461403583850726066c06b81050011035e136866124ae249444d867b04020972035c00d0396063c0a08e4b01e501a636e83850cc20b0477e873d048e19fa019c1cb001a113a00dc26b097a048c034811d04d600cc00d84bd0cda19e431c862d00d648a41a3823707020e3419b4033824a00ca053c57501f9025e0c8834c8067006c26282a50596131425e827b04aa117400682b30dea152c169826b094a04740e58031081e06b4875857501f2025c3cd879f0f221f643b08f5b02d6127c019812f017605cc3a889bb0f62029c7b440cd8cc21c12057c403084e0c6a035c4c5003601ec091806b023a12f413590b9047d01ae09184bd04d619b4034401b84d6006c091866d097a01a685c8294804b0e441348e8306d5006e0918183023a04940e58203098a00340128749097a09ac85c841100d201ac11f8015031e0d9c00d88ef015d01a63d2826b21721d540ef825c80370474262800d054a006a012c06901ae0f1401240699cce01a2035c09906da05743c186770f8d01a6262820300d2048c0c1806b06da057447e406b801a03342be905723e61b2c362914d03124d940354069898a0034135918503c60494034922304b64504160801b80360172034c20306aa04940f1826b230a09cc26284bd00b601a41df8adb03ee0d8433b938f052a1dd400f820b016e035c2a592d5070600c49bb80e080d3080c09281e304d64614262800d097a085402e8205021610ac0db92d50d8a154c43d80690415042e2f783450cfe095c066828b0216009210ad18504ca42141c08336840b13141359185001a04741154203898a028a0f1c12504d6461433d906504ad0786306809d1d52024a0b2c04502c7072c01d410d839600c2074c0e905920bf2082d0b926fd)))) (q (q (ReplayFast.packedGroup 6 0x1c64005844d00190096005802503f601740188427008a0104016800c8083055401281fb00160164018842700ba01140048041005b026c09380b702d600b43c79045023e033a020c36303f615cc2a78427008a010409380b702d61e3c3cb904510be033c38f8ec907ce0674325869b00c2376c1614041808a02640d6402580ba00c42a78155001601641d48045008205ac0d980b7027a049c0cc80990122026c043818d001a002416d802501ea0e041c68825062a0a5c87f869b0c421c2c429885b20921ff487581db04760df4237402580160114006800905d20174018840f009e1f84012404f87fa153c1d4842702aa0e6482489a300ce032c0e2404182aa002c02c878f209200c4875879710be1e443f1805d075241142a7804103b61f0419886e30e0d01063c887e3004b002c213805d0752047c1f8400b80ba07a4018807300ee0224033879b10aa3f3c3108045004a010405783a9009e412400581150bb611cc834807c811301cc057805d004a01dc02081e900620ff4078800b015a022489182688017011400d878f10a6176c0b58fcf016e1884005842920d20aea056c0f703d200c42a781a102aa0e648249045038a022489183312492126440784f30d1604cc0bb856d0f1502261ad836a809f07a4018854f07fa0ea43f087e320921e448298282808301dc1fe81a100ba01cc1d480af02aa0e6404480ad04d20dac1f081e9059a0fc41569105006213cc3f0854f009e0102056c3a907fa0b340b78339015a0ab2044c07300ee02bc02e83a907e21f84824806701e21f8c3c89045004a011400d81e9006205ac05b800b024e026c1a5819680ef01cc19181fb042e01dc02e402580ba01cc012821703f60c8c03bc3a902c10096039805d004a011403b81db059207440e5803106e243ac11082f2804b0ff4039805d0f460092039c05d03d200c4133820706f242a403982f880fb0b8417581d1110e012202ec04902aa007c02e836705650176022807d02aa054417b81eb003e0e9c10682791d060d74062805c80fb05540228151003e01f40a582c907860674159407d82aa01140a881eb003e083413c842701123a0c1e1407382aa07a4018801f00e6082405880d7066a01f400f8045003602bc0aa8749077e02cc1bc8267040e038405e8fd681670efc2a783b507e24ddc05587e3016e11b423586210ff641fc723863122063f643438683034a0a648c586050165035e022810500b502c6039820903d200c400f83b5008a006c05780b101870fc408c87e281630de4103831b243604644324073803e011400d81e9006202bc058807301860de4103831b1e56486c07888650f6e002a061c01f076a030c10b81fb02c20c8a061c04500360ff40e1811911e501ce1b68045013204b400f8073024902c61b68045013204b400f803102aa11a419a807300fb07e417082eb110e0502039c1030f0e1042038c2df0c4a0eba024c1e9006100e62aa87b8806700443a680268047008c12e400d806600e402480710a7638bc06b800c80e301242c68038809300e400d8045007200cc0c084c1273a01243689185021610bc9d1801d00d211ec000807c80d34e640248579000201ca01cc039090600e4876804703d200cc26680b106aa0d8c1b3819501be139403891a9206601a2058c4cd0066060405888f903261d5c8f940b182f200e402381e903b2000401982870302066c26f803f08fe1044058918527460d3c7fb86d1102902c68f9850901261b4430783f71c9e05a408a85dc808f075c0514039808e028c02380390fe205543a4404783024e7401cc1810072066447c4039a30a060401c834f06ca07a4023803b0019011e0c084c100734614368915f085e00e402340738822030c11e40478d9e011c0eb81d503d21acc943807306aa0132039d287021e2112026ca0b03ba27c201cc4f70da213f436791850072011e0f480a3001b1d2400681d88073162c00080330cea060427281950142171c9d1848b016100ce0c08033000200e42bc858d0982011c8f986c90da2165c2178015009a1d048cb404d839a00ae0158f1702e2379a015c02b02da37aa01cc033008a003429d81d30e9100ce019804d06c60d9401c804d06ce06641b1803321da0034229869700361a1407e88ed0686024c7fa85a505c60f9c8c28072809b00cc0269185008a060428486d10d9204340ae86af03860ddc0f291e700360d0a086c00d229501360198181072a0d3c36486d1009a47cc292898721da011400d80fd05b6070c814891111d903f68cb80d90d0d01360c0834f0da21b249d18395006623e40cd813d02ae057427080fd0df201347fb40fd8d36465c96e8259087d00ce0c0857901fa1544241918323e61b243689185085e007400a810b033605741ca80330d62168c9d180011fee12ec233410b899a15e40c091830aa20d8c0ba81950372041a07ec181033223e49ce40478af20d8c0c0815d23e623e41bb40338e82011a013c02704262a2a013ca19004e053c4ff80fd14da01140198aa9110e29f4518852d14b648149864033804e053c4ff8a1901fa29b44438a7d146214b40d7930e804f053c4ff83ed01fa29b450c8045155600cc1f480271552145c52d8aa321d608849a340339556053c4ff803314f903f602280fd039e27fa07eca1904262a2c1e889711552011406e8aab0066) (q (ReplayFast.packedGroup 6 0x13c0ca8193003a10140068023001500760208193099a00fc00e815b084a00ac034401d80aa01040c484cd007e00c48c185f903260654027802100de00b401481e9003a069c217840902923fdc23281e502be07240118056807f01f40c680928007000c003c18d010e1ea402e4003800e00c40018091012600ac01684cd0002022c01f90ee8017015c5054003812217340378007008e00a431081e90062024c888814900aa002c0108003099a150430c81e5004601e40cd850702ba1b240334079808e00a40c090d7225a019e02b81c88047008c12d403f8062005c01f84f9043d001e023802903d20d540cc818f012a023403c86750b86183403386b3011e154c026800725d5023e03386b306aa023c02640798332063c04a808d0062024c2e68425029201e420383f72022034203cc199031e025404685cd029201bc0ca8047005207a4018807906da0d8c04b80eb0c9221f430c90cf0081025e018855309a6023c283920b008101e60cc8095031e023403781950062025c2a984d300f2141a04bc06f1ea603640204095831e06540cc800d012200ac049806f006200b402e84cd0082014c95b85f90d4e07d486740918cea0152047c031264902364859110807300c4867400580720012034c0690009022606e8004810f4e74002407f83da001203ec593000901ee083800480f3097c002407780f2001203ac999000901ce186800480e30864002406f83fa0012036c4390009019e182800480c306ac002405d8982001202dc6bf0009016628b800480ab120c002404f850a0012024c07f000901162dd8004806f00dc0024041a732001201dc29b000900d69028004806315e4002402d8aa20012014c1d5000900963a0800480431cec002401f8af6001200dc7470009006625d8004801f1634002400b8b160012004c5ef0285001e1f58054800b0124004801f0a9e0ed4022800b000a001c0e9840506360de413383d70aea003c174815d01ca1fa434d8ed1012d003e1bc86fb02aa100417c80fb245a0d3409e857d1da20afc0284007801e06a40058009003e00140aa804503a6050418d837905f20f5c833826710a615d48248441000e071a007c009003e153c1da81a9033e011400586f5000a055417481d306260c6c1bc830b07ae05044b2826700ea08b401a857508ba1e6c3cf80f9017e02ec072879105621f643b087e91f9e3d6c24f869f0d3a188c09781470832023a005c0090146002a004c0a30012001416b800f040e055418d8111008a006c00c81e9006202a417c836305b63ea48df88530149006600280e1001f028c0b24009800a01140aa81d303d20c4c088831b0062003c103800904c20be2004c04503a607a40078207063601bc0704005808a006c1f6802d008200140f480310a9e002401d81fb0b62009417980f10442019a004c045003600140f483ed001600a431f80db004218ac727840d009e00240fb8018809f1bec10d8050805300b402080050032011400d83ed00160fe40f480310752013c2008473005202ac3f180cd0cc218846ef82430d01013e0ae836d0f8e18841254029805a0104002801907da09cc02d80450036002c1fc81e90062153c1d48401001211cc9bb80ab0afa13340c587e308da11ac31087fb1fb222d4964809c803300b402081e907da0824018854f04aa06b42d880a6800b00a4002802d00820fb40aa80450032002c3a4842703a207cc0cb811f0c4a06741b3901d03de3d4c06c902080330fb40b28045000a198400d802902aa013c0f4844f00120264079801903c2016200cc0450032070a02cd0ef22da1a02027c3f9000a013c024800507d6198488086c501da011400d871b005200b402081550352113c02c805d00c204e449280e305ea01b40ad936511e2187a030c0450036182c993405d82aa453424085cb0d0101660e1889b11f603fa027c3eb0cc244043628045099a0fe438d802d00820fb41aa842d07ea100404c81cb038604b401881671136038c9c180f109ba070405a879a8053013c1f68045039600ec002805900ba17cc01482b880bb013c1f680450036072c01d83f9005a0104200805c8053011400d8405013217cc08d80290d4e024c33a87c9086d00a61b6804502ba03248ae8961241204dc014405987da00ec33083eb008a006c47081170d0a002415c80f30bda1b640ae868d1d56258404a404f800a00b41f680450016065c0ce8849001a07a40044005805a00140e882c903b50016002802d00820fb402781e9006201641748061026a084419a82eb06b602ac053807080c3011400d81e9005a0104027800500ba0d6c046405d80620ea4061405983d200b40208031000a25c4074404f87da0592020c3ed02aa07ac0b2801e805b07a41f681550e321d24022801b005a1a1c31086850c9601741d4800b07a600c42a780ab1f9e33b408f9079019d00b601683ed0e32002c02e83a907a601041ab8611037648c418f8355023e07a443280311c8e0842020c02d07da055438c800b07a6011400d8041023e07a402c8e83004a483c11840418aee0fb438c805d075205543a483d3008a006c882864b0d0618840558048805b0fb40aa87190e9200b41f6871900ba002c1e980450036055400681810c1a1814304850903961acc364803100b207942b9871d10ca21547e786210d06196c03d402d87da) (ReplayFast.packedGroup 5 0x24013854b000a00040df8047139a1e4442a803301aa27c402685b106aa391c5144013802a004c0068a0b1476000c2b8880d0f6609ac00f805900d611fc03f4013802600560108a3a802700040df80030026003c5044013800609ac039879b005a02d2007c01f00b500360048003008e034c0068a950042016a006c047000206fc4fd8027142a002e1da854b07be11c49c58699133e29a4434869b148605743d083bf04a20192004c4050005001600184050009001e001826b013e142a002c003004a011c135800501a600d40088045000206fc01380eb021207c424280070012116c7548257083e1e3c82292311475002606081990011001e0018027006a00040df8011008e09ac0228025021207c4060860d0c0a1024002853100e64bac00385af0d4612d403a8621027a068c22e8a32800f11e4005400380520074000c0310002006401d801b000500060f4800f008e005402a80290022000402c8013141e0b2450a4001801e011c0038001002a00a40088027001a005c01588bd007a0304017808313f500ae0038029001e00540758055099a00340188037007200fc8c1805f031e002200bca1b14262854511825313dd003e00d800f0005005601684cd000e42e400680290062056400a807500da06242d085052306014c217802b06420e1c148401580621334016815900aa42e427185d100f61d5400b8291070e0e2412480150362091403b403f89c601ec00b920b0b5217e42f68467219e385c0c28e1e80731334016800700ea0c1c050867e800f09ac003402f951a2804013888714fe00bc5588225066a26ac52481af146500be0138a01151a221c53f83df029a00d40a280e70f1e264420e904914ba0d540948a32802b17442088017002a0c940318038805717e481780c7085e0054038401d8322054a005c1e5096203ba004cf970de23e72003c047000701540108003000e01040048049010e17b40c0920a801300c42f7844d001a482c02f4007800601bc02a866f004200a40f4818902ba021c226800d0012072410e88510016001c04280610451002e19d8abe800f133401680310fc21f8c8248431016a0202001c01d099a00fc02a802100de002c0038002801700c40c791830bf2482c1b1914a800700742e884e3099a00fc0168031033605fc0bd8501000600bc861804b00a2069c03d8541084611940f286a70046083a001c4cd007e0074271819b0a0205fc2e8802d000600c400581010d4e0144015840b0846226c0f281a724fe010a015c02d00f600ac00b85fe8017007412e84e3033606040f4802900aa0084037800a803b133401f8055004201bc01481e90082))) (q (ReplayFast.packedGroup 2 0x142a5800d000206fc00183df000e267c4d080110f0e27da003c0470ade0014006800b076a1c64001860d013e001c000802306aa0d9c05c82ac800b00340018005000206fc023811100262afc1e9920310ca1e4442a840514420224019878714e9004e001800f8042003a006c0051472282c00680130e32) (q (ReplayFast.packedGroup 1 0x1c0018001037e011c54a8a09144616c419a8a770f0e2942003c0050006003400081bf008e10140138007142a27bc1e9899f236628343c38a10800f) (ReplayFast.packedGroup 0 0x600040148152800700a4001800f000a0024013854b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38711 : (runProg 6 (evenMask 217) (s38711,get4 s38711 0) p38711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h64 h76 h79 h80 h98 h103 h106 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7553,(R u1 Z3 1)⟩,⟨Z925,(R (R Z4760 u8 8) u103 103),Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5312 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R Z6028 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z3990 u8 8),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1111 24),(R Z4843 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1960,(R Z5456 u103 103),Z1960,Z1960⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6242,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4234 u79 79),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨Z3158,Z6578,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z548 76),Z4494,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),(R Z5208 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z5724,Z2435,Z2435⟩,⟨Z3413,Z6948,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7731 u64 64),(R u65 Z26 65)⟩,⟨Z967,(R (R Z4782 u8 8) u79 79),Z967,Z967⟩,⟨Z1789,(R Z5343 u20 20),Z1789,Z1789⟩,⟨Z2734,Z6080,Z2734,Z2734⟩⟩,⟨⟨Z190,(R Z4015 u8 8),Z190,Z190⟩,⟨(R u24 Z1151 24),(R Z4867 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2001,(R Z5483 u103 103),Z2001,Z2001⟩,⟨(R u60 Z2959 60),Z6360,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z392,(R Z4294 u20 20),Z392,Z392⟩,⟨Z1368,Z5125,Z1368,Z1368⟩,⟨(R u45 Z2309 45),Z5607,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3237,Z6616,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4535,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R (R Z5227 u79 79) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z5762 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7030 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R Z4801 u8 8),Z1018,Z1018⟩,⟨Z1828,(R Z5385 u20 20),Z1828,Z1828⟩,⟨Z2777,Z6120,Z2777,Z2777⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨(R Z1197 u88 88),(R (R Z5057 u20 20) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2074,Z5520,Z2074,Z2074⟩,⟨Z3016,(R Z6400 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z476,Z4365,Z476,Z476⟩,⟨Z1401,(R Z5149 u103 103),Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z5638,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3304 120),Z6676,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4603,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5249 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R Z5831 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z7207,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z4821 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2822 120),(R Z6168 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z292,Z4187,Z292,Z292⟩,⟨(R u93 Z1292 93),(R Z5078 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2181 106),Z5542,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6448 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4426,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1441,Z5182,Z1441,Z1441⟩,⟨(R u109 Z2365 109),Z5675,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z6706 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4690,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5272 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z5988,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z7513,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3689,Z7625,(R u1 Z8 1)⟩,⟨Z929,(R Z4767 u8 8),Z929,Z929⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5317 u20 20),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u120 Z2666 120),Z6038,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z173,(R Z3998 u8 8),Z173,Z173⟩,⟨Z1138,(R Z4849 u8 8),Z1138,Z1138⟩,⟨(R u98 Z1967 98),Z5463,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2893,Z6260,Z2893,Z2893⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4251 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1347,(R Z5107 u103 103),Z1347,Z1347⟩,⟨(R Z2239 u108 108),Z5588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3182 u64 64),Z6586,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4510,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),(R Z5212 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),(R Z5731 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z6954,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3763,Z7805,(R (R u65 Z34 65) u97 97)⟩,⟨Z971,(R (R Z4786 u8 8) u20 20),Z971,Z971⟩,⟨Z1811,(R Z5357 u20 20),Z1811,Z1811⟩,⟨(R u120 Z2762 120),Z6088,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4027 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1158 24),(R Z4874 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2032,Z5497,Z2032,Z2032⟩,⟨(R u106 Z2989 106),Z6372,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1380,(R Z5130 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z5612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3256,(R Z6628 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨(R u29 Z1504 29),(R Z5234 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z5777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z7084,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3854,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1025,(R (R Z4805 u8 8) u103 103),Z1025,Z1025⟩,⟨(R u44 Z1838 44),(R (R Z5392 u20 20) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2785,Z6136,Z2785,Z2785⟩⟩,⟨⟨Z277,Z4146,Z277,Z277⟩,⟨(R u24 Z1203 24),(R Z5061 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,(R Z5524 u103 103),Z2083,Z2083⟩,⟨Z3041,Z6418,Z3041,Z3041⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4378,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1407,Z5156,Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z5653,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3313 u124 124),Z6682,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z750,Z4618,Z750,Z750⟩,⟨(R u93 Z1536 93),(R Z5256 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),Z5935,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3560,Z7307,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z4827 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨(R u120 Z2867 120),Z6192,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z296,(R Z4199 u79 79),Z296,Z296⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨(R u44 Z2191 44),Z5549,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6504,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z524,Z4447,Z524,Z524⟩,⟨Z1450,(R (R Z5193 u20 20) u79 79),Z1450,Z1450⟩,⟨(R u45 Z2385 45),Z5700,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5279 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),Z6000,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3619,Z7531,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,Z7709,(R u1 Z16 1)⟩,⟨Z934,(R (R Z4771 u8 8) u79 79),Z934,Z934⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5322 u20 20),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4003 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1142 u88 88),(R Z4854 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,Z5468,Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z6274,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4262 u20 20),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,Z5114,Z1354,Z1354⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5593,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3206,Z6596,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z599 76),Z4518,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1492 93),(R Z5217 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z5745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z6966,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7840,(R u1 Z38 1)⟩,⟨Z981,(R (R Z4790 u8 8) u20 20),Z981,Z981⟩,⟨(R Z1815 u97 97),(R Z5363 u20 20),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2769,Z6096,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z4881 u8 8) u103 103),Z1167,Z1167⟩,⟨(R (R Z2055 u8 8) u56 56),Z5509,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2994 u124 124),Z6383,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4329,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1384,Z5138,Z1384,Z1384⟩,⟨(R u109 Z2319 109),Z5619,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,Z6660,Z3261,Z3261⟩⟩,⟨⟨(R Z693 u16 16),Z4566,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5238 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R Z5791 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7091,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R Z4812 u8 8),Z1035,Z1035⟩,⟨Z1850,(R Z5410 u20 20),Z1850,Z1850⟩,⟨(R Z2809 u56 56),Z6148,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z284,Z4155,Z284,Z284⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R Z5065 u79 79) u103 103),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5531,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3045,Z6430,Z3045,Z3045⟩⟩,⟨⟨(R u106 Z495 106),Z4386,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1411,Z5163,Z1411,Z1411⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5658,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3320,(R Z6688 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z819 80),(R Z4629 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1556 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5960,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3572,Z7314,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R Z4832 u8 8),Z1091,Z1091⟩,⟨(R Z1946 u34 34),Z5442,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2872 120),Z6214,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,(R Z4210 u79 79),Z300,Z300⟩,⟨Z1315,Z5092,Z1315,Z1315⟩,⟨(R u44 Z2199 44),Z5554,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6516,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z532,Z4462,Z532,Z532⟩,⟨(R Z1461 u124 124),(R (R Z5197 u20 20) u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2395 45),Z5711,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4752 u8 8) u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5286 u79 79) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,Z7537,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7722 u64 64),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R (R Z4775 u8 8) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1782,(R Z5331 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2713 113),Z6068,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4010 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1146,(R (R Z4860 u8 8) u103 103),Z1146,Z1146⟩,⟨Z1993,Z5475,Z1993,Z1993⟩,⟨Z2942,Z6288,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z384 80),(R Z4274 u20 20),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1358,Z5118,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z5599,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z6608,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4530,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5223 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),Z5755,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z7003,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R (R Z4797 u8 8) u20 20),Z985,Z985⟩,⟨Z1824,(R Z5377 u20 20),Z1824,Z1824⟩,⟨(R u120 Z2773 120),Z6108,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z255,(R Z4122 u79 79),Z255,Z255⟩,⟨Z1193,(R Z4893 u8 8),Z1193,Z1193⟩,⟨Z2069,(R Z5513 u103 103),Z2069,Z2069⟩,⟨(R u60 Z3005 60),Z6390,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4346,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z5626 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,Z6668,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z708 80),Z4586,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),(R Z5245 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z5810,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,(R Z7151 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,(R Z4816 u8 8),Z1039,Z1039⟩,⟨(R u98 Z1860 98),Z5419,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u120 Z2815 120),Z6158,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z288,Z4170,Z288,Z288⟩,⟨Z1278,(R Z5072 u79 79),Z1278,Z1278⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5536,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R Z3049 u124 124),Z6438,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4414,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u60 Z1417 60),(R Z5170 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5666,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3326,Z6696,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),Z4674,(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨(R u29 Z1566 29),(R Z5267 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z5976,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7492,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3985 u8 8) u20 20),Z141,Z141⟩,⟨(R u24 Z1099 24),(R Z4838 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1950 u34 34),Z5452,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u120 Z2880 120),Z6228,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z320,(R Z4219 u79 79),Z320,Z320⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨Z2230,(R Z5564 u103 103),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6528,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),Z4470,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1472 29),(R (R Z5202 u20 20) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2409 109),(R Z5717 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨Z921,(R Z4756 u8 8),Z921,Z921⟩,⟨(R u80 Z1648 80),(R Z5298 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2615 113),Z6020,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3671,Z7542,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,Z7555,(R u1 Z4 1)⟩,⟨Z926,(R Z4762 u8 8),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5313 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6030,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z3991 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1114,(R Z4844 u8 8),Z1114,Z1114⟩,⟨(R u98 Z1962 98),Z5458,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6244,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z329,(R Z4235 u79 79),Z329,Z329⟩,⟨Z1341,Z5104,Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z5580,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3179 u64 64),Z6580,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z554,Z4495,Z554,Z554⟩,⟨(R u93 Z1485 93),(R Z5209 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2446 44),(R Z5726 u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3417,Z6950,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7732 u64 64),(R u65 Z28 65)⟩,⟨Z968,(R (R Z4783 u8 8) u79 79),Z968,Z968⟩,⟨Z1799,(R Z5347 u20 20),Z1799,Z1799⟩,⟨Z2742,Z6082,Z2742,Z2742⟩⟩,⟨⟨Z194,(R (R Z4018 u8 8) u103 103),Z194,Z194⟩,⟨(R u24 Z1152 24),(R (R Z4868 u8 8) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2003,(R Z5486 u103 103),Z2003,Z2003⟩,⟨(R u106 Z2978 106),Z6366,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4295 u20 20),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1369,Z5126,Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z5608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,Z6620,Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4546,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5229 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R Z5763 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,Z7039,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z4802 u8 8),Z1019,Z1019⟩,⟨(R u44 Z1835 44),(R Z5388 u20 20),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2778,Z6126,Z2778,Z2778⟩⟩,⟨⟨(R Z270 u8 8),Z4138,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1198 u88 88),(R Z5058 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2075 120),Z5521,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4367,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1403,Z5151,Z1403,Z1403⟩,⟨Z2329,Z5645,Z2329,Z2329⟩,⟨(R u120 Z3305 120),Z6678,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4613,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),Z5855,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,Z7246,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1056 29),(R Z4824 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),Z5429,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,Z6178,Z2828,Z2828⟩⟩,⟨⟨Z293,(R (R Z4190 u20 20) u79 79),Z293,Z293⟩,⟨(R u93 Z1293 93),(R Z5083 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z5543 u103 103),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u60 Z3056 60),Z6498,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4427,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u76 Z1442 76),Z5185,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2382,Z5678,Z2382,Z2382⟩,⟨Z3337,(R Z6708 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4691,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5275 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),Z5994,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7629 u64 64),(R u1 Z11 1)⟩,⟨Z930,(R (R (R Z4768 u8 8) u20 20) u79 79),Z930,Z930⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5318 u20 20),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u120 Z2667 120),Z6046,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z174,(R Z3999 u8 8),Z174,Z174⟩,⟨Z1139,(R Z4850 u8 8),Z1139,Z1139⟩,⟨(R u98 Z1968 98),Z5464,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2907 49),Z6262,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4254 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1348,Z5109,Z1348,Z1348⟩,⟨(R Z2240 u108 108),Z5589,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,Z6588,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z594 76),Z4513,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1489 93),(R Z5213 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2477 80),Z5738,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3424,Z6956,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z7806,Z35⟩,⟨Z972,(R (R Z4787 u8 8) u20 20),Z972,Z972⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5358 u20 20),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u120 Z2763 120),Z6090,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4029 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R Z4875 u8 8),Z1160,Z1160⟩,⟨Z2035,Z5501,Z2035,Z2035⟩,⟨Z2990,Z6378,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5132,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z5615,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z6654,Z3258,Z3258⟩⟩,⟨⟨Z688,(R Z4557 u103 103),Z688,Z688⟩,⟨(R u29 Z1505 29),(R Z5235 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z5781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z7086,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3860,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1029,(R Z4807 u8 8),Z1029,Z1029⟩,⟨(R u98 Z1845 98),(R Z5403 u20 20),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2787,Z6138,Z2787,Z2787⟩⟩,⟨⟨Z281,Z4147,Z281,Z281⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z5062 u79 79),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2107 u42 42),Z5526,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,Z6420,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z486 76),Z4381,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1408,(R Z5157 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z5654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,Z6683,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4619,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1553,(R Z5257 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z5954,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,Z7309,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z4828 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,(R Z5435 u103 103),Z1934,Z1934⟩,⟨(R u120 Z2868 120),Z6200,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z297,(R Z4202 u79 79),Z297,Z297⟩,⟨Z1309,Z5089,Z1309,Z1309⟩,⟨(R u44 Z2193 44),Z5550,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6510,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z525,Z4449,Z525,Z525⟩,⟨(R u76 Z1451 76),(R (R Z5194 u20 20) u79 79),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,Z6798,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5280 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),Z6006,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7710,(R u1 Z18 1)⟩,⟨Z936,(R (R Z4772 u8 8) u79 79),Z936,Z936⟩,⟨Z1765,(R Z5325 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2688 49),Z6058,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z179,(R Z4006 u8 8),Z179,Z179⟩,⟨(R Z1143 u88 88),(R Z4857 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,Z5471,Z1984,Z1984⟩,⟨(R u113 Z2933 113),Z6278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,(R Z4265 u20 20),Z380,Z380⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5596,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3207,(R Z6598 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4519,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5220 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z5746,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,(R Z6970 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7844,(R u1 Z40 1)⟩,⟨Z982,(R (R (R Z4791 u8 8) u20 20) u103 103),Z982,Z982⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5368 u20 20),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2770,(R Z6098 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),(R Z4043 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R (R Z4882 u8 8) u103 103),Z1174,Z1174⟩,⟨(R (R Z2056 u8 8) u56 56),Z5510,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2999,Z6384,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z421 1),Z4330,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1385,Z5139,Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z5620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z6662,Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),Z4567,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,Z7093,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z4813 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1854,(R Z5411 u20 20),Z1854,Z1854⟩,⟨(R Z2810 u56 56),Z6150,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z285,(R Z4159 u103 103),Z285,Z285⟩,⟨Z1254,(R Z5067 u79 79),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5532,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3046 u124 124),Z6432,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4390 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1412,Z5164,Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z5661,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,Z6690,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4631 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5262 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z5966,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,Z7318,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3979 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R Z4833 u8 8),Z1095,Z1095⟩,⟨(R Z1947 u34 34),Z5443,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u120 Z2874 120),Z6216,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z315,(R Z4211 u79 79),Z315,Z315⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨Z2205,Z5557,Z2205,Z2205⟩,⟨(R (R u60 Z3074 60) u64 64),Z6520,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z533 u12 12),Z4463,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5198 u20 20) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2396 45),Z5712,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨(R Z906 u20 20),(R Z4753 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5287 u79 79) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2612 113),Z6014,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R Z7538 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7725,(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R (R (R Z4776 u8 8) u79 79) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1783,(R (R Z5332 u20 20) u103 103),Z1783,Z1783⟩,⟨(R u113 Z2719 113),Z6070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4011 u8 8),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1147 u88 88),(R Z4862 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z5476,Z1996,Z1996⟩,⟨Z2946,(R Z6292 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z386,(R Z4278 u20 20),Z386,Z386⟩,⟨Z1359,(R Z5119 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R Z5600 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3233 u64 64),Z6610,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4531,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1497 93),(R Z5224 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),Z5756,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,(R Z7008 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4798 u8 8) u20 20),Z986,Z986⟩,⟨Z1825,(R Z5380 u20 20),Z1825,Z1825⟩,⟨(R u120 Z2774 120),Z6114,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z256,(R Z4123 u79 79),Z256,Z256⟩,⟨Z1194,(R Z4896 u8 8),Z1194,Z1194⟩,⟨(R u120 Z2070 120),Z5515,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3006 60),Z6392,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z455,Z4349,Z455,Z455⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z5627 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3298 120),(R Z6670 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 Z712 80),Z4587,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1529 93),(R Z5246 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z5816,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R Z4817 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1869 u108 108),Z5420,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2817 120),Z6162,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z289,Z4171,Z289,Z289⟩,⟨(R u93 Z1281 93),(R Z5074 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5537,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R Z3050 u124 124),Z6440,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4418,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u60 Z1420 60),(R Z5171 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5667,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3327,(R Z6698 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z830,Z4675,Z830,Z830⟩,⟨(R u29 Z1567 29),(R Z5268 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z5978,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,Z7493,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z3986 u8 8) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1105,(R Z4839 u8 8),Z1105,Z1105⟩,⟨(R u98 Z1951 98),Z5453,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u120 Z2883 120),(R Z6230 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4223 u79 79) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1328,Z5100,Z1328,Z1328⟩,⟨Z2231,Z5572,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6532 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),Z4490,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),(R (R Z5203 u20 20) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2411 109),Z5719,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨Z922,(R Z4757 u8 8),Z922,Z922⟩,⟨(R u80 Z1651 80),(R Z5301 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2616 113),Z6022,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3672,Z7543,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7559,(R u1 Z5 1)⟩,⟨Z927,(R Z4763 u8 8),Z927,Z927⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5314 u20 20),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u120 Z2660 120),Z6034,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z3994 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1120,(R Z4847 u8 8),Z1120,Z1120⟩,⟨(R u98 Z1963 98),Z5459,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6252,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z332,(R Z4246 u79 79),Z332,Z332⟩,⟨Z1342,Z5105,Z1342,Z1342⟩,⟨(R Z2237 u108 108),Z5586,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3180 u64 64),Z6582,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z558,Z4506,Z558,Z558⟩,⟨(R u93 Z1486 93),(R Z5210 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5727 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3418,Z6951,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7770,(R u65 Z29 65)⟩,⟨Z969,(R (R Z4784 u8 8) u20 20),Z969,Z969⟩,⟨Z1800,(R Z5353 u20 20),Z1800,Z1800⟩,⟨Z2754,Z6084,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4019 u8 8) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R Z4870 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,(R Z5487 u103 103),Z2030,Z2030⟩,⟨Z2979,Z6368,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z397 80),(R Z4306 u20 20),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z5609 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3244,Z6624,Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4547,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5230 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z5766 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7054,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3825,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,(R Z4803 u8 8),Z1023,Z1023⟩,⟨(R u44 Z1836 44),(R Z5389 u20 20),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2779,Z6128,Z2779,Z2779⟩⟩,⟨⟨Z275,Z4142,Z275,Z275⟩,⟨(R Z1199 u88 88),(R Z5059 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2076 120),Z5522,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3037,Z6414,Z3037,Z3037⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4369,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1404,Z5152,Z1404,Z1404⟩,⟨(R u45 Z2331 45),Z5646,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,Z6680,Z3306,Z3306⟩⟩,⟨⟨(R Z747 u16 16),Z4614,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5252 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z5856,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,Z7285,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R Z4825 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z5432,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z6180,Z2831,Z2831⟩⟩,⟨⟨Z294,(R Z4194 u79 79),Z294,Z294⟩,⟨(R u93 Z1299 93),(R Z5086 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5545,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6500,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4434,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u76 Z1445 76),Z5186,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2383 45),(R Z5682 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z6712 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4702,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5276 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),Z5996,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3616,Z7517,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7631 u64 64),(R u1 Z12 1)⟩,⟨Z932,(R (R Z4769 u8 8) u79 79),Z932,Z932⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5319 u20 20) u103 103),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u120 Z2673 120),Z6048,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4001 u8 8),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1140,(R (R Z4851 u8 8) u103 103),Z1140,Z1140⟩,⟨(R u98 Z1969 98),(R Z5465 u103 103),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2921 113),Z6270,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4255 u20 20),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨Z2241,(R Z5590 u103 103),Z2241,Z2241⟩,⟨Z3195,Z6592,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4514,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2481 80),Z5741,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3427,(R Z6958 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7810,(R u1 Z36 1)⟩,⟨Z979,(R (R Z4788 u8 8) u20 20),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5361 u20 20),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u120 Z2764 120),Z6092,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4030 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z4877 u8 8) u103 103),Z1161,Z1161⟩,⟨Z2041,Z5502,Z2041,Z2041⟩,⟨(R u106 Z2991 106),Z6380,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4319,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z5133,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z5616,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z6656,Z3259,Z3259⟩⟩,⟨⟨Z689,(R Z4558 u103 103),Z689,Z689⟩,⟨(R u29 Z1506 29),(R Z5236 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z5788,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7087,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1030,(R Z4808 u8 8),Z1030,Z1030⟩,⟨(R u98 Z1847 98),(R Z5406 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2805,Z6140,Z2805,Z2805⟩⟩,⟨⟨Z282,Z4151,Z282,Z282⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5063 u79 79),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5527,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3043,Z6426,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z488 76),Z4382,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1409,Z5159,Z1409,Z1409⟩,⟨(R u45 Z2338 45),(R Z5655 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,Z6684,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4626 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5258 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z5956,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R Z4829 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨(R u120 Z2869 120),Z6210,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z298,(R Z4206 u79 79),Z298,Z298⟩,⟨Z1310,Z5090,Z1310,Z1310⟩,⟨(R u44 Z2197 44),(R Z5551 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3067 60),Z6512,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z528,Z4450,Z528,Z528⟩,⟨(R u76 Z1453 76),(R (R Z5195 u20 20) u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2393 45),Z5708,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,Z6801,Z3353,Z3353⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨Z1606,(R Z5283 u79 79),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z6008,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3642,Z7535,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,Z7720,(R u65 Z19 65)⟩,⟨Z953,(R (R Z4773 u8 8) u79 79),Z953,Z953⟩,⟨Z1770,(R Z5328 u20 20),Z1770,Z1770⟩,⟨(R u49 Z2693 49),Z6060,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4007 u8 8),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1144 u88 88),(R Z4858 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z5472,Z1987,Z1987⟩,⟨(R u113 Z2934 113),Z6280,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4266 u20 20),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5597,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3208,(R Z6600 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4521 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5221 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z5752,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,Z6987,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z7846,(R u1 Z41 1)⟩,⟨Z983,(R (R Z4793 u8 8) u20 20),Z983,Z983⟩,⟨Z1818,(R (R Z5374 u20 20) u103 103),Z1818,Z1818⟩,⟨(R u120 Z2771 120),(R Z6100 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z244,(R Z4046 u8 8),Z244,Z244⟩,⟨Z1187,(R Z4889 u8 8),Z1187,Z1187⟩,⟨Z2067,Z5511,Z2067,Z2067⟩,⟨(R u60 Z3000 60),Z6386,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5140 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z5623,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3292 120),Z6664,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4571,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5241 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5805,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3503,(R Z7106 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R Z4814 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1856 98),(R Z5417 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2811 u56 56),Z6154,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z286,Z4166,Z286,Z286⟩,⟨(R u29 Z1255 29),(R Z5068 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5533,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3047 u124 124),Z6434,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4402,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1413,(R Z5166 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2358 109),Z5662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3323,Z6692,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4643 u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5263 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5968,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3575,Z7351,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3982 u8 8) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1096 24),(R Z4836 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1948,(R Z5446 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2877 120),Z6220,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z317,(R Z4215 u79 79),Z317,Z317⟩,⟨Z1322,(R Z5094 u103 103),Z1322,Z1322⟩,⟨Z2209,(R Z5560 u103 103),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6522,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z534 u12 12),Z4466,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5199 u20 20) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2397 45),Z5715,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨(R Z907 u20 20),(R Z4754 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1642 80),(R (R Z5290 u79 79) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2613 113),Z6016,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,Z7540,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7726 u64 64),(R u65 Z24 65)⟩,⟨(R Z960 u20 20),(R (R Z4778 u8 8) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1787,(R Z5334 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2720 113),Z6072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z186,(R Z4013 u8 8),Z186,Z186⟩,⟨Z1148,(R Z4863 u8 8),Z1148,Z1148⟩,⟨Z1998,Z5479,Z1998,Z1998⟩,⟨(R u60 Z2947 60),Z6350,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4282 u20 20) u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1360,Z5121,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z5603,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),Z6612,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,Z4533,Z618,Z618⟩,⟨(R u93 Z1498 93),(R Z5225 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),Z5759,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3463,(R Z7026 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R Z4799 u8 8),Z988,Z988⟩,⟨(R u44 Z1826 44),(R Z5381 u20 20),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2775 120),Z6116,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z264,(R Z4126 u20 20),Z264,Z264⟩,⟨(R Z1195 u88 88),(R Z4897 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2072 120),Z5516,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3009 60),Z6394,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z459,Z4351,Z459,Z459⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R Z5630 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3299 120),(R Z6672 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z722,Z4598,Z722,Z722⟩,⟨(R u93 Z1530 93),(R Z5247 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R Z5823 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R Z7169 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),Z5421,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2818 120),Z6164,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z290,Z4182,Z290,Z290⟩,⟨(R u93 Z1286 93),(R Z5075 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5540,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3051,Z6442,Z3051,Z3051⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4422,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u60 Z1426 60),Z5178,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),Z5670,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z6700 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4686,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5269 u79 79) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),Z5980,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3596,Z7497,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3987 u8 8) u20 20),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1107 24),(R Z4840 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1956 98),Z5454,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u120 Z2887 120),(R Z6232 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4230 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,Z5101,Z1329,Z1329⟩,⟨Z2232,Z5575,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6570,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4491,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),(R (R Z5206 u20 20) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z5720,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,Z6903,Z3385,Z3385⟩⟩,⟨⟨Z923,(R Z4758 u8 8),Z923,Z923⟩,⟨(R Z1654 u88 88),(R Z5305 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),Z6024,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,Z7544,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R Z7565 u64 64),(R u1 Z7 1)⟩,⟨Z928,(R Z4766 u8 8),Z928,Z928⟩,⟨(R u98 Z1751 98),(R Z5315 u20 20),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u120 Z2661 120),Z6036,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z3995 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1127,(R Z4848 u8 8),Z1127,Z1127⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6258,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4250 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1344,Z5106,Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z5587,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3181 u64 64),Z6584,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4507,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1487 93),(R Z5211 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),(R Z5730 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3420,Z6953,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7789,(R u65 Z31 65)⟩,⟨Z970,(R (R Z4785 u8 8) u20 20),Z970,Z970⟩,⟨Z1801,(R (R Z5355 u20 20) u103 103),Z1801,Z1801⟩,⟨(R Z2757 u56 56),Z6086,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4026 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1155 24),(R Z4871 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2031,Z5494,Z2031,Z2031⟩,⟨(R u106 Z2982 106),Z6370,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4310 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1376,Z5129,Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z5611,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3245,(R Z6626 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4550,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5233 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R Z5767 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7082,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,(R Z4804 u8 8),Z1024,Z1024⟩,⟨Z1837,(R (R Z5391 u20 20) u103 103),Z1837,Z1837⟩,⟨Z2780,Z6134,Z2780,Z2780⟩⟩,⟨⟨Z276,Z4143,Z276,Z276⟩,⟨Z1200,(R Z5060 u79 79),Z1200,Z1200⟩,⟨(R Z2078 u103 103),Z5523,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3038,Z6416,Z3038,Z3038⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4377,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1406,Z5155,Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z5652,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3310 120),Z6681,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4615,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5253 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5868,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3555,(R Z7291 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R Z4826 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5433,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2839 u103 103),Z6184,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z295,(R Z4198 u79 79),Z295,Z295⟩,⟨Z1304,(R Z5087 u20 20),Z1304,Z1304⟩,⟨Z2189,Z5546,Z2189,Z2189⟩,⟨(R u60 Z3061 60),Z6502,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨(R u76 Z1447 76),Z5192,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2384 45),Z5693,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3341,(R Z6730 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4703,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z5998,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3618,Z7520,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3699,Z7706,(R u1 Z13 1)⟩,⟨Z933,(R (R Z4770 u8 8) u79 79),Z933,Z933⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5321 u20 20),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R Z2678 u124 124),Z6050,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4002 u8 8),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1141,(R Z4853 u8 8),Z1141,Z1141⟩,⟨Z1974,Z5467,Z1974,Z1974⟩,⟨(R u113 Z2927 113),Z6272,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4258 u20 20),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1353,Z5113,Z1353,Z1353⟩,⟨(R u44 Z2247 44),Z5592,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3205,Z6594,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4517,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1491 93),(R Z5216 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u108 108),Z5742,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7835,(R u1 Z37 1)⟩,⟨Z980,(R (R Z4789 u8 8) u20 20),Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5362 u20 20),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2768,Z6094,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),(R Z4031 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R (R Z4878 u8 8) u103 103),Z1165,Z1165⟩,⟨(R (R Z2053 u8 8) u56 56),Z5508,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u106 Z2992 106),Z6382,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4325,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,Z5136,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R Z5617 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z6658,Z3260,Z3260⟩⟩,⟨⟨(R Z692 u16 16),(R Z4559 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5237 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),(R Z5790 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z4811 u8 8),Z1031,Z1031⟩,⟨(R u98 Z1848 98),(R Z5407 u20 20),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2807,Z6146,Z2807,Z2807⟩⟩,⟨⟨Z283,Z4154,Z283,Z283⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5064 u79 79),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5530,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3044,Z6428,Z3044,Z3044⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4385,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z5657,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,(R Z6686 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4627 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5259 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z5958,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z7312,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1088 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1945 u34 34),Z5441,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u120 Z2871 120),Z6212,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z299,(R Z4207 u79 79),Z299,Z299⟩,⟨Z1311,Z5091,Z1311,Z1311⟩,⟨(R u44 Z2198 44),Z5553,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6514,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨(R u76 Z1456 76),(R (R Z5196 u20 20) u79 79),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2394 45),(R Z5709 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4751 u8 8) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u24 Z1611 24),(R Z5284 u79 79),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2604 113),Z6010,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,Z7536,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7721,(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R (R Z4774 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1772,(R Z5330 u20 20),Z1772,Z1772⟩,⟨(R u113 Z2708 113),Z6066,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4009 u8 8),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1145 u88 88),(R Z4859 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,(R Z5473 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2939 113),Z6286,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z383,(R Z4270 u20 20),Z383,Z383⟩,⟨Z1357,Z5117,Z1357,Z1357⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z5598,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨Z3209,Z6606,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z605 76),(R Z4523 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1495 93),(R Z5222 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),(R Z5753 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,(R Z6991 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7848 u64 64),(R u1 Z43 1)⟩,⟨Z984,(R (R Z4794 u8 8) u20 20),Z984,Z984⟩,⟨(R u44 Z1823 44),(R Z5376 u20 20),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2772 120),Z6106,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z247,(R Z4047 u8 8),Z247,Z247⟩,⟨Z1192,(R Z4892 u8 8),Z1192,Z1192⟩,⟨(R u120 Z2068 120),Z5512,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3004 60),Z6388,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4338 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,Z5142,Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z5624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z6666,Z3293,Z3293⟩⟩,⟨⟨Z696,Z4583,Z696,Z696⟩,⟨(R u93 Z1527 93),(R Z5242 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z5809,Z2522,Z2522⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R Z4815 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z1857 98),Z5418,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2812 u56 56),Z6156,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,⟨(R u29 Z1266 29),(R Z5071 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2128 109),(R Z5534 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3048 u124 124),Z6436,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4403,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1414,(R Z5167 u103 103),Z1414,Z1414⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5664 u103 103),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3325,Z6694,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4647 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5266 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z5974,Z2575,Z2575⟩,⟨Z3589,Z7390,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3983 u8 8) u79 79),Z139,Z139⟩,⟨(R u24 Z1098 24),(R Z4837 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1949 u34 34),Z5449,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2878 120),Z6224,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z318,(R Z4218 u79 79),Z318,Z318⟩,⟨Z1323,Z5096,Z1323,Z1323⟩,⟨Z2229,(R Z5561 u103 103),Z2229,Z2229⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6524,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4467,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),Z5716,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨Z920,(R Z4755 u8 8),Z920,Z920⟩,⟨(R u80 Z1644 80),(R (R Z5291 u79 79) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2614 113),Z6018,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3668,Z7541,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7730,(R u65 Z25 65)⟩,⟨Z962,(R (R Z4779 u8 8) u79 79),Z962,Z962⟩,⟨Z1788,(R Z5335 u20 20),Z1788,Z1788⟩,⟨Z2731,Z6078,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z187 76),(R Z4014 u8 8),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1149 24),(R Z4866 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1999,(R Z5482 u103 103),Z1999,Z1999⟩,⟨(R u60 Z2957 60),Z6352,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4293 u20 20),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1363,Z5122,Z1363,Z1363⟩,⟨(R u45 Z2305 45),Z5606,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),Z6614,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4534,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5226 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z5760,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3818,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1017,(R Z4800 u8 8),Z1017,Z1017⟩,⟨(R u44 Z1827 44),(R Z5384 u20 20),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2776 120),Z6118,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z265,Z4130,Z265,Z265⟩,⟨(R Z1196 u88 88),(R Z4903 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2073 120),Z5519,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3015,(R Z6398 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z465,Z4362,Z465,Z465⟩,⟨Z1400,Z5148,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R Z5631 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,Z6674,Z3300,Z3300⟩⟩,⟨⟨Z741,Z4602,Z741,Z741⟩,⟨(R u93 Z1531 93),(R Z5248 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R Z5830 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,Z7206,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R Z4820 u8 8),Z1042,Z1042⟩,⟨Z1894,(R Z5423 u103 103),Z1894,Z1894⟩,⟨(R u120 Z2820 120),(R Z6166 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z291,Z4186,Z291,Z291⟩,⟨(R u93 Z1287 93),(R Z5076 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5541,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u60 Z3054 60),Z6444,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z502,Z4425,Z502,Z502⟩,⟨Z1440,Z5181,Z1440,Z1440⟩,⟨(R u109 Z2364 109),Z5671,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,Z6704,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5271 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),Z5986,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z3989 u8 8),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1108 24),(R (R Z4841 u8 8) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1957 98),Z5455,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6238,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4231 u79 79),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1330,Z5102,Z1330,Z1330⟩,⟨Z2233,Z5576,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6572,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4493,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1483 29),(R (R Z5207 u20 20) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5723,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3412,Z6921,Z3412,Z3412⟩⟩,⟨⟨Z924,(R Z4759 u8 8),Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R Z6026 u64 64),Z2626,Z2626⟩,⟨Z3679,(R Z7545 u64 64),Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38711 ok38711)
