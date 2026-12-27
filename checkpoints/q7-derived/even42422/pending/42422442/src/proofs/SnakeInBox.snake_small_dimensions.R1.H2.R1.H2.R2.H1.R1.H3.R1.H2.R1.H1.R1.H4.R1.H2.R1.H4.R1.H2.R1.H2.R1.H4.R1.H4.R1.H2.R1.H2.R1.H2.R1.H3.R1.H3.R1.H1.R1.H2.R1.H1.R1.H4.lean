import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 882783598196326414) (lf 57349)) (node (lf 828746454143238280) (lf 5756068777307456864272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7084360459103108497438) (lf 1564851) (lf 1564851)) (node (lf 548899) (lf 738675560435449868) (lf 548899) (lf 548899))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 1153035863883120662) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 98965710602256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 720923) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 954848888547205148) (lf 135256305746036) (lf 10671497359)) (node (lf 7449468967) (lf 6715398552731947221016) (lf 7449468967) (lf 7449468967)) (node (lf 15101206729) (lf 7084369475098456277038) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386258998) (lf 1130537660042870852) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117110136348821) (lf 963865988708352046) (lf 1062957271447437380) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 9371720694350722990108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 1153011673687425032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3375445) (lf 90169885884436) (lf 1335443)) (node (lf 846763051944411276) (lf 6420169578360718196752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 7822284265248361283614) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 10403037198) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803498022609028) (lf 819744752043212816) (lf 135250937036836) (lf 900803498022609028)) (node (lf 57728185999399) (lf 109960827043856) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646727) (lf 1144037459110920232) (lf 1646727) (lf 1646727)) (node (lf 8523735087) (lf 828752501791981604) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 954852741804097566) (lf 1044925280483475492) (lf 5435957263)) (node (lf 385069) (lf 9371765728147973521432) (lf 385069) (lf 385069)) (node (lf 64327135158293) (lf 9371846805035894243374) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001717) (lf 138004279394392) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371463) (lf 1144013272338382900) (lf 1062977062656868440) (lf 47830836371463)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 117661166649416) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 1153029265873731592) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 6789149498030877360148) (lf 13221568645)) (node (lf 999903581552459926) (lf 8264852992934283558928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9371909846634584522782) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 828747553519894548) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888517) (lf 711652308504789016) (lf 130854232637496) (lf 24740957888517)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 11745468587) (lf 11745468587)) (node (lf 12101460473106039078920) (lf 100067101294636) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 893033) (lf 1130511269750145062) (lf 893033) (lf 893033))) (node (node (lf 3422740499) (lf 1335336) (lf 8707745999584586399782) (lf 3422740499)) (node (lf 532497) (lf 711654505716105244) (lf 532497) (lf 532497)) (node (lf 1098995421161226388) (lf 7896071253637961613364) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 140753998405750) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 12885426211) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 1130480481410842632) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 114358605185036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 101165136543766) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 7379472327789397770256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 1008901980485435432) (lf 17114325167) (lf 17114325167)) (node (lf 1892519) (lf 137998776336406) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 954852741401444376) (lf 17181573200) (lf 1171471)) (node (lf 130303739125901) (lf 810731499300388888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712331) (lf 116559775957036) (lf 1712331) (lf 1712331)) (node (lf 7852433461) (lf 1130517868027969592) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 11543273516) (lf 1153029269094957112) (lf 46731190509573)) (node (lf 64325255864357) (lf 864776894657396764) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 9371909858729212428340) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099734106302) (lf 90169080578056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48932092846103) (lf 14362632278) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719513) (lf 1144001175226744862) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457315920) (lf 936833943771676680) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309875) (lf 1153049057351761932) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 9076734911060837531662) (lf 286739)) (node (lf 253979) (lf 6420151563962208682000) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 7896017198347805163550) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 882790748511567884) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3441023) (lf 1153049058022850582) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 7084369458605781860368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 954873077803057192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893029) (lf 16846225512) (lf 893029) (lf 893029))) (node (node (lf 11745222795) (lf 89620801191966) (lf 747687704002871332) (lf 11745222795)) (node (lf 131403384971407) (lf 7822203197156533583896) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329702032) (lf 7896026214343152943150) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 114359611883600) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 1153051260133146692) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7379481341585722294300) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 8265042170506912530496) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 114359142055956) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 7379400270195359711248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499757) (lf 7822320294045380313118) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 1130504671069667342) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 9663963152) (lf 114360350015526) (lf 2885804043)) (node (lf 7046766629) (lf 117657408552976) (lf 7046766629) (lf 7046766629)) (node (lf 126458200129670) (lf 7379481350381815316524) (lf 126458200129670) (lf 126458200129670)) (node (lf 17114718439) (lf 90170356072484) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 1144003926154002462) (lf 1153049058962374692) (lf 5435957257)) (node (lf 4362461201) (lf 7896071238244798824472) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 139649654702126) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 138005084799064) (lf 17249001657) (lf 17249001657))) (node (node (lf 87421443301523) (lf 900819985864613942) (lf 140753326932056) (lf 87421443301523)) (node (lf 101717107859607) (lf 8264961085922410414108) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 8265096218100487585864) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 1153035862943596552) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7674674278363839266836) (lf 11074183301)) (node (lf 319523) (lf 810727101253877776) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 864785690750451752) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 85222083985428) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 783715955561054232) (lf 114362363281476) (lf 95117487743115)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 9371765739143089799212) (lf 13490495625) (lf 13490495625)) (node (lf 7986896979) (lf 1044926383417786406) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161191059) (lf 123156241842216) (lf 8707800042780114944038) (lf 14161191059)) (node (lf 12282405043) (lf 6715326497336932417564) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587159) (lf 7822320306140008218676) (lf 48934106587159) (lf 48934106587159)) (node (lf 208914994790460) (lf 78074452492296) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6715326495144419672198) (lf 954868685058244672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 9371900838335818137628) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101321375) (lf 698140414741495816) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 17181016076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3162487) (lf 127553416003606) (lf 11208351879)) (node (lf 125906229436549) (lf 9371720687753653223440) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 900818886352863272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257865) (lf 140747891458070) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750411) (lf 1143997876692082712) (lf 16375513176) (lf 25840603750411)) (node (lf 130304812884109) (lf 1008889885857480728) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712271) (lf 7896161321232462676012) (lf 1712271) (lf 1712271)) (node (lf 16443547861) (lf 1130537659237564472) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190675) (lf 963864884029186092) (lf 1153035866164822072) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 963856087935942684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106505241) (lf 7896071254737473241142) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067233) (lf 114358336749576) (lf 17249067233) (lf 17249067233))) (node (node (lf 48932092846089) (lf 17046683683) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526453) (lf 7822194193255813709854) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942032) (lf 1044920334828765192) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 114358739402766) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1107963581578280974) (lf 1138821)) (node (lf 1269899) (lf 7379382255796850196496) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 7379517371482252951582) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 734172510832263184) (lf 101166076067876) (lf 110510650499205)) (node (lf 2751782949) (lf 7896026197850478526480) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 14227767336) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307833233580) (lf 16846274670) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745353871) (lf 810737553727979550) (lf 1153012775078117412) (lf 11745353871)) (node (lf 1071961176664260774) (lf 7084360455804573614104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 7822284274044454305838) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 1130533262801600592) (lf 17114783927) (lf 17114783927))) (node (node (lf 17044108140563) (lf 12080930868) (lf 1062963868517204048) (lf 17044108140563)) (node (lf 65424767508519) (lf 8264925057125391384604) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 7674674271766769500168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 134150351650836) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 711647908646338576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 116558836432926) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 954852740864573456) (lf 130853024677926) (lf 13624254603)) (node (lf 3825541129) (lf 9371900831738748370960) (lf 3825541129) (lf 3825541129)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696983726) (lf 1130533259848810532) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724123619464) (lf 95660598951971) (lf 7231952430489609371686) (lf 79724123619464)) (node (lf 3020234769) (lf 7822320290746845429784) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319301) (lf 8265105211006091182126) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443580601) (lf 1071984265065775208) (lf 16443580601) (lf 16443580601))) (node (node (lf 100615985504407) (lf 954863182198366262) (lf 8781713156148537688168) (lf 100615985504407)) (node (lf 105015642742935) (lf 7896071240443822080028) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 117661971955796) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 8707908112678497615880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3228003) (lf 9002947938064399990804) (lf 1105927)) (node (lf 1368227) (lf 9664004112) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 963864884028997672) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 1071941933398343700) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 819738699561877528) (lf 134153572876356) (lf 95118293082253)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 7896071249239915102252) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880275) (lf 1071947981182058534) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 810742494416699427) (lf 1062940778773020710) (lf 1220629)) (node (lf 16308953267) (lf 7822131141761518780444) (lf 16308953267) (lf 16308953267)) (node (lf 12617996333166656897046) (lf 116560312827956) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2089087) (lf 8707529810309797806088) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551489900678) (lf 1144019866924638272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 783713199668396062) (lf 35737953542169) (lf 35737953542169)) (node (lf 2089183) (lf 738675560167014408) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 7674728317161321299980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3449251) (lf 17181098006) (lf 1368199)) (node (lf 1026919682161262724) (lf 7379481334988652527632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 1008905279020367912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 11141341222) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961448981879698046982) (lf 783715955829489692) (lf 130857453863016) (lf 9961448981879698046982)) (node (lf 1062952877763674252) (lf 6715389545532692463640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1826959) (lf 9371954890327439704108) (lf 1826959) (lf 1826959)) (node (lf 2023543) (lf 107762542116932) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 819750800632234030) (lf 1153051259327840312) (lf 86321931657349)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287234073) (lf 7822320307239519846454) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304291655872) (lf 130851011411976) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330573028832560988168) (lf 963886874261880899) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 7084333437505344225310) (lf 516157) (lf 516157)) (node (lf 140752589668560) (lf 1130537656016338952) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277113) (lf 17181032462) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 6124994653782087483412) (lf 1204359)) (node (lf 10478164998020038606860) (lf 9371630615761105649680) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1089999768121016482) (lf 1071941932861472780) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7379382255801213173892) (lf 774708755769425936) (lf 127554355527716) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 105562780467216) (lf 3825541159) (lf 3825541159)) (node (lf 125357748953220) (lf 1008922871206674472) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906668716) (lf 2097179) (lf 15906668716) (lf 15906668716))) (node (node (lf 1140973581) (lf 864777994370547742) (lf 882795692824231972) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 109962840309806) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 1130537660848177232) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650327059) (lf 963869287243235380) (lf 1153049061915164752) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 7822230220953321111580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 9371900858127027437632) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 7674728314962298044424) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 7084261372214724771856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864795044384964764) (lf 7896161313535881281566) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676933) (lf 10403086356) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 1144003925214478352) (lf 114361557975096) (lf 1155085)) (node (lf 1400875) (lf 6346382606463792283672) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 7822230229749414133804) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944145) (lf 140748495478820) (lf 7449944145) (lf 7449944145))) (node (node (lf 114358941237384) (lf 98960543219752) (lf 9002839861568947552294) (lf 114358941237384)) (node (lf 368657) (lf 139648178307096) (lf 368657) (lf 368657)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 1130537662727225452) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 118209782161559) (lf 1008906378532118582) (lf 1153055660864077932) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 7896107269240841109532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 139652339056726) (lf 8523620447) (lf 8523620447)) (node (lf 3522845) (lf 1153055654153191432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 9003056024455457079316) (lf 1543626759)) (node (lf 29140078370853) (lf 6420241635954756255760) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 864786790262095912) (lf 12819292335) (lf 12819292335)) (node (lf 1958119) (lf 747682760361295894) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 900803493190197272) (lf 127557308317776) (lf 774698310208405636)) (node (lf 7315234829) (lf 7895918115857467949080) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 7822320301741961707564) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 140748629696550) (lf 7852679253) (lf 7852679253))) (node (node (lf 29139004497941) (lf 864785697394393132) (lf 1153051258119880742) (lf 29139004497941)) (node (lf 31339638579237) (lf 774704900767809564) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 7896161325630509187124) (lf 14430134423) (lf 14430134423)) (node (lf 1720444884026638398) (lf 7674521149379438624776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 31337759301653) (lf 1144024267454660680) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710483300376) (lf 10603528222) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12986944728738600517712) (lf 828747552714588168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1044912086343942156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 828744800714293270) (lf 40134926016521)) (node (lf 30239724199943) (lf 9371729694952907980816) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441906360) (lf 12214255656) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040960235) (lf 13154607172) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 864776894858919964) (lf 135255768875116) (lf 87420906365063)) (node (lf 3154468903) (lf 7895981166252251250712) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 98967723868206) (lf 6510223433) (lf 6510223433)) (node (lf 69826975162455) (lf 1130533261996294212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108257235077) (lf 900815593925050414) (lf 8560226106682844512324) (lf 117108257235077)) (node (lf 134702859460757) (lf 94568469331996) (lf 134702859460757) (lf 134702859460757)) (node (lf 778333) (lf 123157516910646) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 1008923970718318659) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 7895990176750040891422) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 698136016963354636) (lf 942183) (lf 942183)) (node (lf 3522875) (lf 747675609374965774) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 936826793724870670) (lf 548869)) (node (lf 101165338640520) (lf 5829855753602429288464) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564843) (lf 7379508364282998194206) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1130493675819008012) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 1062931982679998486) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 7822230214356251344912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 1008911876090232872) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 1269848) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 963859940924637212) (lf 17181868148) (lf 11745239183)) (node (lf 7449468943) (lf 7084333434206809341976) (lf 7449468943) (lf 7449468943)) (node (lf 14027399313) (lf 7379517380278345973806) (lf 14027399313) (lf 14027399313)) (node (lf 13798700558169410289718) (lf 1107993270875504708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641530511650192507012) (lf 963865983540813870) (lf 140750642413636) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 6641611578635998052380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 109964048269376) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 6789149491433807593480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 729663413244969092) (lf 3424597) (lf 91269397528596) (lf 729663413244969092)) (node (lf 990878240020267148) (lf 6641530507245635469328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 738675560569667598) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 819734301515366416) (lf 17181212708) (lf 1138699)) (node (lf 57727112241161) (lf 7822320286348798918672) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052487) (lf 6641611587432091074604) (lf 14430052487) (lf 14430052487)) (node (lf 17114718443) (lf 1130504672546062372) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 954849988058832926) (lf 1062939679261392932) (lf 1140957193)) (node (lf 4362461225) (lf 7379562404179991855128) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 116559910174766) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896681) (lf 138004547862616) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447049751) (lf 1144013269854871604) (lf 140753058463832) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 100066027552796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794717) (lf 123158724870216) (lf 794717) (lf 794717)) (node (lf 3244303) (lf 936823495189987336) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 747678907909849108) (lf 10000375941)) (node (lf 999903581552459918) (lf 9371657637358869921808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 9371954882630858309662) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 1130504671472320532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80999653353768227677749252) (lf 89620398538776) (lf 134152767569976) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 7379400274593406222360) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098593320968) (lf 7822239236948668891180) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 893009) (lf 936839992360697894) (lf 893009) (lf 893009))) (node (node (lf 5570224147) (lf 116559171977256) (lf 1153029267886997542) (lf 5570224147)) (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 8265006135112823734324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 140754334695542) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 12886237248) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 123155772080156) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 698136016694919176) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 9395961868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 107762206408726) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 94567664025616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 1144009971319816232) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1071941933532561430) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204107) (lf 954846689523949592) (lf 15570108504) (lf 17043571204107)) (node (lf 103915460010125) (lf 864774695634141208) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730827) (lf 117659287601196) (lf 16040730827) (lf 16040730827)) (node (lf 13724904574675183108148) (lf 101165472350264) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 954857684640038947) (lf 936849883469054008) (lf 46732801187861)) (node (lf 64325255864341) (lf 900805692213231644) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 9371954894725486215220) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099733975230) (lf 91268592222216) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401323098192) (lf 1130517864806744072) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 1153051256375050252) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 1044913185855569934) (lf 548883)) (node (lf 1286299) (lf 6641512492847125954576) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3506559) (lf 1153051257046138902) (lf 110510650499207)) (node (lf 1035923583015338118) (lf 7379517363785671557136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940565910645915652) (lf 963880277192015912) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 892973) (lf 15838961772) (lf 892973) (lf 892973))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 8560036937906308562980) (lf 96217938911367)) (node (lf 131404458746023) (lf 7895990173451506008088) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 8264961095818015064110) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 138002668650576) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 1153055658179723332) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 95667980976156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 9371846814931498893376) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 8707610875103090622472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 9932832788) (lf 2483101701)) (node (lf 1302559) (lf 85771570872336) (lf 1302559) (lf 1302559)) (node (lf 499741) (lf 7896107270340352737310) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 882790748645785614) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 10939924496) (lf 11140792358) (lf 5033287691)) (node (lf 31338833158153) (lf 123154966773776) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 95669054717996) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 137999715860516) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 1144001175226966046) (lf 1153051257985663012) (lf 79724190736521)) (node (lf 532527) (lf 8265006119719660945432) (lf 532527) (lf 532527)) (node (lf 102762974726248130400632900) (lf 7896161322331974303790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577798329) (lf 138005219033176) (lf 16577798329) (lf 16577798329))) (node (node (lf 100615582834835) (lf 12215148598) (lf 140753461166168) (lf 100615582834835)) (node (lf 135802102669479) (lf 9371765730346996776988) (lf 135802102669479) (lf 135802102669479)) (node (lf 761885) (lf 9371900862525073948744) (lf 761885) (lf 761885)) (node (lf 3326231) (lf 1044909887320686600) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 828743701202665492) (lf 13221666949)) (node (lf 352291) (lf 819734300642836496) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 900814488306286632) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 137998642118676) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 810737553325326360) (lf 13154058308) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 9371648634557661675544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077641) (lf 7379562415175108132908) (lf 15638077641) (lf 15638077641)) (node (lf 16577896691) (lf 1130531060959739942) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 139648916504616) (lf 8781587019075087368230) (lf 12013723795)) (node (lf 12148170899) (lf 7084261378811794538524) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 7896107282434980642868) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994659388) (lf 5534689829625983565832) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7895918115861830975622) (lf 954868679756505152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 8265105201110486532124) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1130485978969063432) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 738667310608580620) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3211639) (lf 129752439291926) (lf 1171591)) (node (lf 810742502000967812) (lf 6641611572038928285712) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197744825) (lf 12080021544) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241481) (lf 140754333909014) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750407) (lf 734173611149213724) (lf 16509747288) (lf 25840603750407)) (node (lf 846771849111306380) (lf 1143997876691861528) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730767) (lf 9371900847131911159852) (lf 16040730767) (lf 16040730767)) (node (lf 16443547829) (lf 1130538758749208632) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108257235091) (lf 1008900885470511148) (lf 1062950674377670712) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 1008892084880736284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 8265006136212335362102) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067201) (lf 9127526408) (lf 17249067201) (lf 17249067201))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095056) (lf 1130531058946473992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408183) (lf 9530179598) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 140747018534926) (lf 1204357)) (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 100066161770526) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 734173610343907344) (lf 107763145932836) (lf 110511187370117)) (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 14362001448) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307833233580) (lf 16846323828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6420178585566483398790) (lf 810734798842003486) (lf 8560118002699601379364) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 7379508360984463310872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 7896071250339426730030) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 1071971070926241872) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 12080144436) (lf 140751447720016) (lf 30238650343447)) (node (lf 65424767508503) (lf 9371729701549977747484) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 139650862661696) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 8560117987306438590472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 135249863294996) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 6420178585559972954128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 117658348077086) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130531059349127182) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 954842291477438480) (lf 135251071254566) (lf 11476787339)) (node (lf 7046897705) (lf 9371954874934276915216) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745221) (lf 9371729710346070769708) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976937) (lf 1071946881670430756) (lf 7449976937) (lf 7449976937))) (node (node (lf 936828446616682632) (lf 95668450738216) (lf 7674674288259443916838) (lf 936828446616682632)) (node (lf 368681) (lf 116558433779736) (lf 368681) (lf 368681)) (node (lf 117112149942421) (lf 9371909855430677545006) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 1130534363923857512) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171548823) (lf 963870381587324982) (lf 9003074085033454960744) (lf 118208171548823)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135106716) (lf 123159530176596) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391773) (lf 1153049057083326472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1062930883168370708) (lf 1006706695)) (node (lf 1400995) (lf 954842291477217296) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1008900880973791272) (lf 12953575599) (lf 12953575599)) (node (lf 1908967) (lf 1130537656821645332) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 864780748853870616) (lf 135253084520516) (lf 95118293049477)) (node (lf 59926403964941) (lf 7084261376612771282968) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 8265006130714777223212) (lf 114912455598217) (lf 114912455598217)) (node (lf 16309182643) (lf 1130534359494672422) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 140748629147686) (lf 29139004465171)) (node (lf 16308920467) (lf 7895918118056491204636) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 117659824472116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 1153002877594271752) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339638497305) (lf 810734797835272222) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 1130493675550572552) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 882782498684698636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1153011674626949142) (lf 1122313)) (node (lf 8412526040113556504708) (lf 95667175669776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1144013269854748712) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742763) (lf 16845684774) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 810737553593761820) (lf 135255500439656) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 7084324427007554584600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958031) (lf 6715425586424339398702) (lf 1958031) (lf 1958031)) (node (lf 69826975260759) (lf 138001863344196) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339658901) (lf 864786790262095907) (lf 1153052358839484472) (lf 99516339658901)) (node (lf 134702859493557) (lf 6715389547731715719196) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691792317210438565912) (lf 7896107283534492270646) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162371) (lf 134149546344456) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 1008922875703066708) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 7379481342685233922078) (lf 516147) (lf 516147)) (node (lf 140752589652176) (lf 1107970729612066824) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359035) (lf 738668410120208398) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 6789077440436839301140) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 5829873768000938803216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1098963530625744908) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 783705503086960656) (lf 129753378816036) (lf 900799099506311300)) (node (lf 2751782921) (lf 7822284257551779889168) (lf 2751782921) (lf 2751782921)) (node (lf 1026937276696404100) (lf 1144030862041055272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1957999) (lf 2097307) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 900806791725080606) (lf 8560172045895129923620) (lf 44531361898509)) (node (lf 3154485289) (lf 100065759117336) (lf 3154485289) (lf 3154485289)) (node (lf 16309182611) (lf 7822320302841473335342) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323383) (lf 1107999867945271376) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371475) (lf 963869282075697204) (lf 8781713142954398154832) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 7896017197248293535772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 8265105220901695832128) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 882780299661443080) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 738671708655091732) (lf 9463472261)) (node (lf 105014031999119) (lf 7379409277394614468624) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 8265096195010743402526) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 734172511369134104) (lf 12348751928) (lf 15944059559947)) (node (lf 3154485291) (lf 6420169582758764707864) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 8264952087519248678956) (lf 48933703852041) (lf 48933703852041)) (node (lf 909417) (lf 828753601303609382) (lf 909417) (lf 909417))) (node (node (lf 114358941221000) (lf 100066497314856) (lf 1153022670817132582) (lf 114358941221000)) (node (lf 4362412049) (lf 8265105198911463276568) (lf 4362412049) (lf 4362412049)) (node (lf 1098999269653364932) (lf 100067638165556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 1108016360619688046) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 100615985488019) (lf 1144014371850010678) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8265042150715703230492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 139653010145376) (lf 6510338079) (lf 6510338079)) (node (lf 3359007) (lf 1153056753664835592) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 1153049057888632852) (lf 2617368583)) (node (lf 88253503491431971867082756) (lf 6641602564839673528336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 900815587817930792) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 828747553654112278) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 10200834072) (lf 129756331606096) (lf 774704907479523466)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246156182241290) (lf 7896107278036934131756) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7852679221) (lf 882806692436803640) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190542357) (lf 864785690951942188) (lf 1153052357631524902) (lf 46731190542357)) (node (lf 64325255864371) (lf 783712100156768284) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650839) (lf 8265096207105371308084) (lf 16577650839) (lf 16577650839)) (node (lf 14093884494345342271550) (lf 675614716802023432) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 48929945346069) (lf 1144024264971190339) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 954849988058611742) (lf 106115288719541) (lf 106115288719541)) (node (lf 12986944728738600517712) (lf 1130504670667014152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 1062926485121859596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 1153022669743390742) (lf 40134926082057)) (node (lf 56628540203047) (lf 6715425569931664982032) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 1008906378532012072) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 16845930564) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 10940022812) (lf 17181802604) (lf 96216999387271)) (node (lf 3154468879) (lf 8264916047727113371672) (lf 3154468879) (lf 3154468879)) (node (lf 53331750363153) (lf 7896017207143898185774) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 1071964473856475204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 900815587818102830) (lf 8707800059272789360708) (lf 117110136316053)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 139650191573046) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 6789140484234552836104) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 1144031964036055126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 698139315498287116) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 7674674275065304383502) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 8781587005880947834894) (lf 548871)) (node (lf 101165338624136) (lf 684626310882066448) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564827) (lf 98966650126366) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 747682759690207244) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 140747555405846) (lf 79791760605869320014209030)) (node (lf 100617059360903) (lf 8264952072126085890064) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868501719538221060) (lf 1144019866924613672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 893035) (lf 2056280) (lf 893035) (lf 893035))) (node (node (lf 96217938911371) (lf 1144003926019784732) (lf 17181884534) (lf 96217938911371)) (node (lf 25841409253391) (lf 7379481339386699038744) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 100067235512366) (lf 15101206673) (lf 15101206673)) (node (lf 13798732086115580952630) (lf 1130538759554515012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822122132367603810436) (lf 1008901984982138926) (lf 1153049061109858372) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 7822320312737077985344) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3490133) (lf 101165002326036) (lf 1089541)) (node (lf 990895282651873428) (lf 6715317483540607893520) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499765) (lf 9371810767442782191646) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 747682759824424974) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 864780748316999696) (lf 101166210285606) (lf 1006739467)) (node (lf 3825541157) (lf 9371846788543219826704) (lf 3825541157) (lf 3825541157)) (node (lf 1892567) (lf 6715398563727063498796) (lf 1892567) (lf 1892567)) (node (lf 140203773485231) (lf 882795697320525860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361882121) (lf 963859941058854942) (lf 140748494929956) (lf 44531361882121)) (node (lf 3154452497) (lf 105563317338136) (lf 3154452497) (lf 3154452497)) (node (lf 48933972254741) (lf 117659421818926) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896633) (lf 130852286480472) (lf 16577896633) (lf 16577896633))) (node (node (lf 47832446984199) (lf 864791188308672547) (lf 1071986461069115480) (lf 47832446984199)) (node (lf 101717107957927) (lf 7822239228152575868956) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 139651399532616) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8560226073697495678984) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 9002758786880050085908) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 774698303698042896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 783720896249823272) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 882790749048438804) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 774708756306296856) (lf 135252279214136) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 85772107743256) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 7896026213243641315372) (lf 14027399365) (lf 14027399365)) (node (lf 860241) (lf 91269867700262) (lf 860241) (lf 860241))) (node (node (lf 10134659219) (lf 117658683621416) (lf 936839987864404006) (lf 10134659219)) (node (lf 3691421747) (lf 6420178592157042720796) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 9371810779537410097204) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852630109) (lf 76974940848136) (lf 7852630109) (lf 7852630109))) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813353) (lf 139648446742556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 698139315229851656) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 129751768203276) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3309941) (lf 114359276273686) (lf 1122439)) (node (lf 99517413499013) (lf 7822194185559232315408) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 819754091852234792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047028777) (lf 1130537656955863062) (lf 7047028777) (lf 7047028777))) (node (node (lf 17043571204103) (lf 963853888912908312) (lf 15838576728) (lf 17043571204103)) (node (lf 130304812884133) (lf 900803493189976088) (lf 130304812884133) (lf 130304812884133)) (node (lf 1827025) (lf 123156845821996) (lf 1827025) (lf 1827025)) (node (lf 16443662549) (lf 138001058037816) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 954857689941966892) (lf 8707800052675719594040) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 10469310492) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 105565330604086) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099197104318) (lf 101164197019656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945329673) (lf 15033720928) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 7379472335485979164702) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 85221278679048) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 91268994875406) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1062927584633487374) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 6715299469142098378768) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 9371756724247253647390) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 85221547114508) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3539327) (lf 1153052356557783062) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 100065222246416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1008916274136809512) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693613) (lf 16846258284) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671480967) (lf 783713199668355102) (lf 8707610890496253411364) (lf 10671480967)) (node (lf 131403384938639) (lf 8264925054926368129048) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9371765740242601426990) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 1044949473161969744) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309060) (lf 900818892459933748) (lf 1153056757691367492) (lf 7822230220957885309060)) (node (lf 31339772796951) (lf 7822203199355556839452) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827019) (lf 116561118134336) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 1153012773199069192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 127553281785876) (lf 4630585349)) (node (lf 34636696838159) (lf 7822122127965194256400) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559221) (lf 8265042151815214858270) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 936833944174329870) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 9664225296) (lf 127554489745446) (lf 9597722763)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 7822203208151649861676) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 1044925283906158628) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 94560953106467) (lf 1153052357497307172) (lf 114908697059465)) (node (lf 385041) (lf 9371810764144247308312) (lf 385041) (lf 385041)) (node (lf 102762089264516544363790356) (lf 8265096203806836424750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985321) (lf 17181139032) (lf 17248985321) (lf 17248985321))) (node (node (lf 118207768879251) (lf 12214362166) (lf 140753863868504) (lf 118207768879251)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 8265105225299742343240) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 1062924286098604040) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8560117993903508357140) (lf 13221798021)) (node (lf 417827) (lf 864770297587630096) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 11543085096) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1044920335634071572) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 810731500307120152) (lf 127556503011396) (lf 86321394720901)) (node (lf 1417261) (lf 711652306692849688) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 105564659515436) (lf 14027399305) (lf 14027399305)) (node (lf 16443662547) (lf 1062940781927301158) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 783720896249823267) (lf 1153035864956862502) (lf 14161436819)) (node (lf 16308936883) (lf 7379409283991684235292) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 8265042163909842763828) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914457788476) (lf 81372987424776) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7896026205551489900690) (lf 963875879145463872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772715033) (lf 9371909845535072895004) (lf 31339772715033) (lf 31339772715033)) (node (lf 17114587351) (lf 10402988040) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1153011673955860492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 130851950936086) (lf 11208417415)) (node (lf 1026919682631049378) (lf 6715398548333900709904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728441) (lf 954862082686615592) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541542600) (lf 11007123492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81604190059559036492267526) (lf 89620666974236) (lf 2097240) (lf 81604190059559036492267526)) (node (lf 1062952877763674276) (lf 6420241640352802766872) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958091) (lf 8265105209906579554348) (lf 1958091) (lf 1958091)) (node (lf 16443416757) (lf 936856485035114564) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626131) (lf 1144008874291871788) (lf 140749837107256) (lf 99516339626131)) (node (lf 99517816152213) (lf 1144000075715117084) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 9371810780636921724982) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304358772929) (lf 127552476479496) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10330573011789929414664) (lf 17046683715) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 1130533257969762312) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 130851414065166) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8707908115977032499214) (lf 1335429)) (node (lf 10478164980977407000588) (lf 7822104113566684741648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 7822239229252087496734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 1062934733606715404) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 89619861667856) (lf 114360215797796) (lf 110511187435657)) (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554284229) (lf 15033172008) (lf 125358554284229) (lf 125358554284229)) (node (lf 15906717868) (lf 16510050422) (lf 15906717868) (lf 15906717868))) (node (node (lf 1187857) (lf 819744752982736926) (lf 8707691955289546227748) (lf 1187857)) (node (lf 1071961176664260750) (lf 98966247473176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 8265006131814288850990) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 954862087988478004) (lf 8707908152260916215888) (lf 47830836387863)) (node (lf 65424633258007) (lf 7379508363183486566428) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 8707691939896383438856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 17181081620) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 123155906297886) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1071941932995690510) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 963859940119330832) (lf 17181229094) (lf 13624270987)) (node (lf 7046766601) (lf 5829873772398985314328) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 7084360466799689891884) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976913) (lf 1098968479434702884) (lf 7449976913) (lf 7449976913))) (node (node (lf 936828446616682632) (lf 98959536488483) (lf 8560118003799113007142) (lf 936828446616682632)) (node (lf 4362444817) (lf 117657945423896) (lf 4362444817) (lf 4362444817)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134952) (lf 140753058881640) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615582834823) (lf 1008906378532012067) (lf 1153055660595642472) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 109961632350236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 139652204838996) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 9003074032256896827400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 140747421188116) (lf 1543577607)) (node (lf 1466531) (lf 1008885487810969616) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1144008871808172072) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 10403102742) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 864774695835664408) (lf 17181474884) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 86871619387416) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035209) (lf 9371810775139363586092) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 819749701120606252) (lf 8707908129171172032550) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 8264852999531353325596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 123157382692916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640382) (lf 82472499068936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1253401) (lf 954873083104755784) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 864777994169024542) (lf 35737953443865) (lf 35737953443865)) (node (lf 17114587295) (lf 747682759421771784) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 936825694213242892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 1153012774138593302) (lf 22541666230281)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 864791188308672552) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449960523) (lf 12349300792) (lf 7449960523) (lf 7449960523))) (node (node (lf 96216999387275) (lf 819744752848519196) (lf 17181769832) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 94568200896536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065159822) (lf 7084360467899201519662) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826975260727) (lf 1044942876092203076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108525703317) (lf 864786796906020910) (lf 1153055657374416952) (lf 117108525703317)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 116560447045686) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3187075) (lf 135249057988616) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 1144030864524427348) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 95668115193886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 1153011674090078222) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 675621313871790100) (lf 1204363)) (node (lf 103914386137229) (lf 702640709391581200) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 7379562407478526738462) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 140747891376140) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803497552822404) (lf 810737552788455440) (lf 130852890460196) (lf 900803497552822404)) (node (lf 7046766631) (lf 8265006115321614434320) (lf 7046766631) (lf 7046766631)) (node (lf 125358554259588) (lf 1008923970718318632) (lf 125358554259588) (lf 125358554259588)) (node (lf 8523735147) (lf 2097403) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973577) (lf 10940039198) (lf 8707745998485074772004) (lf 1140973577)) (node (lf 4362461229) (lf 7896026202248525037592) (lf 4362461229) (lf 4362461229)) (node (lf 1089988771796639890) (lf 7896107279136445759534) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310192311) (lf 140751448268880) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984211) (lf 1008905279020367907) (lf 1153051260938453072) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 9371909865326282195008) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 8560172030501967134728) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 855771350710796430) (lf 86871082516496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 9371900839435329765406) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 702645109250031640) (lf 127555697705016) (lf 15944059559941)) (node (lf 7181033515) (lf 6641530511643681980440) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 9371756731943835041836) (lf 57729796874249) (lf 57729796874249)) (node (lf 909393) (lf 1130504672680280102) (lf 909393) (lf 909393))) (node (node (lf 1204243) (lf 100060054863912) (lf 882796792335859750) (lf 1204243)) (node (lf 532521) (lf 9371909843336049639448) (lf 532521) (lf 532521)) (node (lf 990909030104334484) (lf 8264961099116549947444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 140753461534830) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 118208171532435) (lf 1144014369366499382) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 9371954913417183887446) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 78074720927756) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 1153055654958497812) (lf 2617434119)) (node (lf 88255274414894044227608610) (lf 6715389541134645952528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 11677319208) (lf 17114325175) (lf 17114325175)) (node (lf 2023655) (lf 1130504671606538262) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 10939990040) (lf 130855843250256) (lf 774704907278172292)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 8265042159511796252716) (lf 1925323) (lf 1925323)) (node (lf 7852564565) (lf 1130511270958104632) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801155093) (lf 11543085091) (lf 1153055656166457382) (lf 46732801155093)) (node (lf 64324987412501) (lf 810733698323644444) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 9371900851529957670964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953151) (lf 8707538817509052563464) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31337759301641) (lf 14228414548) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 963857187447570462) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457348696) (lf 882790748243132424) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 140746884317196) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 1153029266813255702) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 7084360451406527102992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 12885426216) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 13959913552) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 10469531676) (lf 135255903092846) (lf 9731956871)) (node (lf 7449468971) (lf 9371720692151699734552) (lf 7449468971) (lf 7449468971)) (node (lf 5436416017) (lf 8264952088618760306734) (lf 5436416017) (lf 5436416017)) (node (lf 65427854778423) (lf 1130534361507938372) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99516339626117) (lf 11677319203) (lf 1153035866970128452) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679963) (lf 8265105215404137693238) (lf 679963) (lf 679963)) (node (lf 3260675) (lf 8560027915313891016712) (lf 3260675) (lf 3260675))) (node (node (lf 84122707067016) (lf 1144031961552699459) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 9371729702649489375262) (lf 1548443) (lf 1548443)) (node (lf 876611) (lf 698140415009931276) (lf 876611) (lf 876611)) (node (lf 3375425) (lf 828740402667782158) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548875) (lf 3178821) (lf 9002947934765865107470) (lf 548875)) (node (lf 237595) (lf 6346364587667236257808) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 7822230222052832739358) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 828747552983023628) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209028) (lf 3408255) (lf 8707908120375079010326) (lf 79791760605869320014209028)) (node (lf 127005875364007) (lf 9371756716550672252944) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 13422362664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742765) (lf 15570526312) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671480971) (lf 1144000075715338268) (lf 6789149506826970382372) (lf 10671480971)) (node (lf 61026049777679) (lf 95667712540696) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085524113) (lf 7822239238048180518958) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 140750642962500) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957885309074) (lf 1144009973803499566) (lf 8781713136357328388164) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 7896107289032050409536) (lf 2056413) (lf 2056413)) (node (lf 3416479) (lf 7674593206973476683784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3359063) (lf 107762072190996) (lf 872488965)) (node (lf 990895282651873420) (lf 7084252365015470014480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 109961766567966) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 828747553117241358) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 864770297789153296) (lf 107763280150566) (lf 2885787659)) (node (lf 2751766537) (lf 116557896908816) (lf 2751766537) (lf 2751766537)) (node (lf 1761415) (lf 7084333445201925619756) (lf 1761415) (lf 1761415)) (node (lf 16040943791) (lf 1130511269615927332) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 963857187447791646) (lf 8707908128071660404772) (lf 5435957261)) (node (lf 385065) (lf 7822284261949826400280) (lf 385065) (lf 385065)) (node (lf 64327403610133) (lf 123156980039726) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001705) (lf 138004682096728) (lf 17249001705) (lf 17249001705))) (node (node (lf 84023517546404981246148614) (lf 864791188510081078) (lf 1099008059235991640) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 7896026204447548293148) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 7896161336625625464904) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 8707800026287440527368) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7231952420594004721684) (lf 13221601413)) (node (lf 303139) (lf 783705503087001616) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 810742494416699432) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 936833944576983060) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 774702703288090648) (lf 17181376568) (lf 86321394720907)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8264961094718503436332) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 137999850078246) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 123151745089571) (lf 8560226090190170095654) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 6641539521041959993372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 109963242962996) (lf 1761367) (lf 1761367)) (node (lf 7852630077) (lf 1152998479547695112) (lf 7852630077) (lf 7852630077))) (node (node (lf 118209782145159) (lf 954868679756480547) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 7896161312436369653788) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603743) (lf 1130484879457419272) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 135249326424076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10067050518) (lf 10134610055)) (node (lf 125906229502117) (lf 8264916043329066860560) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 864790088797028392) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 1130538756467507222) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 1144003925751349272) (lf 15972810840) (lf 25840603766799)) (node (lf 130303739076749) (lf 10200875032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958097) (lf 139649520484396) (lf 1958097) (lf 1958097)) (node (lf 16443662517) (lf 1071957876786708536) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 954857684640227372) (lf 9002947957855609290808) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 954848888546983964) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348761) (lf 7822284278442500816950) (lf 53332287348761) (lf 53332287348761)) (node (lf 9408965512754617893054) (lf 107761266884616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846101) (lf 15033172035) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703129) (lf 94568603549726) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474257) (lf 137997836812296) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506485) (lf 101164599672846) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1098956382189322254) (lf 1106053)) (node (lf 1269907) (lf 7084234350616960499728) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 7084369466302363254814) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 137998105247756) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 734170311808974864) (lf 91270471270436) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 7822239221555506102288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 1144024264971190312) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906717924) (lf 15973179502) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222791) (lf 783715955963707422) (lf 9002758795676143108132) (lf 11745222791)) (node (lf 855780147877691534) (lf 9371729699350954491928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 105564793733166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783959) (lf 1130531063778312272) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 900818886352986164) (lf 1044949469739286608) (lf 1237015)) (node (lf 31339772698647) (lf 7895990175650529263644) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 117660629778496) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 7231952413996934955016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 129752305074196) (lf 1409392645)) (node (lf 52228882882575) (lf 9371648630159615164432) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559213) (lf 9371846796239801221150) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 85221681332238) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 954842291477176336) (lf 129753513033766) (lf 11476770955)) (node (lf 57727112224777) (lf 8265096187314162008080) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 7895990184446622285868) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 1062939682415673380) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697043081) (lf 94568939094056) (lf 1153055656032239652) (lf 114908697043081)) (node (lf 4362444841) (lf 109961363914776) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632852) (lf 9371900848231422787630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985273) (lf 1130533264412213352) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301511) (lf 954863187500105782) (lf 140753998102616) (lf 87421443301511)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 9371954905720602493000) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 140746615881736) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 9002839851673342902292) (lf 7231862348606289805445)) (node (lf 1351843) (lf 900799095143464976) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 954857684640038952) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1130531059751780372) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 819744752580083736) (lf 129755526299716) (lf 95117487743109)) (node (lf 3020251149) (lf 6420178589958019465240) (lf 3020251149) (lf 3020251149)) (node (lf 15638012041) (lf 7822284272944942678060) (lf 15638012041) (lf 15638012041)) (node (lf 16443662515) (lf 1130533259983028262) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 1044926379995103270) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315822162) (lf 9371846808334429126708) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1711431637323710524) (lf 666607517547266056) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7896026202252887867526) (lf 1008911876090257472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542185) (lf 9371954881531346681884) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038111) (lf 16845438984) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 1153022669072302092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1237127) (lf 3342711) (lf 135249997512726) (lf 1237127)) (node (lf 1026915284114751620) (lf 7084333429808762830864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624304824) (lf 963869282075574312) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 16845668388) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 774708756574732316) (lf 129757942218856) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 6641602569237720039448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663119) (lf 9371909854331165917228) (lf 1663119) (lf 1663119)) (node (lf 1103514964915290292) (lf 1130517868833275972) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 810743601377476654) (lf 8707908139066776682552) (lf 117108525670547)) (node (lf 134702322573477) (lf 6420241642551826022428) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972287513) (lf 109963377180726) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 129751499767816) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560988180) (lf 963886879429279828) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 6715398556030482104350) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1153045214564942032) (lf 1071941932593037320) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211577) (lf 135249460641806) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 82473304375316) (lf 1138823)) (node (lf 10478164998020038606868) (lf 7895891089861657165840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1130533258238197772) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 79169333821456) (lf 11006574628) (lf 684626317392527492)) (node (lf 57727112241189) (lf 7379562399781945344016) (lf 57727112241189) (lf 57727112241189)) (node (lf 116561655931012) (lf 17046683688) (lf 116561655931012) (lf 116561655931012)) (node (lf 130307833233580) (lf 16846340214) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9346855575561) (lf 819741998096760862) (lf 1153022670682914852) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 8264952076524132401176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 9371810776238875213870) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1098992668690514000) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 954862082686738484) (lf 8781695128555888640080) (lf 47832447000599)) (node (lf 65424633159703) (lf 98966515908636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 8265096213702441074752) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 1153022668803866632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 6715326490739862650896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 139648580960286) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1130534357884059662) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 963849490866397200) (lf 107764488110136) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 702645107438092312) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 98967589650476) (lf 57729259970569) (lf 57729259970569)) (node (lf 909421) (lf 1130537657895387172) (lf 909421) (lf 909421))) (node (node (lf 114358941237388) (lf 98966985670696) (lf 8707691956389057855526) (lf 114358941237388)) (node (lf 532525) (lf 123155503644696) (lf 532525) (lf 532525)) (node (lf 121510330671253) (lf 7084369478396991160372) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134904) (lf 1130534364192292972) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 118207768879239) (lf 1008906383028650038) (lf 1153056760107286632) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 7822320292945868685340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 123159664394326) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 1153051256106614792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 1351717) (lf 1143993478645350416) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 819750793317302312) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 16845553686) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 900809545872900120) (lf 13959364688) (lf 702640716170477700)) (node (lf 7315234853) (lf 7822131139562495524888) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 109962706092076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007157) (lf 1130538757541249062) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 864785690750451747) (lf 1153049059096592422) (lf 15944596496389)) (node (lf 1482805) (lf 9371657643955939688476) (lf 1482805) (lf 1482805)) (node (lf 16577650899) (lf 139650057355316) (lf 16577650899) (lf 16577650899)) (node (lf 1720444884563509310) (lf 6789077433839769534472) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 13745439023113) (lf 954873077803057219) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511025036863824265240) (lf 900806791724859422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 1130494775062216712) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8560226075896518934540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 7674674279463350894614) (lf 40133852274697)) (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922744) (lf 900819985864507432) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449960491) (lf 16845832248) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 134156257230956) (lf 9731956875)) (node (lf 1433647) (lf 7822194189957278826520) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7379508373079091216430) (lf 1712209) (lf 1712209)) (node (lf 65428660084791) (lf 1130531062973005892) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516071190661) (lf 900815587817930787) (lf 936856480538820676) (lf 99516071190661)) (node (lf 103915996881045) (lf 7379472334386467536924) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210304249880) (lf 117659958689846) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 17180983304) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 1144030862041055299) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 140747891343368) (lf 827459) (lf 827459)) (node (lf 3506491) (lf 7674593210272011567118) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3277139) (lf 1153003977911222292) (lf 1335435)) (node (lf 121506572181645) (lf 6346382602065745772560) (lf 121506572181645) (lf 121506572181645)) (node (lf 532541) (lf 105563719991326) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 698140415144149006) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609030) (lf 810727102260609040) (lf 134151425392676) (lf 900803498022609030)) (node (lf 31338833174537) (lf 9371810759746200797200) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761481) (lf 1144031961552699432) (lf 1761481) (lf 1761481)) (node (lf 8523735143) (lf 747687708499165220) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898505) (lf 10603749406) (lf 1153029267752779812) (lf 44531361898505)) (node (lf 3154485265) (lf 8264961083723387158552) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 8265042160611307880494) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 127553751547992) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327047) (lf 1008905283517022260) (lf 1153055658985029712) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 9371756723147742019612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 116561655005256) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 8707745983091911983112) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 9002749779680795328532) (lf 11074084997)) (node (lf 999886538786652302) (lf 7822131135164449013776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 734173610880778264) (lf 129754720993336) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 6715317487938654404632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 7084369473998944649260) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726417) (lf 882796796832153638) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675923) (lf 105564055535656) (lf 8560172046994641551398) (lf 1543675923)) (node (lf 335889) (lf 9371954879332323426328) (lf 335889) (lf 335889)) (node (lf 1098999269653364884) (lf 105565196386356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 900825483422752832) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 698134917183275016) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 90169349013516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 91269531746326) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 954858784151683112) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 936833944711200790) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 10201096216) (lf 135253889826896) (lf 774704907479523460)) (node (lf 130303739125925) (lf 783709901133512728) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 9371846803936382615596) (lf 1663115) (lf 1663115)) (node (lf 7852564533) (lf 936849887965347896) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465157) (lf 11544059948) (lf 8707746009480191049784) (lf 29139004465157)) (node (lf 31339638464533) (lf 819740897712603164) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 8265105214304626065460) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099734106334) (lf 1153003977105915912) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346057) (lf 14227767363) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 1008893184392364062) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348688) (lf 1130511267736879112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326251) (lf 8707908114877520871436) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 936831191771381782) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 7379508356586416799760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 954868679756480552) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 16846028880) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938927759) (lf 954852741669879836) (lf 17181818990) (lf 96217938927759)) (node (lf 3154436111) (lf 6641611576436974796824) (lf 3154436111) (lf 3154436111)) (node (lf 6510223377) (lf 9371756733043346669614) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390102) (lf 1098986071620747332) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670533) (lf 11677491246) (lf 1044942872669519940) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 9371909859828724056118) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293443) (lf 8707601867903835865096) (lf 3293443) (lf 3293443))) (node (node (lf 101165338640532) (lf 1144037461594194016) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 6715425577628246376478) (lf 2056381) (lf 2056381)) (node (lf 942147) (lf 10403020812) (lf 942147) (lf 942147)) (node (lf 3408193) (lf 1153022669206519822) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e381930f0fb14c8638b83baa63f07cc04e4545807a025a2a0c5410b06151298ec03d01394c6e2d88222a6330e4c381482f871e0a02404c0470931021e12480868aef20242928875105e15da98bc62f008e4c562638498a62706e41015311898e19b2987c7fb10dd4c3643a884f0c050a36128828ca54b217c434c87310d1021e32692a4810b0214000808687570eac146524b83ea492a985c7b30f794c261648414a60f13cc09c5297a52e2022382c21d03151c0638285f90e014c1601692f6a6070924326839705014c0632a925ca5ff0bfc13f52fd88c6175412052fb8c261ac297cc30104fd4bde23d86290a461222948c4c925214bd6288855ca5e714942444795907a1e52978c06101394bbe32e83bd80ca12a21ddc3bb08020ef2976c03b02564aea941c24725054bae22b91fe8fab1f543d1c86d0f454ba6009800f03914b9e00781caa5cb141494243878e1e1c440e64383870e0fe41c152e3841216e42278757239208d2970c5ad0b8617aa90cc07124314b7e0ba85b10a7d17be2e285eea443118491052dd8076025c96dc01701b107460e8902503ca42ea0e8c1e303d240aa0e6c1d1003207323d4c7110f514b6696c92db21320aac85e52db855e0adc84852d99eda3d941568f60a5af440c851836520694b567a68f7306ca3d82969c24f008a09aa968d2d1205642ec0ec9066a5a34b4481281e1202d4b460f381db20c14b3e0a281828d3316b42f546958d32181c34a42738c8209ca299c5330b394b3633c86b0a597041c01152c988b20ed2963c14503954b1630286070d614b0e3b785f0a58306041c052bf815a044a95ec5cb0b394aee05680d8a51f0fd49478876a56305bc958428f8cbe0a3a95cc45324e917ce2d6849c8be317cc2c085f0a56f16bc94247f9911a0fd440287f8a56b0e74959c8890fdb21c43f652b18b6246ea121c45f0485089e1058226a55f114c35852ad815a035a955c2110416035a954c5130da94a9e12982c300454a961c88280a547114c23752a18f96218e42d8862a53f0d2420a529d84a2196c30c529ba3ae1e3a94cc0810f8f1f1c94bc8750f214a568eb8856a5270b041874e539dd20d7c729482390e2208a948c04109354a3e44287f290f3091c90882628f0f21e43c388410bb94a3620e8468890f11ec243528ba51642b41489098a5170aa414e908ea5130e4463b425f848e097a366c7410d994a1e23d861f095e121a3e4c79d0f914a162e285ea8d9b1b342ce528386be188401a8260a503187c2598666a4ff49fc09381191fd149fe7de81211f8149f60d985cf0489037e2ea84630ec9036e06d801101bd477622d91dca4f708242238193046949e622b873f0e0e1dac3b15277908e21244004241841a0902938c5c724e149d61608314a4e716842b585d8a4e31cfc3b6847988ae1d9223bc5530f121efa0c6c2070bba149c10b4187830e004c0c640a188f20fdc23b409f8142003c04f47798096125a3bbc00d0ef21dda937c0b101b149b62ef926b8eb249a6441883e8f5f21c43d7526788c21d9a932c6330929498e31a866ca4c3188412f428b84a20a2a92ec25124b9497e1288661051549761d4828c8f5311743b047818f021ea292dc3b90aba0d24288818aa4b314c429a859ca4af094432a828aa4ab0d4420a52538996494632984a8a49f0d241db524da47a1fba925c145039d1d9e39f87668fe3216c3f85249849e013401152478c721252922c6390939490e27084e50ab2167271ace371c6a1672920c641009a1262406c83d101948fe417923d90ea1f1a418c52516611f3e0a384148f0b1e143e740b7842202da416c85b10611eee41687ba8d9f0dbc31f86cf0ddd48ee27484e706291e363e185df0f1a212a91cc3fb062948a691487baa46f1a6c18a5235907e177a919c73f051e196c32f8766a463197c146522f82960722916c145039146f62d791bca45710dc1125229910a20fa913c17f02de008a912c16b02f2008a112c5b10449488e90a85de8487174c10681110485488639f85d10d5e1d9290fc2510cc20a3a90ec43108e91e76436879ca427082c90947a790b61e9a90dc87510114866330828c904f221441352178f66210290ad1cf108120b644288769057212441647898f1220aa909c431044d4846406883d0f99483e21791f68aeb15d44048875105d1d8639f876090b3202443a8858a41b19e4348520b8fca21c443e520985820c42903c78b10fd481605c868323ed47c621391f0a407220c43b5201885e11ba8ffc3e7238547f61df91fb88120c628fcc25304aa10528fbc2c105e11f463e88873100d478e21e91e2a3eb47a423447db8ffe1ece43d87b28eeb1dd43ed82bea3e714342a951f18b561a2c3a651ef869247b61608433082947ae10385ab042d47a68e787fea3cf10d40b991baa3cb089c11184350311478e1a2839ca3c316ac3a551df82f608128eec20d036209028edc63d093547663e291d790e61f42401c78d100521363ba884d0c0547560a28022a3a7083412151d18a2214fa8e7c87b10f147363fe91cb910a1eea8e4c88b0f8321243e04883910a220a8e3c0b905e147161fc83b6a38710b423751c188660bb28dfc883110a1ff28dec437044d1e2e3c587b6844b082c0ba8224a377082c11245e3840e169420e82168bc308242dd8441046915e62f185790bc1) (ReplayFast.packedGroup 6 0x1c129ffc28b23de0a329fec0490c7e0dec13853fb9052153a9fcc047092d4fde31093de8cff1904026849c859719fc16553f5809a126a9d9d3b304c14fce18393aea7e3131440453ef8c5a12229f6c63309a220228edc04b23b513c6319931489df13bc27852198c9648629f5c63506eb0dd413853e986c218ac13053e78c5a121a9f2c3490771493692683d6a7674ecc0b253e3a53609fa9f0c7730f3203129ecc05b27b14f7e01882d504bd4f7601b835f04c14f6e02e838f267d4f6605281190fa94f5e31f8270a7ab0d2422c83b8a7a716042ae53d1886647da9e7c1ad029d4f3601f8063278d4af628892bca68b14449a253cb8b1617aa9e4c0390c5a12241af880f0f0a0982244c52509114f1e32a8635051a0a2c13891ef04dd4f163208270a78710bc23793c188060bc23aac7f90ea91dee3ce877aa77f135433653bd8c8209ba9ddc03f04d54ee6020809aa76f0194267809aa76b174c12053b38f4e1f2a9d8c4cd01354ebe32382a304fd121601b8484a75b1984081828a85eb051417a92c690bb0c3442e53ab87c211ba9d4c45108e14e9e2ee881510814e961a4837ca7470d4495453a1910e1d629cfc2c90c314e760a78022a73718bc99945398a7212729ccc60d0d1d4e5e22a8474a677162c29e509da13a133c99d485188aa21429cac45d08294e4e3eb8282a7231ecc2f1538f87f6089a417c05d105d4e3640c87b08aef15dc402538b8bae1dc2333c5d523a5187e30f8666a71300ec09b461d8c3a199a943c033250d18a631484889ae7304461581931ae530460cb819518214e1e3f8800ca6df4dbc077538580824dc23eac2ff0fa94e0e032809ca70310c48dd537f88aa08f29bec45b04794dee1a5814ea6f3340c0d18d1ca13b01949ae925121321aec84e53778076026a9bac06301354dce128865b051a008c1a7814ea6e318cc24c487190e2444c14e9106a6df1e8c3bd536d8b1a17aa9b5c499092e18f429f53698b9208fa8edc53923b54d9e0329250a6cb175412251fd88b247f29b1c5d3047d4d86317866ca6bf016c17f864704fd4d7632c84a8a38b4714238534f8e7a1b2c39d533ba12a1b1484c44858a4a121297fc63909311ae684c86b9213949860a28852a467031c01151e58ede02828f1c887239e47c2442c5c923a521ee3b485f090eb16bc11147d581de1f5413f48738b1614fa438c2b30532442a436d2850b8a4d5242ec65b0515216e2e9846323a521563d3800c90a7072c0e7845b10a3174c8e948498cc212a20c6c5a50319211e10591e4907b0944919483b80a64cea41cc64f0cd920de02b92fe906b091c9304217840e085a118c209046108de104823684bb091c12e4263848e098a12dc24704b5098612382608433081c10c421b840e086a10ac2070429121623d8484891711ec24548338786478a11cc209047108d6104823484670824119428384920a0a13ec24904f909fe124827e900b12cc9a747c3900a1f0a3dcc8050f71205e4248816904b212442347fb909220923bec7fb0ef91e0e3fd87828f2f1fec3cb47df907a1f7a3bfc83d0efd1e9641e87a49027217440947e590e21f9240ac87b10291f7643d87dc9033221440c47e9910a1fa23fbc85b0fed1fd643687f48a1f21d4287479b90ea1e6a3f0c8730fc11dce43987728c072154301481f90a6180a40ec8510c0515fe41d857e903720dc2bf4819906615fa40bc8390afd205641a857e8a1f207428747f7903e143a26dc81b09b51fd640b84da8fc3205426d47df9032136a1fac7f707e91f763fa83f4868f1f841a342bf8fba0afa3bec7df057d00363be800c8ef71dec00647738ee600323bfc77f00191e0e3c1800ca6b7184c348531b84164c6a139c24f04e54aa63a092a8a4fb083493e5283855a4a0a9acc453240111e639f8478a4bb01b492e51bd841646f20a7c20f029d1b563a086d48597094c165475f8e7e1d7a3b1c73f0ec51d9639f876485130944144422184160882111c20b044508a6105822884e3093c138426d849e09b2137c24f04dd1a063a1868086ab09541aa426b849e09aa11fc20d047d09161068244847b083411e51e188564782918c06d24614cc62e89330a65b1974996530180da4c0206fc73f01bd4d5e038921ea52b06a401142f581e6008a140c64704924a5414042ef85de0fec17a53558b0a13d29a9c15103fd4d2e2bf83f5269620e2979c4b325e54d4638b855ca69f00dc979534d8c7220228f7c45923dd1ede3db83f5269721243fb534980c60eaa3ecc7fb0fb120be150882e874b0e9420a52678b9a499a9a3c06301394a5694a8666a46309441d99230a68b172c2ae534385ee03ba1d5c25107554bce23d861f25e514de00e818a8a6714dc299534184920c1c13f448988f6122299fc249050120be1248647105d0a3e036825107660a3a1d4c25107514cf601481e501054be60848022a433092497c43a98752486299dc64725fd4ce6058859c8757197c1d553378cf6167299ac637266719e434753318d5e499a98ec1f926394cbe94d807c89e313c42ce532d80de156c254532b80961262936c443109f16e493647ab8e2e4c8a004c6490cde1c0c435886f10ea1fec42787ab0c0600240d3479f90e61e7a994c103013d1fce44287f307e94bfe124829b25fd4c9e3fd87aaa41b18bc9065325807a0262991c2512431)) (q (ReplayFast.packedGroup 6 0x4fda967c04b259d503601681e9010a5034094953d1c154a7633c929c9d9b140c09d4083853e07a40414eaf8c1a1a5a724c53d0a4a324270ec6550cd9386e1c88c649c030c1c1c88d049bf71204255955d1b7f21e424345439d163b341fe840f05e23abcaaf85431b7e37ec0488e009c2b049c5314e0185b2298c19f8c4c9bf7165c2c48041007a14f42a182d91bf6335c6708e011c9212b42738e469c0314947414dfb808239e26e1c0a5023203126dfcecd1d5e557c1fe840f05e2150c6df82d909d6370c08c813114c536fe16c83fd081e0bc46f081272ac5150e6df8041007e00f470a86c11c22150c3968e1c8a8737ec7008e0907fa162420585971c360e142a19558aabf557c6ff55638276298aaafceaf2abe048c16c807307fa103c1788a632ac313cc09a555f89ce3aba783c72d1e0d55761058b790b12165c0b1853d19c1556e243929701013ad675c872d1d69556629483651971555e20784051b7e049c91d8de0aaab00fc736555389d23c4aa9fc5bb2a313abe35b8e8e9c2b3abca9f8e149d5f0b5416c8eaeaaa3554418182ff1da155462cd85910b12165c71283011c69551e75f82ff1c553b3676683fd081e0bc4aa3554f85224252aa3d54f05b2551aaa7d54b1c020b5caa3554b841e0844aa5554da5360202aa5c24f004555262208468aa8f083c108895f00455516aa28291054e3752aa2ce9f05363742aa1d54305520a7474f55439d5a0a447644ecd87fa103c1789541041e084470a8ecd0046093c75782d5052224baaa0c20f04220944011553f85ae3802a9ed41309d237e2a9dc6390c6e14eaa9cc5a323ea1d32a9bc5cf0e2e07142ae553584a6094418740b58b6202d4056859d07fe089aa99c5a528bd54c60de81c3004554be2dc82070b4a2052a96c45b0b9e0714120552b8b6e16e46ce552988b606c411e55278b9e06cc11f55258b9e06cc120552388b6070411e55218b4a5452a8fc5a52a2a485c2ee551d8b4a545490b85deaa37164c2c6855caa3308dca8bd2290bb9545621380bf0431544e2dc85bb1849544605c80e1026d543e28685630a5d5436388845d2a1717443b155099efe449c151910caa0f184c37743178e1e17343b14313862e100c18955058b9606b42ae550382ea4c6aa6cc43529b154063879330a9ff1abc3b854fda9461d32a70c71d29c153ee0ba853ca9f316bc8f354f788a60c42a7ac65f051153ce28c814ea9e300f404d54ef8ede50faa76c453086253ae1f694ea8afb0fb42be54eb8ede11caa74c5830ab9534e2e0844f0df6534aa73c42d07ce11caa72c069243d530ea61887ca9c71a84a6f54e183720ee2a6fc44f0b821d62a6ec5c70bd9536e26f80b6a9b305cc110548182a25202a6bc45323fd4bee30792faa9ab16bc97254d383461d6c8e48238a46f038491b54d18b5e17baa67c3e908e553363888762a99710c4a32520b885a50821b4d20b06d11fee2d6943e8fcf1dac910457d886211ca1b5c36b0fc61f9c3f987fb0afa14baa64c5c70ed217b2a63c345298b1b84a2e54c3904614baa53c4df294d530614292c8a97f1dfc30154bd8dae4782a5dc4430ead4eae22893aaa9730b04a5bc103061d47961f691e4a96b1094370874aa96720ac2a954b1886e0344110816702e20224953948aa95f063c9a954a9819e52a2a56c2c102061abc2308314a9571a843ac54a98192008aa53c0f7016d52961a48380a947205c43f54a18de2063c1dd52b3a5661d5aa4fc17b0a7d52762d791bd2376010c065816700455176212945d0e95526e3f687bea93318f424c54978cb60a22a4ac4372929145628a814ea92b16bca1a549387da11baa45c0d10442522c17854918b5e51b2a47c4570ed610bca46c3ed08e5522e1758171291318ec1385487885616ac341874ca90b05cc1c05483885e5122a40c6d7070151fe13b839aa8fb0344110547b87da0282a3cc5050be117be28285eea8ef05441c1547582f60e02a39c5ad25c9087e28e821ea85b1824a1654718b5e51be3b7946d8b8a17b2a35c87f104a1762a34c4570ed611d2a33c5c923b9512e37d83452895519622883e308e550f622f943ca8c7113c3ab9461a39208daa2fc159042d5176905836aa8b7102417654598a2214eaa2bc40305d9515622b876d08e9514e0c091baa8a320ac3ad544fa4061d2aa26c8171115512e3fc875aa893114c23a544788a60c52a22c5af2701510e37d8756a8831dbca1d543f8b8617b2a1ec0ff110950ee2d685eca87319541445433a86607aaa1bc03f013920ae415888aa86b034411354338f661eb2a18c2c50d1d50be02592fea85b184c34751c388a20f6c8e1542b809209aaa14c18f284f1bc41dc54258c6a09b2909c5af2425508e2d78226a84311441f08472a83f18b49ef541d854a503aa0dc635283300fc1375417a6ce133c0dc809ca6cf133c9b35415a7d20d84926541380a6047403e541183c64f743e38084a81f00e49f4921125ed087e021818b0416087c2ce532b8c664caa8eac06723a9051e0a38354a81b048c04246298a5218a242ec06910b91c160218705031647e4919540b814a09f4076c0ed0eef06643bb4489805212d42445409808a09ba3a4c7f310ee1d22a03c63f04d94c463199310a7eb19049fa5405854e18ac1b2807d0f8e09829f5c04927d5500e2e791d2a80304e406d47058086) (q (ReplayFast.packedGroup 6 0x37640348289062a19e430c86e70da9376614d8dfe9b9301146e44dd187563ae46e883ab054a3cf46ec4eb9854e55bc3998eb89e7b1ccc6fb4e75a686397a6f7c3ab1b9937760dc81fe9b9318ec173826e875737bc7388063075637246ee4def87560a6473a43ab8b22165c79e81f700ca37bc1d5855d1092094410782110126008a726c3e5051937be79e81f70b22165c7268def26cd4a5e392855ca50f04ac2424f3d9e7a497e007803b0909382e10782111c15492610782110c2a008a79ec0651e7a0274aa084cf2a853cf631d826f05ce0194242422fa52e4cf2116c22d045e4d2a79dc62b06ca4eca798c29b05fe07741c79413253609f278fc40f07fa082c10880d701b601141764f1b825e4dda78bc20f0422094403880229e2718b401c929904bd3c3614a80809deb0bfc5394ee78b8208da764cf1324323b0a762c5ab08561d3274fc29b1db13a3e8e684689cbf01c492f4e4d9d0e0a747384e1585360ad47644e118b36164427a4dff85623aea42ac01b0c9e38fa35cc3971a111a4e42a81648a8712146ff81190246388402f8dcc890b150c24286931bc21ae2705c60b004537ee32393d88fab016c3ea4de18c72010426984988d731ae46f0824f04a2550c4a04de1890a37ec01e80251bc255546ff8e791c724fdc3e6880d25e63a0a6fdc211041e008a6f0ce870d7355e4349c5430d7237ec349939b1e191a4e242869304a2083c1088de11bf6103c1fe82eb1c1642541548c4c9bf71b142a18693090a094478b86b927363844207820f07fa084477a8033004600fc01e82eb1d5a393416a862d1bf6335c2568f1e9c231ae42a186c52736384235cce8f0d723c4c35d8f0c8d7312143498251041e08446f084850d263a3c35c840f07fa1014175925f062a397c0818e148d7337247058e5f05aa1ae2747c4850d26103c202865505160a3474783149c17382c16a90949d1f10142059367099e4ca46f2c3e5037238226eece6d054a39d2349c4850a86103c2028de51bba1a4c1888c5d2a8637ce3178de98ca6133c336469389e61a4a6eec6931cfa37cc6f48ddc9be713cc6f98e319d921aec7684df386021b147984ddd9ce20c04747469387fa103c6f282eb1cfa12142a18ec50d26554490695431be60b5471193f70f9a20346ee92872a8d37760208ddc9c4738c417f8ec89be73a7c17f8e228d27103c1fe8de505d6150c6f9860b0c2a1a4a6f9ce7d1d8a1014207830f07fa379417584850a863c5c6f98ee72a86311416a8ea5095e3ab2773c59b0b223b9a78bc20f042201040114df39cfa3b140938405081e0c3c1fe8de505d612142a1859b041e164410880231be6550c773d20d09e937ce6f98c5a9d8b103c1fe8de505d639f42a1859b0b2213d49068e5f8d8a38426f9c09114a137a62a1867907fa103c6f282eb2ad537966e484849bc300fc0114ddd841e084449780229b9300fcaa54dc586c2311a242d5591d0e150c9cd8484942f094471f44859b8a55ec2078591080a165c24283a924be4c8c1d583150aba4eb46e4953d1bba3c2472f8f1b0a96077c1f28a169bbb16442cb855d1d8a377435e8f3a9bbb2aa42a586bd1cc537262c885970aba3724aab8de51be6152c55444859bd255ec2428dd51bca37842568ddc9bab375477884b11e11375625a84bb1dd91216abd84851e3a1af479e44859baa37a4108820f1b8a094401180252af612147768edf1e120ac4a06879124364bdc3968f16890b37546f48211041e37141288023090a1af477d4485890a3b1635e8f24890b009435e8ee7056250343c8921b27ce121475980491ca13756abd8dd49c930bac34a4dd59baa3782704c717077137be395855c9bd3371433093109bab1af46f74dc59d8a382410785890b2e08446ea824f2492008c6ee80491b8a39246f24dd58a8637a46ea86790c5e103c1fe95629bab3b147048dd5081e10141888def06023172762ce091baa37a43298543081e083c20285890b2e084414c95451bb2093c92493eb1bba371429e8de50a4a38fc1888def0602348a71fc62f0816165c33c86190e621cac36a4e099bd255ec10785890b2e0844a9e8e0905360ac4aa28ebb24924fac75f853d1c7e3b14292813b154d3826abd953d1bd2150c317941f1c0a015c704957f2ae202043c791d724324ccc70c4e09a83e55ec70584b12afe3822a0fd41f1bd2194c2559566a65f015c9979218aacf4d842a1541faaf654f46f485430c5e55fc9998027041e0844a0f824f00460124ab3805701021e443c7921b23ae486477d8e51090a3c92a0fc0272b023afc74f941f24224f9aac0c02700ae02043c8878f247a475c90c8eb3283e3beaabfd5611bd1559e76186bd1da1558632993109bd355ecaac840f041e0ff41088e111bd23c34764812305361af479895671dea49241758ead05aa558452255678d7a3cc402b829b0246009c25880810f221e3c90d91d7090e17d441b9566aafb04c4523557baab255e474355758c5e194caba55798ca6150cabbc62f2aeb132c33655738c5e4e643365571804e00b4704556f854e0ac475047c98f920312ab6c3df070155ae3178690aad35564743556789e638c2ab2c63b0d1d558e1758696aabf557c25b84bd1dd9557e6f084af1bb9557635d8efa9c5f014c71755598d7655642738e8eaab31b1473e553d8252048c70553f78552) (ReplayFast.packedGroup 6 0x143e23f850e868f09341a342bf84960afa3bec24b0ef91dd612587748feb11f43fa44db88fa136a3efc47d0fbd1f8623e87e09d0f17047434e638892398a4bcc42b12f125de2e889768a73019429c4ef180724f9a776c5a729693b8e25a93048c5300dc3144edf886e50d276dc5b128a53b6614e935e9da311544424ec988620892761c5d31ca1134631e84d09d7f01349de484980e22122139c04d04e53ad622791cb11063ad275cc4552a493ad62e08e87046a1bc40c7855c9d6749049a682ea9d5b46ec11380ad244d3aa60bf822883030d240c0956c9d4b170443b91cb110608dc74fc30329bd3a1e22787569ce310ac2d587b3239e085ca4091e09cdb169c0ad842b042d398e2de94429cb3171c22e87629cab17048e58883046a0e4c3ab4e5188be04441224e478b721772722c1810dda14fa71fc437293938ee06894d89c6b064c2f04e318e220ee2707c5b70b4a1772706ce0f1c1a1672717c1c526f911de23b82349c5b13d42c285e89c5710d41124693814a00bc3494e278b7e065411a4e25820204ca711c5bb0bbe213c41f869b23964ae4710c0e1046d387e2e98e198202474a708c5dd1c0f49a43ab4e058abe47ca6fec5d508c61d8a6fcc5810b161bb4a4f4dd5a4ee177a6e8c1b108b60ed24bdc43328b60dfa4bcc5ab043125de354870d0ebd20ee22b8d828eef1a8c30c459b88c64d921d0c63725390e7e1d083f3073d150e02b93ae8a73133478d44d1809614e2243c4cf27090eae1b2826085030e3c140405180a2373424383ab00be4a1a1d5c3ab00ca497c1078211004610141289535126639c417f8e20890f497c03292ab090903b631680ec8817064c72a40ed8072121a042c0390c5a097a028ce2d010a3a2c41d83ab081e083c105840504221ddc2688e231e2e132c274830f09ce55444bc802300a201bc07692ab01ba045416682e71ba103b6202840f061e55444bb897b0816150c04087910f1e475c3cf859b243238147128e591db203b439983b51a05166e2cd85910b12165c70c8ed11c6a502c7314777810a1ddc924883b1d16285e317868e8eef1ddc41d8e8b262e021478b83ab081e1014028806b061e285c6e48dd4942f006c329862f142d37566ea8df90d7a3bb4764802d2a9937e610582111d663bec7568f128eef0eac04284850a860144745883b0c5e01cc20784050ca63c5c037806b262a0c3c09a957101021e4470887771c0a37f46fc8f311c0d1dde2058405076a083470f8ebf1cb2389423d80a5115228f43bb8a8c9c3f389c7158ef51c3d3846242801b1d1638fc7084e279dea389a715c40508160f041c783b51519285e33c86b1142e1862711c02b005a082c10884d12ae2388c7524dd582524bca6e8ce791e2639b2076c0a501d9285e2c884050816165c38387630e5a1b52243c4872422097a268c4d125fd0216007848510763a2c042957500ae194c0228043008e009400a8e8b0c5e0eac6ea8a171ba238ec723812901023c4c3c782cd23ae48649068e509ba3011c6ea8057008a00941d58e8b1ba21e443c7921b23ae486471581291c5e12247548f251e260b349064e2f808a3a2c316939b1d6538ae84a93ef1e113746040933d02523c2250bcdd500ae0eac7458e451d4a3bb47788dd102524cf499794050f1e3bec77f91d70cf218643658f030c9a20dc2798e2a810b20ec3298e8b2aee0212418c1e510610216716883b001e12140228043008e0eac04281291c5e1ccc78e40859076003c24280451c5a39c40238025075638c450b8e8703ca02143c8921b247a3a7c76d93ef1d413a7e0078485008e01140128e9f1d4a18a475a4e9f875628749f48f071dfd3a1e7788ea91dc638e63169410943b18b49ee4a019402282c0ad8a229403058c0ae8a00942f165c2c4800f090a011c021853d0ca60eac745840f0416101450b93231cbe0c549d68a53143a056c0b18a0507ba2922718c00f090a010c71c4e2f9dda391c84a8edf27923c22716c83b0956194c9b08e8a9ba30794778483b80e63a2c6e8883b09564d3474384b72abe139caae483b9d0e3744745820b04221b1441d8025005a00ac75c80dd1d3e18e49f8483b9c5e1b1471884e71d86015c1d584e709e638b408e954d107538c671786c507564a64aa88f3d00a638c4988c11d010138c63c791d7275e38c2717c6c51c5e4c4408e8f3ca62313cc27392f3823a38b2717cdd11e2e010c3628e2f1c8e1aec2738e509c5f0eac78b8dd1008a1b14039820b1c5e1e4491e92f309e6139c84a8835059a5002979c40f080a4a6418a8e5ea533038479e4e2f8102021402981e51c5e13cc79ec6bb0b3616442c485972aa638d275ccdc91d493ab616680dc9d3f0b9c84a4e2385ce037270ac4c525fd37fe26292409bdf488c3a64dd9a42a1d326e8c48500d601c42a180730756374471195511bb201ac25084e7026a293a6ecd551097a139c76182ff1c593746202848500d6103c038830f0a8601ccabe43ab9d160eac6f78e151ba2372403884849ba30ad41538eac90ab12ac92043ab9ba2372424283ab1b9a21540388dd890ab1cac42a8dd11b9201bc242485590aa0eac6e686551bb21ccc74f48559ba23724242800f0c5e09c41d58dcd1bfe1ccc42a83df1d3e103c2028069062a0a226ffc62f1ba23724242800f04e20eac6e6824f081e101420585970772)))) (q (q (ReplayFast.packedGroup 6 0x580c34d94deac07111c10491cb11063b9c1ca80e10fe60ae418a5601838206ec01155ff9ec201b418743958892170474383950469570e021804507053d86ae1831485973db47b182971ec102ce05982caabfb14642ce55fb8f5e07ba4f2c9e5004552ce2de86fb1cc6158c286819729655026afc940906f950a62e0844f2396220ca1454cd88ba5332afcc37d0c7e0e02afbc45b076d56462e99590a62f0d2498b44778b7e158c23b54bf8f7e1ebc0f5427b91063a1a13cc27b04f252faafac067039157ce2e78244a9cf1daca7351e9a3d24782af8c45523a557be222844d1b0157b62e991dcabd71e2c4454f8988aa47fa7c1c7092bd53de67c18f79055a3e22adac5950b0e14f29d7d5b5275e3d92af5d5eb063e0c9462955eb98c20cc465855e98fb611a2af3c50921c157862d495e0a55b4afc00792acabcb06bc9b155e38b521074af0c15b042d577e14b90a4ab8b017c031830eab871ab4146830ea98306d4a60436f88120dbc17653b3a766570aac1c43304ca569a9d6c5c1089e0d241db95d50de2063cac147098e120d04ae28453275957762c695db819602da9d7c2b5053644d27c2c2991f091c26ae2870908ae4ebaaecd2cb26c556ce21591ea8e130d04ad98d908a2f145c38486e728bd56ceae2845508a20cfcad955d784ee42d223bc50d08ed560622785c12b02537aae2c3411b220fa4ae251c9889e47229e8c42b27a157169ac95c4abab0d241da55c58682571468a832506825714641559588565652ae9c1db1ea557462e995cf8482019c8e955c587d25712ae6c43302fa034c110438b812e0e2c01e8220ab9721dc4418e62871700ec04b430587160c12ae4c40905d557161a095c4ab87570c68a55c5886611bcae28d14ab8f00ec04c55c5886611bcae1c32519055666acc8f8cab83221c73155bf80be56ec04b55bd80be026caddc011022525de29386928ecb17444bb87770ec956e62df844f1cc6068cac053ef88964fbaadbd5b705560a7c84755b79ec60a4c7b055b5ab6a0a8414f8f6cab6b42b415b8f62ab67318463d8bdf194211149f75433a1ca439c35990e28eab10aca1991ea86db0db420a4305888a0e441828754ab5b06c4ad68dd0ab63054410055afa2763e341559110a887174c120944323a556b61dc865f051601a411e55ab8eae39c444355a986921c441db55638856558aad3c03b05d54726160830f2412038434d91c91dcd569600981ce8cb70c54187865b2b47018c14653ef8d424fbc8e4d1c929bd37f63888dfcab43149c3a5559f8a464582acec5bd1e35566e2e0927a9c8b144472255999f020a5c7d9558f869255bc8f787412b1d565e21e83cb08d156568f591e126bf05449af52a1a5421b8aac9c41f0e951c7638e8766ab2310041a592cb23a5563e1a491ef08b21d0c943558d8b962122ac5c6ed07055626376817b0705195e32b871ea88706a496542c98592510a333c4630baa199aac3c05f00ce07f2ac2d33d1119560e7439581a39208d2a14ce87285208d2abfc255286955b6221956ca46f537c91b8ee6aafb06cc761557ba40e25e29e8d1cf0f6616ac4bc874d01721a0c9e841118d5e0442ab1d1cf0f6610cc2d58e7112f21d342049562aaf3167c8f355779cbe0eeaab8c743058a1052ab7c43304ce1bac1bf53ef8b824fbaab6c877110255ae72a933ca52b06bc94a556780be026aab1c0b90d060bc2aafc7bd2abb1ecc8f5555984ce1bac1c155578e224df2965c10d2595555628892deaaa716ac3a6555186861fcaaa6c44b046d552e8e7874ca5f3043c97c51ed841e0d2c8f655398b5610aca9c8216aa8f19ac085c6eb0e7104160858104aa8b09940bb8382aa874534840838f22d155061e6953ca653039c2259328aa7b09dc8525539a40e4782a82c5d523b953ee2d9859ca9c305b40be8022a96b06c476152c1886a4b0241ec43f08822fea333c83d00d2199aa58c0b912f152ae32d949f80da0a2aa4ec40907f6103c9cf4b3b9676068c56d548588120fec1bf4105820a008aa40c169004535f658f8d7d032a3062a31c5a70e9d517e1a686d4a8b71a2c67254538b562f0a088c46126fa0b040888ec324620c62933c70f24cd510e26e8680a86b0d2c011535f8dae0e1238dc71b26bd507e19d833518a5504e18894010629504686c9095052e42a2a06c04709ad502e8dd93f3044d4e7e8fc939f08295016220843d18315006034828ca7e7010c06c53f1844e46ec02192baa7df039c11b53eb834608c29f3c41523f20b1430c53dd9d1e49ea9e4c04709394ef600e81cea7670cec1948c60a75f0d049d6c33f19054e16031921ea6fb17542318766a6cb1aac30c535f8e321862756c5b11d594d2e3889330a68710f48fa533d900611a2997c1510dae1502994c5bf046d4c5e22d8414a62b063c0ff4edb886a3b6a982c1a30b7e08d2979c17b0a814aae2d59514a53347c42d592072a294a1e30c8715050e0eda92fc68b21f5492636c930c8e2b1c2c38a8618a3e710d48dd4f3d8b9613d2798ce3b296120c625a8830816b082c05a4f25883e54e2041c057010515de259857683031bb40c04f1d8c7a125278dc44d295539162d88e449c0b16dc70243ab8c560eaa78bc45d29c13c4e28c95049e131444a7d4f078b82518a781c43529093bfe211945e9df7015c9f94ef580624f9a3fbc47f0fed) (ReplayFast.packedGroup 6 0x10c43f58e19289257bc2189449136a30d469389b914ce0f146bc4a67a3d635e24dccb1f0b8235e41a2833304ee2bec0c983990fda222478d49b597be31ec6298c6104124e823f5c0eb2dc22954533825908625bc4b708a670d161a5489547e3a99603aa3bdc0d10442487420182eb06cf0bc4024948881d73554b0694bf1c3203ac6508bcf18863604b6383c506ce1f8c3bd947b167d1dee1a281930ef60e623f1c27504ee34d422994b88ef70564211955d0fd50d9ea3d8ca119e209646c08345078a386462196c7179e108cb6f96af167e114c081815903260d9cb3e87e281d703ac3bd960d297e26d4229810305824c8c18749b596d60c9c5c8477b81d62dfc1998b6a81d751ecb2f955f2c1a52fc70c8b1f2dc203aca41832717f61dec58640eb859a26d44dc8c1901d65984685565fa8f6557cb0694bf1c322c7cb7d83332cbe2faab7dc333198d5abe19383331961557eb0694bf1c3251ec63d8bdf08462ba40ac955f2b354e862e086a1068a5b149d0565f8ef62beab1fd225040958361f180a0a97f5b84555477b868a0564b06877b052a52fab06c34508460564acd963f06cd47ae1f6965e8ef7113c0c9960c81d71a8421194df110e222c3d987c112f247ac77380a502be054c06280eb0ef5554e21587b3239e25e4aa980b92d5d38662e984551c315836b06959aadf3480c3a6563b8b5658ec8f856f78c6e541ea83868eadeb0d14b6256f3836a0a141dd56f1a5a650ac11056e9967641c258fcb1f18e22ba41e38c7a9afb05d41144b3b967635f2784c5b11e11586e2d88226ab77017cadd8098abeb5ba4afa4b3bac362ceab1ed63d18f631c41e18c82addf034cb76c17104415bae2318dfd062e073ab74c01d0032044ab73c29321295b9612a80210036072c1df44798ba2139c23c56e38de2526e1a2844729355b8619f8c94adbf081c1048b54adbb1bb4a3a565f84ee597ca4b913aadb7068c95a56538326594a754c5b1086e034c754548d88aa5232b6cc4552769598e14b8fa4ac131124b04553d878a54f23a4c4592cc50d6612c90a285a31084168836106b21d22a5fc4490b82064ca5f8234adaf1c5c0e556d580920baab69c5cb1d695b460d881fe9d87071476156cf99fa0f0c68556cd883e1d32b65c0472575579696595e500455b2628c814f081a1672a87c15d2a1d5b1e223844f1b015b1615d84210fb95b0e2189396ad8358bc79e56bf802200740c456bda122593eb2791eaad7713ac42d56b9803e006c08956b788ba1744b5586a30ecd5ad638792f4ad671c443b3439d878e0e72b58c76b28c95abe34182eead5b108c0ac96411dfd5aae2e886190e361aa43b356a9a40a1ffab53c3f905e15a96369851906a95986229842f2cc1507e227941ead470d441db56a188b247229aac58126a9584e2219612ad3f133404c46d58a361b52b4ed6910eb15a6e8e58883246d5a6637085a702ba5172b4bc3c706cd58262de9608ace747ac8f081512ce5595e8f086f12cad5a56b2592071dd95a462159690ad270f44af48efead23221c446968f86124cf2b46c4eb0479524e22a9492ad1700ec06b46b18c0a1ac2b44c19725695a1e1a783b8ad0b21dc3d8842323d60d748f048338df620cab3fd1cb11063b9ca6f80e12cfd5a0e16987f2ad0316fc6de567f8d360c62b3ec7e90fe60e6415c8275061d1c7622e871cacf7194c30c567991063c6aaf7d5ef1a16112469a567788ba1c44b3ac76b0ec559ce36b91d0a38b11443b587112389594e22387e923960e64118827501c20c3aa85c45d0e221daca8555fbabf61ed2184c42b2ca502ce18480b2a56b112437d92b51cc559c6175966f8c765992b36c285061d59ae16091f705da59a602296678c6a09c2954c3510dca4aa2b32c03f04e1598e8e588832852102491b56618582481444387bd246d597e3509172acbb08d42a58756aaef1c5c0dc9576acb718d417756598d6a1d32b2bc6d70e6d59560dc9344aca71ecc8e791eb06c64782b28c6310ddd500632a9400ac9f0d948f0564d8dd21cf2b25c4230b52058c10b54c58b56058ca6256498ffe591e21e8468a40b10ac2d587b3239e481291bc44f246d4c162239304a40b25e4902874cac8b194438f56438f66085a820c36520814f1602693c4ac831ed43f28366a937068c2df839d293608d2b1fc7e50f7d2c7eb1f8d3d07a62c7ab1fc3cd078a2c5ab1ed63d1a7a0f3c6b5563d878a0f246a1447188a611c2b1dc87f0f163bfab1cc0130032025ab1bc6e90c3158d61e2913aa7af0bc4176804527ad58ce2e08234abbf577c85e5631808a010c1be427b84f61ff29b2c6a526c95696b1595a501b158be24f8508ac5b003c0c2562b802e003c06c56298b82113c11a5627889e3952773c44f1dcd589621a8f82ac47582c01f837c9c13063c7044f8382e65024a6c47098e120fa47c1541f88d24734acd4f839f061c26384941e9f073e0cb10c42d2545587e1e69060ac3b1a5487d52db80764b6c04d4d9b8ad2366aa3bc6d728ed585e31a86310705507ea0f961719a5586e0cb8193187d586634d80e10625585e1988c8284d305f41348382ac2b01b41895613ab0a1d62b08c2c729b5583e26e92bcac1b526c1cc5461a9be113c2e09460ac170df4afc826eac131bec3ad560786921bac3739286a6131d0c98456058d4e1ab430c56039106)) (q (ReplayFast.packedGroup 6 0x148c892497b88c60902076d19f0c6618bc31a866b0c361cac391872712f6360c62d80ed18d236fc1e48d3881db316c393872b0cd618d43178633233e360cbb98c77078645848b891170d1603b2bb9c66b233e0cf46c15771867a321a62dc7230e5619ac31a862f233e25ec6c18c5b067a31a262dc66b0e221c5c391872b0c6a18bc8cf897b1b061bc462d833d191d316ebb8832b066e0cf462d8c4b086e59aabb8d771067a322abb8c4430b7a52ec19e969116c525ee4bd8d829b7f45848b891170d1600e46df559fab3e45b2bb7c55f1c1d25ee19b833d12f6312abb6c7b32b655dae9969323210a0e3c8a9559fab3e45d2622c5b9188a52eabb4c1510a8149a62dd85df24d23a1abb0d7611f415d9ebb38f8105263e5abb3c8492b5d5d46ba891b8aecb26e4a78515d80720a4cbb2915d0f9a148c406848aaecb098c149836122b9381e2dc8e06aec3447c1559160a33f1cac39380a090f342548be919f2ec200e4291887909155d8e27c84ff15415d8684a919f06c245a2bafcce1196e5a545bc575d80c60a2abadd17122560a4c8ac57598f562122babd16d2eae4492baac6350e565d52babc2ab1f5d5d5689282a522d958b600c962caea707749969084a423484424543d9a37245c4895918906c200e49f487cb265a1fc484581e107b15d468d4852323115d3e216971f08e55d362d6853b0b1617b2ba5c45107c611baba4c193088e3e4aba3c5ad23a154ee008800f012658fa99bd53b0d1e1d0c99b530bab664c2c11a57459dfe4c2c7135689868a5a22b08c501250951d61a483dd28e91fe615d87f91e3556a677686e1298554ce2118216a9fb01a492b4239889e08e2136c26b04da003c302828ca8a721ac38153eb87be56a236ac44727d51a9e2d19452830310d40c043ab806a0eaa207c4232a650ff6084961086a70d4c36a42c98d4e0b22028c40f00a21a0c1fe82f09c47113c711422d841208b2a45c41f29f9512e224944a9bdf10dca4542f580ce0bd2593c5a31bdd2c8e5938d850ada2c8a593c5710ad62c9aba1cd990ada2cb2ba0c4491a013e3e20e8f8eae7f2adc2b38b68ae7b16849354ea5887e3a92935c5b924d617727d5c443087e10f46864f9b9f3612bc7d5573b88521d2ab9cc42704315cde2dc85bb17c137666ec85dcab1305dc132837ca2630facac44f8fabd208621a5c16906953e167c2913105363e3a7c2c2b11f095cd62dc85bb0b6e3102b99c5a30bb95cc631e849cac6f039cb1b572f8b7216ec521572d8882389a8e3ce7112f210248e3528d88824a32aa6c0e72a995cae03784a8a227444c2ef57298cc21862b93ccbf2b723342b92c5bb0f621ecc8e588411e9308dc09085de9e3f3c7c7a481231f795c4679e84a894235c445085481a9023d240948fe8a28f0abc14a9146ae47181425445938b26161429f4c45988a222a703ce070bbd5c86194833519655c7e20083f706fd5c760b98204ae37007400980d8ae2b093cb8a5719889e318aa5cc07703e145de25b9176a62f083498b4a11a9722842b8bc41d04315c5612982ecae2716846c657118ae215ac50a570f95a615c460e52b38ada367a1a5c51906950c7e18f8b7506522dba18fc335063e2e1a1d1c44925660e8ab86ca6914f20c7454f570b88a2114c9ab57098b4a16845df436f88660dba708c5b91c215c1e21a957f07020dfc12794e0ae0b107caa45703831e3e4ab80c44b1f255bfe2dd878d04654f3e31d941886970d2c9e74eaf8c0a3abab51c1cd029d0dee920837aaa2f035c08f5481823a04847b4437b8a7a0dec29d53e78ba24df4231932d04814f2621993e6a73b010ca40510b8c724f227e0c03d290202727a2c3c108d11c6622e87192d453c7e08e81191e89121678f8484823f442c08d811f1f814e560d18f92a45307e40fb939c823f045c7b4411b8236047c7a2513580ca00fc04d5113a45208d2885cfe91f7a04947a44f938b76545c11a4f7d807e559a7bdc73f06924e52140c05d05013de67be8f931ef60a5c1578f789f273df415b82a11ef13dee7bd82a3220d3df67be8f9305260aac7bc4f93a26a0a547c94f7da226442c14f8f7cadfb05dc0b492caadf75bec7e081231ed15bee09381291e895ba61a596e88aaf155c27756e982d2053aaeac06700d2575234bc6390d2d291627092bc8637291418d56cbad9614f2a1ac435041648de8fc9435082942c618182ff2161311641285de8637311491b831b189131166538c59066229ba522cc45148928c651896e906520cec5e84a31946628e41918a30add32fc41928bd4ad8f16ec11b56af8b761104b3ec5df245208dab2fcbd107922fbab1bc44b2a7d57be2dd8232a8ff1114a3f431b86360c7c526555f8b06053aa8cc5bb08825462aaec3d50796292aa65c8250af129165228a59065e291a622c33506520cec62254b98ada2a8a9dec57100ee13ec26053a1802e4ef2522c31d0646291291bc3250636297a8f5c88323960b0422c9236963f16c476f4a678202549a4dcc019001e062a4dac1012a511b9637296368fd7116c70f47e388861104621477b8202216a075c0eb24421dec70c84570fc60c5ca3d81cd2dd11f8ea8680ea8ef75b843f540eb81d610c43bd8c7128920c9c67e477b81d610c43bd944919420c9c69a477b81d610c4b7087e30ef6520c3f5ca55064e29da3f1c7e301d6) (q (ReplayFast.packedGroup 6 0x500e1a4960a8afb115c3b5857c92f75bac4bd53eba4ee11a29f1c463062d176e2ed9217081d4bce37692f2a67b517444083f326794f6e3709030a13f1b8484f53a98326405a99bc5e520554c7e762920329bd4bde1ed93a8a47710b491d529388c65492718c34908ba38c2940c09504091f6e3ed8216a4770d241ed8380a423107cacb51f588a20ed28dcc455299d46a6226926aa33f3ddc14a90b4a31713fc2ef5175a1da435429290349a7356dc69c5173908245a68e78eeca2c311749f5515d8de2456e3b88736a29f16e4a5d45918b2217b28a6c4eb0be1450e377873ca25f0aa4148914ea2271154a01508d88a64a4a313c627211943462c091ba9f9b1dc48764f3385aa3f6a769c5bb088e444a765c45f23a539fe125824d0fb9393e2258fcc9c6f10b41a483db1ce1384e3c58deb82a256ca42cc7b5104614b242bc42d08e921562218468909b1b5c0a895388d9755ec76246bf8a461494a9c43a780765032147c6cb051e0ecc38f872124410e961d383a48d6305740ac8b668c3f018c98e407d822e01f230ec4290d16168c3a645e58a6a409c29190308a6b149c29290d08a630aa415290bc827b18dc24a85350a624cdc34786950bca19f42e88771085e3aca091c6790d621a3a019c13d1cfe00cc2628122845b10ac8fa8ec4827b00cc362861e82474904019d12f0066215474640339d121afc8978e89006639fc2738e90806739fc359884d0e861d04127912f0c3a3bdc7978dc90c76384c896861900663b2c32286591e660c040918deb007e01942669135027a09c2091c29b0246015c9f1822c8c3b139c30e463fa5ee2164940461d8822101c30e8e4f053a39ca30ec84d049e215c31f863b225a187242bc85723ae093c35d8f370c7644b47698ed909d238da790c411080e393e91d8e5e9c671b0c7974dcf9ce60a8473b486199121b8463448558e8655921bac04906e921366e788551cf5187e897861e800f217c430884d0f3a001c0624dcf9b9e38cc259824f0e821d0c30c86590d763c9a6e7ce33096612dc24084ab223e373c0328de69b9f373c01f8de69b9f1814274863b0952373c208859907fe093c29c809d016e0bc4011834b04d538ce8978e88827b09241ab809d03aa11ec2088599025a04bc7198e13016e016c0118fc1027a393c34985251e4144be12786351dad44b63a187412e5137fe6f184b91bcd187e30f86591e6637fc35e8f0e9daf1d0c3a0967a9ccf1bec7758ed7071e399a88fd11f1de612bc785511f896612e4777461f8e861d0412786410c3118763a18741049e187430c86450cb2187c35d8efc8c7f1aec79b461d8c7618fc30e86470d823b3a30ec6c10c3a3ce2846c2d704bd3f2e16b8fcaa0f718f4ba35073886208827ffc2cb055e0a8c8474ff5948a21227e7c6a1109d3f3627f80e718b53c36214868b164d316e2dd85a32cf921e62dd8b2687b310bc90240ed81da0f62433c7ff1002201e3d991cf104a1fbe0c691e08fc3118ca7347d182b656cc90b976e8f0b115cb3a47478b9211541204263806a18ac131474580c200f498f4723868229b22fcc4ab01e20f66328866c84fb24ec49f83c3126d09760158f0c845b015c14d808082871c9c39590c681e303c4319862f0c6a1cac391872704fa1fbc91e814322e244ac8c4822d2371050e39387230e56186c31a863301da03c43a2827d0fde48f40a1825d223d050e256814284bb45848c5836105ae097213ec745028203c407686330c6a19ac39587230ca21c9c9b387172b4617e4256827d10ce1e141ec45f9a65a45848c5911f20fa1d1c8a1427d8e8a03c407686350e4e12b413e87c507b30f640a1c143212a139c35b912c87b31d1433580f10c6618bc31a872b0e461c9c89583d9066e021213ec0ed0e8a12b48eb85f90ca205049b387172b4619ac078919f0e561c9c13e474783c20e3c1b083d684fb4cb435b874704fa423427390808e8f4534273915a84fb4cb402e827d071e550c273917284fb31d4195827c8bf3475c328814126ce1c5cad1866b265a03c4319862f0c6a186c39587230e4e45c4895975122b246e484583610dc617e49ed47458c5e1c9c3a286c323511d168d4919309ce1adc8d5448b89f23252116c03927d1050e16b8084828318cc393814123061c9c0a08faf0e4e1cac335814122da03c431a8723005a4494ba991ad282a0e24bb5414181e203b4319862f0c6a19ac30d872b0e461c9c0a08fb7096a46220a0c141096a45840f4918b223e4cb4015907d282a0e241c79323228505063458f811f723e84291808500724842078c0ed0c6618d4335872b0ca21c9c07881412ec25d5c25a97671f021c5c14995af00e20a320a0c7272eaa03c431986350e4e0504152911e8283050434580f101da18cc31a866b0c361cac39186510e4e12b443c93670e2e568c8ae9111265a14e427484e718b63f347fa907300ba44b4019838f060e192c24587d10505050631786350e561944393975b00c60a3438b936681e303b4319872b0e4e45b48b084b51f2e03b439387230e5618bc8b6863322c212b423d86350cd6186cacf9169222e45c48ba84e9265a4d9c29c824700721a1434587470e8a3ffc83d84e70e2e3f3c2458059014a45cc99188070ee644ec3cf87e10286050418380f10eea08b26dfc365209134e684890a5052a3d9262dd11f225e) (ReplayFast.packedGroup 6 0x139c77984b71bc2379a140c63f027a0944896863905021b0479b84e71cb90a06128912d0c721acc7908e5c827b18fc01c8e9d0066104420983ff081a373c32182811bfe20bc430838f1896374c6f38df10966377c31e91db027a20241be8dc71bda37041798c46989700cc208859908260ffc2c78587081a165425f84b71d563ca4779863d23b604f4404837d1c963c8c1798e0d188f0d7c16d8c4690c33b9425f8dda905f375c25f8ec6871f00cc20683ff0dae0dfc6e78407105e374c1b08c4b265a0ed46e5838f18c920be019840d07fe1b5c1bf8dcf097e3aac0158e5327d2386c3e2932d23ae20bc73046b9a4063a1a140c63f007239dc0198dcf1ce639bc94486211d2e4cb414046978786591a321c0391d3a190c020840707fe161c39f806501361a5c23792850ee1190e01c8e9d0c7e190c6e788610e421ae439f8c8f080e10341da8c770b1e16542ae8e671915218601c8407081a3a7431f8643076a00cc6e783ff0b0e16541bf853b18da31dc4308ee91daa0e3c7324c6d8c7e1ae688f84e71bc11a5e23785050ee1190e0198dcf07fe161c20685950e8a0df4321853d0d2e38f4636932d0d711a5e3a285950b0e190c29e8033081a0ffc1be84110e821bbc31b82ed1cae00ec34b8c4c9caf0ffc2c380610b1e101c39f809b08de1dc428285ea8c87010497881f30c850a0673982811cad397679184b91e2137d66fa8ece9ca73b941b08f289beb394c73b46b9881a101c1db803307fe0dfcba88df51c36148c7748ed50d723cfa70dc40d080e0edc7728ec70d723caa6fac40d080e0edc76e8ec10d723c126e2c68b196d312e6fa80331ba6376c203840d1bae0edc35cc2931c3518fe74486b91d3a00e472e872d006610441ff8e910c6618bc17685950b0e14ec0198e850c7e37146258eab1d6e3a9c25a88609b8b16542c3853b1dd239ec4304c4b98960b5c7918ef91e7212d4a0e4c4b9896311c1b08f01096a3ca231fce850066376c6e9863f1b8a37c2742c0331d0a376c1528dd29d233b5c308866c9d0b00cc15382b11d4539ee7728edd096a376a72ec03307fe103472e46b99d1200e474e803307fe103435c8e5d8e5a0dfa35cce9d00723a24243840707fe11bc39686b90e7e1dc42ca85870a7639ec7498e85080e0ffc2378523132a161c2c785eb006610441ff840709d2139c76b831525ca18bc176831a942f1d0c50b4a918796507a35cc3570e5a38f401e85870b2a1c9c35c81f3028a0624243853a8d731cb420383ff08de163c2c3873f081a0ee43b885eb1c2e101c1ff846f00661ae47298e6e8d7316542c7855d081a101c1dc8ee51cba3af477586b9072e152c0968d6906822a42729c3611d2538f60198e531d463adc1b18e3c9ca7394c1b083651c8538ce5de8d4f2d2a36aa714d6951851385e32a95a28d731044203830f1dd638a47728ebd0a960bfc35c4e038d6a3b12406d4f103fd097602b825c807300e4bcb84e71019378635d86c11e4e3cdc2598de11df937fe6ff84bd097e3c2a6f1c5ab1f1d203674886bb1d11190e2c3859526d518fe0198dd305ae37b201cd797007218fc3218e331e1d190e31f86c50c851a5e01986971c063ac234bc2d705aa385a321c6c11e2118fe31f87430d2d18fe019841107fe0bac9a695b680735e5c744863f00661b1484a82a900721aec78a40399dde190c6f18039059a1a5201cc033212a00e43a188350f9a1a3c40686371e323b8c78546439c921d0c3218ef78c161a3a724c03308220ffc724464380ca10442c784070b2a190c77b830f10924d241d4855c9def00ec2068595025602b491480989d9f00cc73746438e7e048a31fd7970c7e3bdc88f8ef700663a9c1548ef905ae10441ff82ed189518febcb8e9d0c7e1b043618f0e8c7f00cc7888eb11e5e0aa4257872f1e5e00cc3a187410c863ce431f86450c8e18641288ece8c7f00cc75880390c7e3c8abcbc7331d39380e16c8e02af2b00f403081f301314a26203840d0de20edc9445725888210742d29725043159b61e891ccabab1164160834923de47b410880512c62008caea966caf2710241fd837c828319440a0866ca46703349195791a0c23d940eb9024a53b18ec94e52e780264b9a7b1c50309ad0ad615a8f6d053642b215ac2b5053a3d8abc7c3dd27a95e3607f9528af171ff4aa452778b4a391c93b977eaf1313fc2bc5391a7222102bc3c0ff08be49d2bc2c41907a211a2bc1d519060649aabc0c5cf1d955dfe20e8854aed71144bb5577d87b6493abbdc5b91e355de62268fceaeef114c904577581a20baabb9c1931da55dae1ed93e49f2b3e5488a82b11efd3e5615282a71f295d9e2278e26abbf566414a82af22ad467e8cf90a290e321c415295de8ff311343fc5761ad3648d23b0c4570ec15d6e0818312aeaf51ac30e575588624eaaba9c5b91e195d460198eab1d4e148c75b55b7882256dab94c5a70a1a0574ad443e187c24d62b7cc18904514bde21692f6add744a414e9110acf71b8482e4ecb81fe3b2ab3ac42f2925582eb7c94dea8ab10bca2a55b780660bb2ad7c44f24d5567e04a8138ab2f114c18783fb254508560a880b9042955ee21382d904315596019841107fe0bb2aa1c43125461ccca2454e7886211baa2ec18f1da540760f1901ca82b03fc42d45db8b4a176a8e6d72d239a5522a06c5a32e91))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e4c488f5879224da45ac32b067a24ca13ec8b5083e552413e833d126d09f6233825107860f3c47a894b04fa0cdc195892f2d4224ca47ac60b002a00843b485c729921ddc644943b0be626bc0c59174916b1ff43ff91cb110622d44c8846707860f3c1848ea313d61da43bb8c8911e93a8e1e082512c523a1c0c786f1077609f245ac7ff239e1ecc3fe91cb083e093c45a90911d4622748638eed2c9e1da44588891117205d479fd3152c513a8e12790910ffe473c3d9841f0b8a141497289910d3216bc776964f11fd22d620f88b51d462642772c5ad29913a8e3ff91cf1dda51cc4ee48b587ca1ffc8e787fd239622744509305116a3a8c44885af287e1cbc776955511613a8e8e787b32c9622c42d696728ce719cc15f4ea18b5a144494b91d09c7b094400d802104aa114479f8e3c847708ec4674e77aaa6592272dd09d0401390e8e787b3084a0c24b2791169c8322d444885ab2e8a113c22388b91912228271ec25104aa47d26edc8ff1c1a27d2482c76927c50e7637d839c92071104221892891ef0d14a6248f184a2095422d81c50e2e0efa475cddb1dd910161b095388463094447682310ed210142d49695131624444d084410b821f6c98583c11cb6063c0ca898926422662202c8f311ee23ac4828eed08320f44a0f8337065621dc47a88ef23d623c2118c8ed0c16185c28f86ef004200540c182312cf623ca118c25100360084481898b1222578c22087b10f66472c3ff972d133210144c481c90326566c80c823113420bfc910896e880b1104644840513420f04bbf49038dc2182c30b851f0dde4172476c8cb2d2a22ea3aec15b02ba23ca206c1b9264110161288c89264226840c7963284771014129824f249a390420688f311da262c21e823b23f23a8c2d5822d1f1e1a0c05c82db05e6254a11dc75d081a49344658e41004200540c1825108be25bc85292d104760bfc7f3475da49a10344658e410042006c3ae48eda49a10344658e4100421014129801b04aa39dc20a84550ebb0724488819320c1103675088dd1c82008400a924d030610141298255081a10543ae81592049218621196928ebb1d74482834510c25a6447f4861ad12240c30580151c7a150424c84c710c223b271ec5110876182c00d80210dae1c8439688ed10c214f42c08e3d0aba23dc22a81c891db09441278f7911d938f6212859f0e96376e44088032f09103630586171c8638f401c840d1dca56d40f284c91bb51d76128801b0042118c3ae81c920c242941cb90c49d771734b5a4ea19c82431a72dce5b078e0f0c4694e5b91960f2c4c54e419c820f141e388c29c83493446583cd126d1016105924d080a008400d820d039200541058183213e396c46788f513120f4c0ac8e409cb7083475088cb12220f340c98e5a9d43094412783c51d760a44750509f804200541058183118623b449b893b02b20f1c7204405880a083484f524d802a008412a824f06fe0df43768184a13f094400d802104aa427a914c25104aa1c5c1db512d86be4a0c0f3924c93ff24a42f089fea23f254c462815911dd427e1da8f3fadae0eda79ccf5503c23daa79bc2d905aa426a795c33f12813ca64c886e113b93c9e12c909e873b0d141ce4f218786526a18ac45905820c541058437082a0d3c1a88e650196034c0114f198d16298a78ad3232eed3c46438892e9e1f0d24aea8741006656dc1d0837e9e17005c00780d69e0b57ecad94e8f9d1e08d2780d2f3248244c2760c017001e3b0277ec34907ba0e02779d4410ddd3bbe2d388149dd7117c4424e1b8ed21c3c70d84e70be13ba620e888711161ecc3e0821902323b9a770c1950ace3e4a76ec10126c53b5622f80ff04793b3e22f8df09d8f16bca644ec18b924a5407c823e9d7b159c2ee4e85886216bca118e8523753ade2e98eb1a3a6573c7564eab8b6e312a753c519037a1572749c01d00325c1a748c5671c1d3a262e2855d09ce160c2f44e858e8e372c7684e7b8b721684739c7871dd939961608e649ccf0b0493a8e65861e47dc94e82ea82130b04065810929b539861f581fe9cbb171c3b684570ec51f6e20e87db2efd39663d991cf2ce5395e0a8976c9ca714fc967853a9c97472c2f04e1b8b9a1d7a706c4431bff10642d59692942f00ccadb8e6f142e0aa47444df18b9222148ea82409bcf14042f84de1888638423bbc5af29b911de0ca847685cb1aa43bb42df85be0b9420a4ddfa7d21b1c3e288690e0537662e892789baf024c04680229ba70a6c90c4dcf805a12c402b955a9b9702b402191d49b8f474c6e0c3f7044d183630683df0692183c302928699131c4472c4c6d80a64c4232cc6790cb2186203ec6cd24b21bba013c053004e01f2632c4430b7a51442aa46718412472c40c87f3046e02ac33887df057d312e2d085dc8d2756cc3498978881b10341ff803306fa1bba439c8732875311e2e884dd0d4613d2003c0070dc5218602084c9093120be1ef924e8cc301249e3422f845e1222321c5a30b72376231fc50d071f169cad442818082125a01cc0391d9d04f609080ee807304f431f803905023c843628ee0850304f442486610502094431f866300721d0c2c784070e7e165415693231cbe323ca9b871717ae1ce475a96070dca21dc6348eed19110a0631f8281223e139c1c784bf096637846ef438fa23e) (ReplayFast.packedGroup 6 0x27d24aac255049e2552494c255049e240c4b589fb1376239c49481970b7e4c2c4aac15102b60e1437689f49143119c11880210036253c0e788fb083a2784450896f120625544b6832f1295255623487fd1106398c46791cd122922864ba8443083a11a43fe88831cc6255419a88a092eb25b419a88b892df1724233823111f650f41208fab07ee27ac4b5c41d04aa093c2d588d326be1f6a4afc8d328ee1f6a4a7c25107be27541dd491d8786243e20f93430e9523fe2dd8e8e876b168c220825104aa17747c98841031e473c1da96cd07ee1a0cb8a48f38d162552477cf371f8a0b64477489d887a10fc44e86b112e123be16b8fbe91d723ac1f9969891db0d14b4c48d78b46564a469d1e908d1102e106840a91931074af495e291633b9cb0c94de914b3ebc84281d720a92276220843d122922662e185e891270544ba3475daa921ffc3d995e313b91ac6128825308be1ac223ac5b90eb111ae2b68c4a88171cfc23191f884fb102c13e88e088171d744bd899486d30da41a0833711310da6452833912b10bf617e894f066e25d217ec3210656256206ac0d507d2028420583f701aa095412783e906fe114c128872d10e22274190893281ab11ac205845308ae115421d80d508ea0da44b689531216253c4b58425068a08242e085a30e9621dc44187f305fa1d621b4c42908ea0354235840b08a60c844b78933130a0d1412c83c506d2224223ac40b08a6114423a89549123168cb9d446b9122102c229845108ae10ec2358893041216ec45889a112da26ec4c3842505760d143ee87bd28f649ec47348bb8b765532458c89308d6102c458947b08a2114c4b88455003600840e488c9032641c2458c891112616ec78d889308d6102c228888b0f8222c44c4947b2b36232a458c40b08a226ac44587c1110e0824205843b068a5b14a3d959b1189224e2058455123911ae205845308aa11ac4858321121d11ae4af840b1122114c235832112dd11ae10486d70816114c2288457087611ac21489bb130e0d1430e82bb251d11ae205845308a211ac23ac32112e111ae2dd8209081611ac229843b0c22182c23a861d10ee220c3ab8e630de2260424f866d0e71224606a840b08a625ac190898488eb0d1421287f88817102c1ff84751126102c30a860b0e661a44128824f1d1a4a2c73782d7125d162e1f4846e88db141c34c440b8b161a2c44982530036008412a846d07ce470c21688c512aa1054106890b0392102a236c89304a609542368415112211d2236c46d08620054010947b0306447c81a48938b1611bc20b842d0862224c4a9889d014223bc1288255049e1dbc3b5872712d625b41db8955089216e42d58fe7110e21043ac86b50bbd2276128824f1e21224e345858a91231cccab446b181fe0c3a2f9d109053a44822c5c9410b161854305825105221a44857458b849e18543058691213509f64658163117508ee28092c282271714a2040d584621dbc06a94d10462035424d88b104fa182c00a80210c2e093c0c1823b0dde044c46588c511c23c9c461423b8936182c00a85ad2882162c24c853c8227008400a81830c16185c37781130476235a24dc507258508ee3058015003612ac03d809d09362632089c60b0c2e1bbc4a189370d624f6a06ac02104fa0054118823b0862060c3b7860b0c2e03542e48ef3288217b42f98113119622ec47081631121044e7ff899511fe056444840d5846209f406a83e31c790356010801b04fa0724118876f0be222c400a801f047610c406a83f70c22094c04b889d11263c7c08984eb28252276118876f0142008413e80150306182c1288617049e170ca1f87fb1de6160c2f9855d0e564a2c4a1893711861ac499b423b916208c43b7827d04a20054129801b00420954127801f28ca22740c180d511a6160c2c085870b12105422a845303925ae4479855d04761cac94588ed112908ee968823a91e708c412988d30b1209542c3841508aa114cb5c88b1002a007c44e80d504fa006c44988ed812e3c7a469d46f04612276118876f2031224e118876f04fa22744478e41112522c611888ab885e22d2118c27d1e5608c4452947311a6262c30580150042185c3778189213a2722448cf29206108c61188f2b115508c6795827d0c160054010861703063dcc37788ed112222c4479899502b608c4a1e832b12dd22c6458815d12f7056447f48b18036008481886e11bb61da4644897b039226bc9d489209123227444888b102b24f6a7b9cf2b04fa16b4a649473113a223c4488e0d11712756128801b004209540e595f7039d22ae2d792e5115526361278f671e9a4b547b985291329235e00a80210312182c30b86ef11ae26344ea909d82ba4f6a812c5af2c2122d630a860b116940662e285af287e082c13e80150042185ca1d8189108e14748dd83ff086e49bc2ce4fff8eba4cda476c27d11da23824bdc01b004217244bd427d84fa250480c876f0676270a165cfff059642b414a9098a03325042f886110c16094412790a3216a0a5c14a90f5277e3dda202d0a3218e0d7c2024fe78f66473c18496bc9ef30f0c73b493f886e22d6347971484fb22d413e91e5127d22d6455827d116a0fb44e148b58c22182c128824f116a02543368870916b08149728015004216b42d7818a84fb09f445588b5067a242245ad43d1169)) (q (ReplayFast.packedGroup 6 0xf2c1e8893b05a624da1bec0d5112a0df412782530f9223ea00fc4610829006e00a801b0042007c7c785a513c90df61278253112a1f24358833d04a2554c45a837d0f7a0fdc219830f1322038444988a1113a185a450c6b104a209541f292c9121225240c795ee912b0cf41a08894912710747bc488faa92554c3ff47c9886e5dd206ac0d512b20cf449747ad831e0d1495a475d9d3e3b9a3aac457255d00c601887c904bd185e48a96c7136d18461a296da8b2342c47f683011fc910e614882a922ad102e94284e92a4d0fce27f8fce876b0c1c86e438587ca55da1b9c55f1f250da630a8ef685fb056478242d388660f7c926427d88560f24234423191f616944c88251002a0084127827d046207540ac886103064084811844105222422118c27d132208c447d841d04a2093c17e836912060dcc20688e71fce1ffc16943739206144420e801500420f041f2846911a6060c45f88e70ffa1b5c8e885811d690da675d845d031e06e491488bf0782110447f42fd84fa094412a82fd0e221174b7283e5076d0bf613e88fb1322061420e890305fa239c1f2836908d20f3c4a54369ae6a169420e824f0ffa1ffc40091cb0f66473c41289ff0bc6593c2ef818f02a213dc72d42fd932223ec13e8903030a119c12782d30ffe0bf41f287711c850b4eb48914f0de21074128846907820c241e783bb0f7a063c2f0890884fb264447d836908b623c413e82fd05a61bc41b988e708865a448a743739c1a103c4fd83718f66210474842d384a209541db83bf0782063cbbf88e713f605642b38f0484fb0da4478845b132223ec233825104aa1c4420583b7077e10e41e0818f05a6212c13e82fd8ffe1ecc20788dc84fb169420e824f08d20fccaa987ad04fa056474896ad03d60a9c4a242d38f72103c13ec33d118508c630586170dde23ec1188021002a062c169899505fa09f446585e30fa21ecc4cc87ff1082484423589890b7623c448842fd883a0bf44888369131210f41b885e30f661ffc47a846886e30bf44888369131210f420e837111a611a4293886724ee16dc4d0929313310dc617e891106d23a8a17ec41d04a2093c22085bb10ce11a41e0893705320a9419783c9221e40dc4a989890a4e0ed2169c021002a062cb4a82d305f90da6128825507ca374217ec5a504fa23842f188610f66110421e8841124226bc74888f113dd0b4eb4a82d312860f3c17e83cf049e0a4484842fd84a2093c883904122710b4eb4a85a5083a081c12783c107ca26bc21e9647068a08b47c787fd0fe60b4c73b89648463182c30b86ef004200540c5818511f60944127899f13e61b840b1903f208a41744a483cf052e413c3999058830b119c118818506fa493421983f708ce0bf20c2c37d06d223ec23383850de208c41ef8373119e10f4233823107be0f0420e801500421d7446981850dae0dc21b9c3850de20df41b488fb08ce08c41ef83c1002a00843ae818506e21b5c1b9872f2a721d542c88954870b18441be8369070a23ea2c8c5c300360084482875f03923a221c2c46704620f7c1e0841d002a00843ae818506e21b5c1b9872f11a63d047a1843b23f10dc6233823104aa093c1c283f70b22119c1b882308ebb119c11885ab0b86107400d85ad0a221bb48e88e590aba054491687ff0fb62414b2389ba8e4b1b5c44945e9a9d217a2308c37d06d223ec23382310e1e1c941b8c3c10c220dc419e894a86e30f0422187552efe232421983710ffe5d1c8e791f112c918464738755086623121bec46704620fac47d84670462119c1be83f708660bf22c8c769062d11b6219837c86f30d04447436988da171c47d8467002a008412a824f04621da445088b90ec60de41b483c10e4a50ec0c283850866107446283370eba242a1b4c46d0ed20de4a3c846704624934219836886f311b43b485c711f6228445c8021003653340e9873f0b22119c11883eb0c22182c2f8820303fe0de49df873c8b2347e42c485909173119c11883f711720fac1be48b987ee119c11887690b8e00540108255049e49342f888b90e4a0e14a1d818491731da42e384e70ebd22862368769109b037c8a6885a88db22e4233823108da0f04426924d086623ec46283d5125e0cd418e8895126650f41e58909114224ea462c8c5065e230a17ec25104a60bf4a5b8368917311b442688e707aa252a426c9eb11f611b41e0884d1171249608088f38a0a21b245cc44308ce08c41288255049e0df41fb843311721b5c1c181512b661ec43dc888311023b1449483b706d20bf4479943d1cc62492494c6110c2e1bc438f875728ce16f449248b988ce08c41be843323c221fc3c589790c2a182c127869106d20bf4a1e8f371215213622183c108ce08c400d8021045622840e981ff07820df41fb85c104a2094c0a895b30f62220c72a967f1e3625c21bec255049e0dfc426837c9143170422185ab083a094412a93ad11420fdc37895aa9143094412a824f117111b647d88a108d922e61dd83b7031e0fdc11a837d0f7a0544b2148a188ce08c41f584670462093c45089ea88db119c11886110c2e11b438f83df13d6119c11888fb049e2286221841d0b56257a236c4670462253c47d88a10866119c11889290eaa239c23689fa8eab110c4b5446d8b9226ec4a5819712aa1d54782807500f6158c45c89d908da) (q (ReplayFast.packedGroup 6 0x4849d890de810b02047ba825d1f8e00ec02d82ff00ca0a442a190df0d8a43cc310827f010a1f143cf813d01461b0c87c9105002a18bc396865906a6008a13fc2cd05ae09fa310d0df0d7a43f22a1c0811eea09747e3803b00b60a44273812f21fa192c90c87d3247a021416680d901461f5212ec62d05220b5408c8031814a00c2040c08121a618b4015829104ba3fbc27490df0252373a13fd20d21f1097608e825c84bf1aec362862121f9020602b829104be43cc04092191db243f42798fee810300ac3e991d7247a02049fb862709563f1c9a690f884bf00ac02b8291098e097c2a18fef05fe31b43c8878f247a475c313827f21f217d49a693df1f8d150e27484f321be1d4c87e425fa1d612ec12f90de84bb0bfc14887cd0c4e021487c82cd0a8643cc906957521fa437c258825c8a87015c14884b70a86475c04047cd80ae1f143e691d70f2a486463690fd0962188627390de84bf13a47f7829127da3f1c12f84e721f9097e32593d8810300ac310878f0f8a020419c825e91cf0194264809a8ea704a412ec25d25362312297c5a902c614ba338c0f12c9917e639b85f90e79152611f823d0b0237021d0c013001e073a1b8c03f268d014610794a900a10c5622c953505820c3c14283a1062a49d447389090d361d4c0288415085e1524a1e8e2f0ce254a4488891506e22b8c570875b15d124565b08b6b0886168cb9f926a86e316ac1b88c6718e231bc221856724d50dc62d58e0d1dfe320c1b88c80922331cc5b68ca1193e2bac485c371081d1d6e22185b92d3919c6a0a854988b254d4160830f050a24241d0875300a21054217831524ea239c34d854917aa319c5b094ad190a5604642867115c6113c2e0818f07721bc43ad88870f664d4cad94671889e17042d581592e8a4c2c7048c808a93242ca5684592a6a0b04187828507420c545b284592a6a0b04187927511ce0a14484869b0a9211041c4958129be50a444596910f621ff43e08935127225e4ad9977f1dce029409f802f03b20f5c02c93868a9316ac22084592a6a0b041878285121249d44738c732d2a218464d8aeb1bca327c2a49473194115262df85ab08821164a9a82c1061e0a1448483a10ea6014420a8417059a0bdc47d8549295e08d22a4c5bf0b561104a9c930b042e1ec43d987b90ffe210444084691c1e3b141ad85490ce1242e22c953505820c3c14283a1062a49d44738b4105822f4c22c9535061e0a1448492750d3652b45f084431c1a5a4456687591bca16f45ee475388b254d4160830f050a24241d094a9041e105421782e3019e032418a927511ce1a6c4858bd92c02166c1dc82450de216d45b29553110e1d4c64b490b98fa11046358b650b565a544308c9115ce05ac0d581fe87430ffc50b83ff08b21d0473380b92aca49d4160830f07421a0c01987c92a6a239c6fa86cb16b9242622c83f9069e0d44a548e6691cf10cc78748e1812a080a129c25315ce239c63c83e511c2325c2d185bb12121b5c485883f10ee23c2485cc9708ce175c441915d229d2426ac988771d4a1d2462e49038e2e5952473c8e1192e094c57395b91926168c473955516ca10744819549078631ac482c49f1e01240e28887fd0ffe3ad42c08e5891cf1b5c3768c6b083255b4ac948e184a62b9c2d185bb066e0d046268a5111ce31e422e83e50e2223ec2f0818f07720fe420483511206177c195884111c231749028b6492071c444a085d70916321cb5b80950cd623fe2468f6291f71ef48e591cf107e23c6b6686c30bbd239e2d188e70bc23b4c3de91cf0d865b32473c18f03463aec64942538b46110423385bb11ce23c42ee97491f2621044258c790f66200cbc28c6b069223ec010841d04a62d9247dc3c103b24b042f18b6491eb10743fe87ff23961ecc2f081db042d23c62b88c870882168c770849f1925239e36b86ed18d65e143ff91cf2b2518561ef861491c338ec6f742df80660b7a46ec4192cd9198601986608cbf10b48dc428f8cbe0a3a467c3c72d11232e01993c6913316b444c48c580ae374a206c3e50819230e2e78ea688e310bc23848bf80263a4a45cc4512ef922d62d6945891570f7c718426386ca098a11cc5c104710b4e20182d2914300cc9e6489d8ed2322244ac6352cc90b4616d82d0860b0c1c1824279849209e2447c459250d1ac6211964e8c2f4e84ad2461588b2581a305c5bd289511b622e96aa86fb0f7cac74379855638e21b4c3eb2db90c5e1f191c484ab0954ac842d388225272129cc7d08825e1476d8c6a849f1d243fe42318ffa5e120c2c4570ed60c5a06ad1311d7e4bca010d3eb0bb9006e1fb8e1e802b0354455801501aa094c12783692e2a0bbc8e08417086e270c4c880b911f60614010843f0036081c05c8251049e25e43d887b9110247841ad83610fe60be48474021830a23ec1278985112608c44b84015802a270c45580d4802b035430a860b06fa185c00a83c108da26441e783d111850056358801507ee10ecb8a86830459005635882d304a6093c2d580150d063b1443f878b12f202e4175843313223bfc1bc401584a60944188821308ce061400a8021049e0bbc8e080b9030626444bc87b91102478436b94ff25ad1ac630a860b0c2f24fc47d42d384a6093c3e488fb049e1074169833d111e1ac448442d3849e094c3e4833d1186) (ReplayFast.packedGroup 6 0x16fc104847f08fa206c40b88230f1221fc2a8854f031e068c378893f0be2133410183ed127924fe4a1847b08fe1dbc49e820303fe24fc0a887390a5a1b5c8f095931282272a4a1c0950936080c49ec3e5127a0cf44d3494191fa3b244e2493f81264eda49dc5ad2c211d762cf96108c4311fc0ca85508be70d241ef95f90c424f9216ed12f0be50916082824481b30b7406c44dda396220c3ae4015894a16c4105849f094e00e495e84dd09be005249cc47d08fe205249bc42b164d0e3e2b68eed071e21fc2bd882508d524d685d839320cd24ce0359250925f1e8c9c780b6810f0a4c043492980ca133c98e49218b921dcc12049158b7216ec61e4911aa223b9a484c02303060624065961a91cf0124b3348cb886e089a462c3c5298d228620091fa8ec31dac3b0426184c222845618163166122860ac815d176d09865ca8b1302b63522051c3652542098200ac015014500de00a8036911f005475b4051802a014241bc0151b95203e00a8ec0901700546eb42e5802a0b923eac0151d9d1f3600a8df08c1b005430647c7802a3ac23e2c0151d091eae00a95d48f47005491947a1802a47523cfc0152a751e7600a8ed68f370054b7e4797802a58fa3c9c01527391e4600a8fc08f1f0054a7046e5802a1b923b9c0152c011d9600a95e48ebf005494a446d802a11b23a9c0152d6d1d1600a95d88c2b005430a471b802a581238ac01526c9198600a87648cb30054a214641802a4be231ac0152595041600a810486fb00541be4629802a1c6a313c0151d59189600a888e8c43005438a461f802a54c230cc015244917d600a92268bdf0054a544543802a38fa17ac01505e913c600a86188047005401144c780ba4c0a255d35d12491226110822307ee0fce2c08240802b25041998014810b149c01a808487731f1c1d543b189f23c321d7c5ad0bdd0ea6a8483a922aa0a547d843a9855e0a5c7c54379832609dc83a4375a2a6449414a8fae86e33d1c16d8fb686a7577cacc9111054644a215bc5b904b90a9e22683f284ff11342d183f284bb13fc786425b8b4651ac7764251868a1f72117c4331ef505268e588832c52528474340a38dca028a09ec7ab25e904a629984931c15047615a87331eee0a6c85a40c3883e2a42051c5b1244e4742041d49729ea1d7a040c3b1075e105203fc13f00b21dca034c059014a4dba02bd0d1048101361a794f2806f00f43a2802302921572014c25d006e42cc04080291eea011631a8de88053094401b90b30052434c0168045009a1f5c3ca8082808b011485084ab0ca6498a026c037216600a4869802d00ae01344074057806e42cc02b829f0052434c0348fef008a42848758ee322024ff4819822f0bea20da034c037216613cc46290fc809b1e5c0414045808a01343c8921b00523bc4869404d806e42cc01490d3008a00b40414045805209fc8694037806e01140618f75023a028a01bc13d01863dd401490d3009a40cc01b80691fde014c094880f0f2e09fc03f412980d204f40618f75009a40cc32a802921a604a487c9361054e12ac862820506f20ac450290a11b9204c2094c0c31eea0134819802921a6189424490ea80d313a4022c13d01863dd401490d3009a40cc74a90df096204a412d90c506f24284158835300d2232c022813b056d0d4e86f80c30252096c8628f750562013409e8139056f08145024129a1be04a47ba425b81863dd4980906f00aa00a486984b1027a0134819803700fe1e4490d862904b504f60618f75009a40cc0f181d7218a4c0483740c38052434c0269033006e195474a88a121420adc061813d1fde3f1c86f802921a60b546e1879d10163bd425690ea827b13549b090f909ce04f2061c65510ba43f435e90df09aa4d8406142b78076018c32a95a3009a0adc267809d07ca07fa15bc03b0caa568c031941684a3094486242a78052434c39890eb1dc6440212dc7312201013602682518e664412026c251009a3dd432a90c50052434c74a82b100e21984850825b04ff12d4875425b8052434c33686312202503c8754251809a3dd48628e95095601c487586610562428401490d3281e44043969104809b01342678744809b018c92b86552b4611649ea83b9099e00f412880630caa568c1a780230812495c22c8e951d2e4dd404e93672caa1c14a53402980520134879804b09e1020604090a08107020c875404d809a096c1e086630052476c39c425b8052431412d825f2141096e8628081216609fc7ba82b704b643ac15383a920dd0ade1f29322854f12fc0ef8ae484ff00a430f80812165096e014825b218a097c85082af052e3dd430f90b284bf19041ba425b8052012c15b82ad05423dd485090b306e219049fa817b04e100a6014825c827b1adc87e40c38d6e43e2026c4c5027900a6819825f1fde00a4859808104fd00a62438f75023a014c278804d008e42847e382a705aa029473a80a500521e843d1879b247a1e4c061825b02b2009a12fc06b04be09fe850804d809a13c212fc25f09d2437a12fd0eb010242cc12f84c704fe4ee47ba427f854e04a425d8a4e84bf040ca7e4085827e3cea040c0811eea0214869848704bb097c879413d8d8a437a090c04111cd0216042812121bd02160428fef0d7a13cc87e4121810a028e2748fee810b02047ba806504ba3f1c01d8085022a)))) (q (q (ReplayFast.packedGroup 6 0x168c23f847d12360894aaa83f7082e1b5ca92874b10ee2064104891e923702c429689df0ad6246c75c952d125e127c2d1898f137e26a44c3c6e11239257e05681fd2b0e00ec011491b8ad607542dc85a3123605cc4af83e703fe063c4a1844f11f1257e8f385810b06247c2dc87510b4611fc23e8209089e205444387bd0eae1bc42ae818f12bd246e2dc85a3093e11fc23e898f12363bb410494a29037110c40d422382e60d2ca6c87a3036e02240fe40b18a5a237c2b8856d002a127c4eb407d8b9e3b6c28885b10416261c8e891bb0a7a088c37483f707fe123c03e82410162187a4c3c5cf0a2205bc0bf8821016a128c01148218b9e14442d8820b047e474c6e3861f080e4ce2296c8210a5a153a408c43728f914b62d185b908fe11f4408447b88f611fc2d0852c92df10f401048cdab9a18d2410c8fd1042044c4f688cd12de27e40c289ce92df168c4aa89cd0ed6245cb61892692ab06144e248cd822625544f388cd123e1dec45649558a9e25544b2c8cd124e5e2442091cf0c3a0ca44b48111130525563879331065225fa497c1b302e6398248bc47f08fa08242dd93a682db14640de816d26f523362dd88cc922710dc1104907835606d43d145498a92240607c80f30045233610488cc91b3115432c48cd88fa11fc2d193a6847b117c082823c917b10c4b58458d9052116c2d8823d23a606ec2c687a3125e16a2414c0f92a4520862a785b708fe11f42d188119d024e9a3aec9ed1cc626b2310c5d50aa116a62fa931a8aa310c422a87c68a9f044c4f3450780ca5c8c94844c188aa0fcc9c0447987be4f921cfc277073d044e08989ed1316240423c85f08227262c089847b08fe1d742de854f040e16a42a888210982141c2b0898d0c4214b4295818f0df605440b186d70e8e245c91d89128a0f16f449c88291316044c283891b0e8e063c4c689070ac626a4a3388d889831d742de81130a9e16a410389390f7a15443d889011316141c2278e2709822364982964b1352482c4c744c18a9e113c3ae85bd022616a410389390f7a389c2a888211022084c466898b08f611fc2b084c1131a18842968073031e068c3788151117a0fb40fd454f92ca1d742de89011316044c28389d311fa15842d787c50a9e247c4aa88de92cb24042cf946c92031dbc4c548cd93161dbc466454f9316044c23d847f270210c40a894210a5a208441385510a9e082437d8916919b13dc2f848bd9316044c45e88d102c65dac466475d930e278a2a8c47f08fa16f440c411382261d742a889d11dca272a089c11313bd188623f89648aa3262c3b794910aa2044c4804551930e262c2a885b50b7a51044f845518c42262c2a883ed0226248c227876f040e11fc23e85ab102a205c443887f2cae1d5a310c98b0b9251044ef45519316081c4c38507022627c44eb88e312de16f431089230e8e063c2d585508c4316f422786211c4d26362de8550930f261c4c5c75d1389261e3b78986931356cc2d5938c930f141c23d90ed21aa1fec24a877913be18f481a8527220525c64ef8ec911bd250e48f8eb911bd154623f8550927b216c27993e68e4b473c3d995b30e4a4782407c5c325e91d764b8893d29aa141c3ae84ab901e299c255493d92e2535446f89430a0e274c4f688fd0b8e1da4a1d893c92871414a6a850713a623f44a1891f0b921a6449ec93d13bd250ea6a88fd0b82082423f847d0b5620644a187b12bc5261647c89818a963a1a4bdc0390b3925d6231865892e30d04456496f92de15bc2b489f092df238c2b088e49287107c23e847f0412205c43f874b088620543de88010bfe17dc713978512864a94371496d90065dfa3eac437237a032c8dd80d30fa9259649c93fa929f063c76e494b892e12540079722928b059c3b2494188fe11f42de944d1cc524f62b788588ebb247c49e844104121d744a089ec8ebb0cac3b4894e8a0f1d7448f894512ca141c4a58edd0fd6063c492869b13da11fc63286fb1359141e4b2850710f525ae2d78437237a20dc8dd485988f611fc2d4815b10b2578a4b2c8ad0682252a4acc34907ba3c5a2a8c939105215424aac5bf041211fc23e85631dde2552483c47f0df6155247cc20908fe11f42bf87c304691d763ae8de68c431efc3c486208ebb1da43ae85c10b7e127c4fe475d8ede1d743b4895911f2409448389650b4e24ec48049658882082440d48f992b2409447c4959841211fc23e85ab0856206440a87b10ffa21dc3de95b32bc23bfc3a5927b02a21b5c4ac895f032a0764aa489cb2e8e27324afd629046a11044e8495982a22564b1489a3247626f24acc47b03b6075c86584c91ed52556414862092a716bc2f5494fa44225fa3aec75d1297140496189c48ebb1d746f34943888217fc2fd88870f7a1ffc7438235263255223aec4410eba0824b08859f12961da424f8942929758442d7859f0b8a140434c820908fe11f42df88190f6221dcac9894b0ed227dc48385272b65252e23e82092c22167c23f85bf102a1ef444384412cb91d763ae8944929302540994945893e278a4a1c9fd1283170440d493f812a080249ec5ab11f9206e23f847d102e522c44586b70eb11d7640d85bf041211fc23e893d0aa2068c468889d11d2113c3ae857f102e1f0c44594df0d361404710886c927b082423f847d10521d7440a481b8eba) (ReplayFast.packedGroup 6 0x2c46888de831b063446f80050a9e20044128e9113c617ec2ff854f000a20044128e9107e217dc0d3851f0ffe1ecc2d28eff239e4784371885f10d21bfc3878028834f06343ff87b30006001421581a71396578446a41a78a9e00142d2818d0016200441281a70ffe1ecc4bc80b9239e10ac3a686830e1e4df411888e31dfe47c44c989670a2e0b9413382ee8463063442c88de834f000c2a780050462383c4f889cd10b223920c6c18d0ffe473c3d987fd0016118c002854f0b4a081c23f847d23c256cc40c85b72a4a002c001854f13e22734293877b12ca22da0c6c7fd001600142a785a5040e11fc23e88d1130a2062005c18d123d000e005854f000a169423f847d040e000c9d385b70c42206a001c81b030a000c0c68927001715fc40d4003800a206c2fe81d50a9e169410385ff0016000c23f85f708fa16dc2af891b102e21fc8f086d707da1dac39e873702860d8c0d381648bfb0fc44f68601031a153c2bf818512a915fe002854f0b4a081c2fe8939108215fc2ef45fd8bfa153a310c18d030a249a300c3f113da153c00285a508fe11f410393a70bfb16dc0c289e28aff153c70c84ff11590636002854f0b4a245c2a785bb000a1694103847f08fa1804215857f102e24e43dc887f108208648f0874d0bbe02e40c685fd1396188427b854f09fe13e445988c713ad18062a785bb000a1694103847f08fa205c43f875d297a18023aec54f0b761d72300c00508560014103847d08fe153c2d285bb102e21fca4380050a9e16942dd847d08fe081c2a0881710fe147c76280050a9e16942dd847d08fe081c2bf87b9043202e440d85fd138a1804225844712fe26b4907923b04e6258416d876b21451806002854f0b4a16ec23e847f040e15fc3dc821711f2063c0ed88df07da07fa2fec005040e11f423f854f0b4a16ec40b887f23c224e4420857f0f72086410b88030f8618042ff80030bf617dc2fe84410f02227c234481b87e227b2310c3f10c42153a3aec15112350fc640d83f107da07542a780050b4a11fc23e952f13121ee44438751112e085c0a888a31286247c4f196d10eb9228e002847d08fe153c2d2889710360fc41f689890f72085c0a8952f0f7a3cfa44bc42b00090fc646f854f000a169423f847d040e16e49d3856d13121ee477f881b112e113c22483f1124608c44cb89b1038a24aa1f8c0050a9e16944c487b907e2085c0a8881b1146262c4c948a3889226b244bc47f08fa153c002952f110e16e43ac85a5040e21042ef881710fe380a40dc54f0b7200142d2847f08fa54bc4208207274e225c40d88d51d2215c44c6489f86c655ec0034897912e206c2a785b9000a169423f847d2a5e21042ef84f7040e4e9c3de88871232537c4978ee72c523a1c34d89cd01c2063c37880b09037206c2a74897912e1fac44b845b036227142a785b9000a169423f847d2a5e21042ef8207102e21fc4c487b90ffe221c20e8443229e11a42f197170de20f0409393e5113e0d8c46b489792b6153c2dc80050b4a11fc23e952f1082177c4c487b90ffe229c20e844308d25c5c09388a30792225a453c54f0b7200142d2847f08fa54bc42085df040e269c453894109f626364e6849f137d256e2a785b9000a169423f847d2a5e21042ef84f713121ee444385d31dba040470f843b0eb21a6c27a84df0ebe023c71280b9019e5c5cb9c895a93171bb491d4989800a153c2d2820708fe11f42dc857e8ce317446ec86610ce21d8a23dc7b5104611ea42cc54f000a15b442c49718a225b4a4b4c1b92642563409e492b8e2e5daa48dc005040e11fc23e898891fb1b5c77e48e9883a068c2df8e8e91a306cc75d48c7812a04ea460c5bd2c25208621b80d10451044e10e817f104201ac31340058226279c00288fc846323042b682309183238c2b389f08a5b5d8c2ef40b1aa363cf203ec9cb0ada2352002c52d0162001403e46218c4215b42b389f7030a27c2310c8e911c60614118c55f11c901f603e88df0ada277a03ec5a300fa10c431085710ace08c4460801513f923060c2876b124e3a64a3285bb127226cc3de927a8c4310c447481850ed6239474c96c328ca16dc49c88c111a21ef498242318c42246a03ec23100fa23a446a85d508c61f1c21b8337118d01f62b885671236175423187c7086e01f44e6833712d101f603e893c9237276c03e89fc84633b6c2d1847f08fa246c49588e913a2268c10485bb08822064118491b9db600542d1847f08fa255410485bb103224e43fe87bd1236235447285e1260a152c4688711005125564608567124d246e2b389cd13360f44b824865883e168c99e88d68f0316ec2d184411e91069e3c088650dc5001629680b113da25c44ef855f13c625c448d855f0b4617fc2fd92930e1e00a437f886f264e00142dd891e800b107c0ea891f0016001423f847d0412110440c88f90ffa069c1c984689237246c4aa89ec9237246c2be89fd0abe27da4b8cec9138a089420b81750b4611fc23e8971041216ec22088f91032063c3fe8f4503fd26162db89e292e3147c1a0898a8163168c29685b90162278c2b3855f130a24bc4b8898b068227124c5c9df123e22b400dc01b044926162b388de925f11fc23e8209289a24ba40dc4670b721d442d1881b02261dc474c492f889e261248dc9cd0abe272a058c0b10b72)) (q (ReplayFast.packedGroup 6 0x1464b7c46698cd219ac278424588be09121c7c15d071d26ae069861e935318c433649a789f6360a4d0c585016d265e0dc978e8d2f106434b498d836e263242cc0cb10b1180e37a8602919b3bb427f92229177005446689971342364c4d485bb04162ce44d3883f239622ec93d8d2906fa35ea4d4c4410b762ce44d3884b10065e146ab49a788d636d24d0c341119a26842d189a709f626524d3c5bb0bbe25c441f49a3932621024d0c9970bae3f3424f8b22933f0194b4f499b893e36924cbc341132d26664418e872396178446b96cd2e0a1b1c31196270011265e2eb8fcd086e08946c6856b132b127c6c14993a39e25fe6c68eed1a7d23361a08993183e260c27f83410bae1dc487697430bae168c3b8977904862c0c688856d21d905b62e7816d119a1d144bf84032b9e4a9a4c9c96d13230d0460f498f84ee58d24c6c1ad00452626ae68173069653640658023036e39824c2c2eb05de18bca184983886e16c44658113822646ea476c3c711d9228e0b695cd0e8a18d40e1861f254e228a4bfc8a30c3d23360b688cc92ef0f0c525496d9282259ea9284012a4e06cc0838765128a53ca4b2c5bb0f1a22ea4b0c3931da5256e00c800f03110fc60b783f10be925561fa87d690b3034c011423d87be4f52041c8590106479411e491b8b563ba474348599552216419f833918a121665548859067e327242cc23d01062aa448d885891ab107c1849548847b2aa41a088d515510416420884b061225b202bc45f058210dc4a08057047a04143af95dd23a5015e0d4816700ad227e211821885cb0b9444f45f98c124d6a076c7370bf203b439e49438b5e250421b85432376005c4a248a78886229a4a0c4372ddd24e660486e1187124be13c839a92570fb49ac4927aef6480c77649238196160c3b2875f029d1f7e3ef860292430fd4301491b8b460fb4229842f08e2524ca73876b2e6a246c48fd2051082462a48dcb5310362f3248cc7b3238d17ce219820d069206c422d95292ae21e6c2f9491785ca4df247cc58127e1239622a88630cb1231e0b981fe915b1a2c671486382e2034c83946e38dc6218c37f47418e82495240bc14f00451f56220881680ff16bc3ea4003800601fa034c00300d11a4e001869290d3000c9244279800609e240fc00312ed0036001800c8f07000c3c140098006002240ec0031039180e00186028eff000c98646ff8006207a1fac0030efd020e456808286f310dc37f4083966a231c6c78aa91782025c041876f11ca30cc1bc92211b710de6001842b040e598422788690f621ee43c591cb11062204acd8e8729be478476286490cde188c363870310d64c34125824d07e9020e5548bc1012e349404193ef11ca30ca041cbc1012e36e42e28d2511ca30cc3b78e5d2cee0e1c0418d7706f2324a472c5c90ede197ca1d8187206a05640ad8d5891bf056c98548c7918e363c04b88df242610c43b7946529064b7487681cd1eee238e0ef907091bf2aa4619875d08621dbca3281cd20e2064c68493ef1afd235619f8c8091a310d437f48c7812e1f146c748b78b563bfa447c437111d22ce1e59612915b0d0455448a7887e34ca451c4df2bb5227e390937c912f0d14a3f409790b2090c04b4869a556338a42ccd25065a2aa23c0c44d2de9025e6db8aa90682025a093c3cb27b9025e5548781024e025c42c85bb0b462ca427f85df107e472c93d934b1ad1217e2dd825c90b3308c56c86af266248849a58c170e521c9c1e590c10d7642f240bc43d182d025e554834115521e0409388172e6a168c6ce8b29089e1dc474d8e9d09fe097462d85df24d2213c66880e1107e2104378869b23961ecc8e796292b36063c6b48c8123fa47bc03a82851a823ddc2078eed012e2ec47548d94902f0d046114127955230cc1a08e4f1a250466b928119024e5aba3c0cdb70f021f9c61985bb15521e0440b8b3d0b4613fc12e8e2315f1205e3c08c331552205c9ac83e30b4621646bf84ff2ee521662d1881b89fe388a40bc5bb1552097467147c3a40a21023c0caa90f0234947278aa88f030cb45fc477788ae1daca67447b869239c21edc3db08f50b7e8fb82eb1cca0d4416f476d8ed65b0a3b1d4e5243e01b49bf475d8eda1dda383c45f1dd609040d481048dff16bca1191bb0086116c49080ad110919863b5947a8c4357348f394d902e6160c065875f07e610040a787648c0317443b187070cc117fe1f595588bfb532c43f45fb80da073a2fbc9370aff1adc936454f80b211fe074847d8f66000c21585ab2b66086409f802f27c10e5622782092396220c1ca87f288f710b41a48e7100f90fc695394da84634f142a041c58b561ec443b957b1d89069e1f49620831b0fdca14407d8f7a221c74396290de2063cbb5400b8ede5192002c7a32dd9000e1f889ed031a277c001885911be002c94982308007001400582310e1e4df4215818d08c6000c279927c8007000c2a7800511aa01f4af0815b08f506360d3818d0016000c2a781c526fa1c3c388847d0afe16dc4e641c588fe002c75d81c5034e063400189c50aff48444d6447f8006153c357847d0b6e15fc4e6447d800a069c2a785a5040e11fc23e93a70ace278a0d3c1a7046115fe19589828463002c00180050a9e1694103847f08fa278c4e285b7103220fc2ef832b09fe25fca0a88ac834f) (q (ReplayFast.packedGroup 6 0x740c28079003a5d8c2eb8509013e0f8c399935721b20ad44658f69097e321a03cc09f0bae1424bb188cb1ed242e40f4878d00f20c9c582478d8b461e3456f463b900e0e149ab801d07da3ae40c2863a90734cdc8748529219518ee2eb85092ec642a47f490b90c760a8486c8727107200a470090dc8c77168c31d4839a58a20e2403c09f0bae201a45dc83b232a1aec8cd483b8d6e1b048cb47cf841e1f3a33dc67b1e791c76a40927f1e16571a366d34f2285138e271859c89470a647c6432597c25de45e8416d8bae58bc2eb801d064a1c7421795cd02da26240d384a30d9a5202251c38b0946027a38ec42f07d226240d381852786089c09185852d82129c274838b2df51b3625392be8c7726ec4b28c5c8b9b0bc431d82ea864b0c9438e43898d9a5942192c20b003a10bc1c483250582114c9ac974b0e520fb42e5849f0b9a00e420a41c7850a071c9904325802a0c9205bc02310b202da192c3251a46127c465856b1a31201e2849480864b13fc1c485a312ca0c945ec478daef22baa2e6d6a50aba129c9174389803a11542e78241135641cc21795cf1d7206f448491d3007a13a4b7d4283897e12cc7cc40998856026200ec71d2716540400e4099910e201c445405d88d6485c736401d85062a642eb8771093e168c3878751050613fc04c85d70a120074949878d00ba063c60f8ed31ac9007638785cd0506026428b83890bae232c591883b1d76272449e801c91370cac523428381320a0c1a0849f1e0222ea3c6c9590ee10a0e38e898705060d042d185d70ee23aec0c7849f2ec6232c44d85bb0f1a17824c3c341130d24f61a483df2ade1d4a41dc93d0ee10a0e24f82830bae2732418c8310ad620ea4e4c06f25e900762848f01003924f624f893c938b110c21e8c1a93772fd41538c368233169408c48d59082212c40188d492ef2724558409981321c7624f82838bae271204cc49f0bae0a0c38e818f0712273404c81b92ec61dc4a8085a312ee26ec51e497794625bfc76980e70682340238ecebb0ee102662eb88cb2ec6172c0c787712a02168c04c889b0b76177c41f91cb046a17844bb409980de168c0c785d70a125d8c00e871d09e63fa404c80e70b76177c41f91cb0bc2343a04cc3412e1d007697495f50392026400e9516939b24f43b849c9945e5a545434283893e0a0a4e2d7632bcd26ee2dd85df1da620fc7258a888507175c14197630a12274486b483b95625de453a483194e25de45524701841e57f21dac041009607f2141c49f05050176832854700524d5c02e90a88507175c284976321c2175c41883890ee2175c28497630a8e1d44387950100520ed4832805d1cbe42a202ec05d0c9a0e5c380886f0fb20a0c192933e876b175c2d985092ec6435c01c81b9107615ac6918e7d0b9615649ab859d09de42a427683b51fd120ee2eb85b3007239f42e5855926ae167427790a909da3fa43b390dd060e20ec67b8d1b1712340c1e188f69063127c4188389030e175c4e289bb0ee240d24e2c8310bae1dc487683411645270e04f811e9063127c1c481871062284481589bb940228b450a8159150520c61c485d72a02061cbb185092052098449e90d70ad615c456b8e4f16110e261c488311d52127c4dd401f8e7e0b0400f49bf886e008c42c8171045125de2258a6e92db25b44bb8a4892db0f3c1e48a7a906320c424f88bb93a2232a1c4c389117625b24d6c067245925b624f883112d9232e2eb88ca930f127c4b6c5d71422232e284976321ad20c61c48437106216c47548ebb117605d44c680cb045122ee75d806f0b6239147548437117605bc48448bb886e46ea418c3890e1e20c478988bb137a129c46549138b7659f245dc49f07121c3c4188f13036e21642eb88bb03e61424b7d48bb87121c3c4188f13036e216448948318712175c45d849f12da1424bb1806f130e034c9fc80992052435c7b488312191261e1c488bb093e244c4b6c5cd0bae0514bca806f10b2142449e922d023e13cc38e48bb87121c3c2e689bd0aba129c28c88ca877f21741df438991762ab44df849f117627244b680150711226e51d857114050e262d185470712226c38b81b9081a26f40388f131195226e4c389d11135260e221883f2ad6212a44dc41f088616e472380211386274a1c4c4430b7228447238de124d620fc4208649239e107c4e686432b26271426e8021071219bc31186c707821c0c3a4886b11361dfa4b6c9830b9e27244df849f117610dc20f896d0e2e38bc8ee9537118628442c1806b0c86216434189ad05de0124114496d9176168c4df89c9093e25b44e6c41f088616e45088e470042274c42588031399274e5478e7b14f5273690883c3141526fe45d8aad093e391445d85a3139226fc4e98a111399274e105837d0709270eb13883e937f22ec2d1849f1c8a27244df89c313a32a9c2b58aa0939f28ec2b58a3e93870fac2eb8e471bc2210437891cf1386564a4e6ce471082473c4e5c44324d61adcb6649c991762a624dfca111c8e212c4018443083e26fa4c3ca3f146e261c51a49c5947e3bb451a49c38dae456a4dfc4692aba28341e48a049197216446549bb93763c224dec58327a526eea4c9554877f0d241df49b788865e124d9c7210e520e024d8d56f27910db6019836c935f110c22697409357032c4d549ad8b06) (ReplayFast.packedGroup 6 0xec06e47b7831e4c2a31dc2070f6e54521b3c43101a21f241b39072873f0f341cf41bd95ca18ec4cd81bd15ca29cc00e82b719552b962d181bd0c762b940c2832d155917f627f85fd0c392b960de82a715c70c844f149f9802a33824faceff196d0496adf8124837b168c0de499b830a34a20dec63b037a2c1c70c8bf5093e34642b897491a0a38645fa85bb13ea3c3465585db885e5d2a0dec5a313f218ec70c81bd030a30da0dec9f90c7606f40c28b38837b27e431d8185037a15c44cd41bd8c7606142dd89f91c325c0449e818f08a20f8c38b849f27ca27dc6ab85db037a2f124fcc5a30c7638644fc8ae1aef2127c56b49f993f25de44f6c49f13d927e6226977b0d425de4ad788872b0213e43d981db093e56cc4fc801514e12b7eb78928a8607127c5da430199f23bfc5c542ff85fe0c0c1808ff685ff452c17f900495b315c49594ad789f2309a566c1d927212b0e1e58a7b87aa31e24cac32b1a4518ee4ca863b093e27c2538c4f91769293e1958b06816f4a9c05b420f841e5b224b4c3e512d123a622388e8800b004c002494582e2251247ac5a511e923ae2e18ea090770f4447548078d8620ea1bbc437100d0db61bb836c918f0f9c4634a3b8abe3aaa518c5632e510e76224839c938b11044e24a17803a020a283c4c90a0d1dde21687768c1b11643064a1588563f9a508c42b1cb1234e20e88d29403110474748678856219a13ec43d04f90e760cb839c93ff0ab489648738b5a21ca4fec5c51c5927ee2208f928f5710cc3d549f99b3e1a842b6973c93ef13e46d249f589f234624f9c32b1a5127c627c832b1a3127be21f843d1a0927b627c8b2e93d710fc221844117f9278e00e8a628947168c25149db8b4a107401040b1910e1ef474394df2c523b9c378869b031e0384058499989f2360a4cac6dd0c7525f60ac930a90d334fc1c78d8c8dbb13e44ca463b8c76151c4ed89e313d6168c4f6899913de16ec22085df1096200cbc289f119f2168c622926d0c9216ec2ef883f239649ec42091cf0a8e39144be8d232d9a564c33786dd0d8e21a4a2949f18b4616ec2ef884b10065c141ea8c6293df168c5fe84430b72107c2ef884b100611a41ea8bd093332c3c56784430b7249b4b5785df107e210442591cb239e200c11a8059133127b62d18b0717ea16ec22085df107e210442591cb0f66200c11a89e52e0a0f545ad49eb93c6343a4f3c43313b25dfa4f1c32b13c5279620e85e303b255224f1c9e30b4a5c4c00a8bac93c75de46c989db93b6278c2dd844113ca168c2ef883f1096472c4018235031e2c1c71a97851a0a22ac67c49e58656276a4f1c9db0c76277e1958bf493b7343c2d1863b13b6307c22585bb0bbe20fc42091cb239e08d40c788ab1d7625fa4edc5a313b616ec2ef883f23961e9e592927b1ac900363d3800c93b718ec60f48cb868229ca0dec015037918ee31d88cb020238bc4ed85a30ef62c1c6948d050b72375490849db8656232e68788cb0ef6168c4ed48cb91962a624edd7791b2527661e082b093431b1c371461f8c3e09021b5c6e1078e0d140ae836a82fb10d40be8220919700741a088ca92332ab43508a7291970cb419c8ca6912b0ce46664831a3a6100c4d08dc68dd7145c37584f08c77007418d44a3883e008203cc7290ab9007600e8079085e12949ac974b08a60b0414f941309e64232158d1cf123104f601f803d2f26560a03cc4a30c76127c252801d027a0fb472f80790bae27644ed8f012ec61424158889512b118ee24f80790946168c46597631061128e0c2801c8563175cbb185090c750a6e158913b05363e5a158c2b1094527761c293569233521c48c49d98b46276209ec01d030a01e42e589df094a04f42d1849f013e276408e89dc93bf127c4ef49e18d4246a24efc079003a168c0c2842f013e28444ec974b26ae04744e449dd813e276c4ec413da93e04f24edd3af24c634e24ecca4f148e295c27c977893af0264bbd49d58e86583a4e9d2411d660bb214bd0ab052e425a0b6c45502d9274607280e307e927361b08dbe939342ac14c90ba9377077483f49898c5e596a4c3c409029e4a9a4acd0a92dce42e249ecb39186e5d246bd49098d764372403d2b110b1130e422881309851c76020803d0a7906f60de8db4809b06fc02641bd9aae0e3c59c416d8b9609040de863480f3007403c948300f200740b680a0853b438c14e90aa82db00741f6816d100e127c38e4807803a01e421793968e271c4c078866c8fdf0104b9841259eee3f2409290e08e3b175c284871d2b764ab4b7d463ba1b242e415090a8864b47845e241d183a23d347b281e71ed501e624f8078823f18149cc4079803a05b421785d700f2114c19283ed0c76047c3f782c10e2e06e478982010c82010cb6a47ef89e63c52307c60f0cd918ee16095c5013600fcad3411f8a1242341f68453023e18ec38b81b91e265634100804324b518ee991908c864b007403c845305820614217809f064a11bcba583c10e66090c274863b2646047231dc03909fe168cb9b923521ae39f47b490d9082a12fc1a18c7715ca594c5eb4325a11a4d6414fc3e3264501e600e81850bae18ec07080791d720fb4ade83252ec6142414f478d8f7a472c3d991cf107e1fba14fc38526ae42e47b4829f21510c9627f85a3064a2594b8c891280f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7468648158ace00821b6c45f06d906263e781889027116c44747a7886611ee1ef847a8eff065c0f846cf80da495a364c07b010519e61f193588a1f11540688edf20e61604a7395cf24960902261c4312e950e9634d935486db03fcaff8ed4860703f459e41c7889e3b820b7c44b1dc101ee0b7807b03872c9419e8ae6837b0df42098b2282df06f4a808303038e0e940b7801d083e070c2d1836d0b72143a1b6c36d0ada106e1a08aa6838700540e143a5888610f46bd436d80420f2c36441c780f606f42eb87711d8605bc00e830321da15b4628833d04a632420b7c1bd2a02070c18181bd2f0205bc1d281c7083e0db42dc841b0796130a20dc4690ffa1ffc8e591cf0c3a312a1d2c8f5037e106cbc081c7002a168c1d283d507a231aa1d2c5b90042127c56c436d838e30dc6bd81278b76049a134c3d11025071e2218441186d06fe38b8459041610d41ef860d0692145c11e81c7261213c40df86152bf209a4011837f058e0db20b7c1bd03865e040b792670d4a17320b7c1bd03860c0c03d82c101a210dc17886830bae1dc43bf82c101a210dc17885cd0cf205bc019820b08b21c5c8f7841524122cc436783a50e6d1dfe26c8ac31e491b2654683351981143e556833519cd106e20d8419196d136621e8441182511ae2208126860701ec181801d199a2a640de825d2a0216e46c9430380f606f426c81bd00f6070c2dd83030f4e472c41f846b002a3632181c5bb0a1e333430e8f0d2a02473c181450f84160df4598886889b35e0460f44798b465d246b241c388f2070c26c8a2b003a0cd45bc44d9838611e40de886b0486007451e833517cd11e603d81c3003a06f454c8ccd175a1694a8a87b30486307c2dd951d2a020c0e27b80b11b25070e0de86c908f2117c07f8e2f2be6070c40a8ba307961dfc2878b7909b20c0c3ff4815837a11e436488151166540447ac33719cd22ce22f80ff2be6070c717877e902b1b2423c81bd08be03fcaf981c31c5e1dfc2dc841d0b4a20542ef85b9083a0cdc35e88b3198111e636481bd08f223d4a808bc491eb21aca808c3690d710742d285bb088223d42ee8021159a3e4a23cc4790d921a7e19e8b6488f31b2420e85a500f606f423c869f102a391c47a86dd866e2f9a34fc1bd00f61b2423c84430b4a21843a8869f13ca2cba23cc5d70ea21dc474d8e9d08861694430871708f21a5487d8dc507be431c1ea8337189911e622185a510c21d448f78479180a23d472346c980f606f4364845f01fe38bcaf981c310d616e43bf8ccd0dba3c32364c07b175a06f460f85bb00ba3634364886baa02364a422ceff1a7d1b262dd85a50d921b742ef48159082212c3d988030bc65dfc1e581e7198255ec3214813879634ea3bfc2c11ec11b26288883f10823ad42c08a108d3f01ec0de85b90d3e110c20f8e470d922d3c5488ba28d93218447a8c05182610ccb5492108d3f2eb460f87a70f7a1ecc9028eff086634fa23cc69f08862184420884b08f2200c4f38c048d3f11641608bad183e5a6c8e487b1050a3bfc028837d1a7d143e20d841d16f11366b2384c3866e3302181d1cf0c3901ee03d8185167216e4181801d1426097457a448389fe5472181c07b13da01ec0de978115aa168c0c28b390b72388c7868af483e301d41e681f080f706f41218303030a01ec00e8aad186e217c673430380f600742dc830317ce097451e430380f6130c18185a309fe005422782090b7200742a385d724d2213c48985df0d361a7c34e80e1093e210442296c115b2204c26c97491f2620540c886c90e0621ac287825d12ba335c3bf84832779130e227807b003a175c2d180db060613fc48980e1093e14244e1430386060d9e24f976286075d4c4f1429f89ee02c203dc1bd08a6061403d8c37060610c490e94e70e660fa464b8367053d0c0e0c28bc50b4616ec18185df093e27da181c5bb107e21048e587b324f6103c6bd8e371aad01ee0de845300f6539c1f4836706062f641998be68607114ca7383e906ce10c4ba585b9116220fc43b846b0c3a27e214fc29f15bd01ee2d183030b722f6424f8ad7184e177c2b8807b0cca130a181c1bd08a6040c1818c6509ee13e405891cf18da1a6c93a849f19ae47c45384c6dab02064c24f8d6e98cb0c0c2d185b90bbe388c41f88412396473c93d8c4b23e22e8a181c5a30b720f8c3a4883f10ee17742b8849f060659848f88cd698b7485430e4c51947a2f9c1988bd898972f9c93d8cc0988b28ac77f8a80982f2d3c77f8c0493eb27d45bc4bff95ea284ca8e8ac497ab156c39a44918922135a5e9c4a50dc92cf604581389163220c8e5932311611f2622c929e8b9b10dc06891f70d1e10dc16080d10b9905be16087c881f705fc0b780f581ea03ec01142df88b2082c21b82c101a20b7c93a4b31886e0b040688ea90f9252248fb4b2f9096200c42089e72efe0f2c5ff4b2387be1eaa47ac41d164623d4aa487b103c2392a4f2c5bb107e210442591cb0f66200c93d8b2f0bc22794b8283d516bd2cbe1608d6d17425a6c594c3f724092c8e2f1841d11ea079caa4447988b220fc420884b239647ac3d98803164611042f09785031e279423c8b9e96471ecc5d98eff240a10cc6a24b13866e2dc2587c33d16b12c2601d809c86cf0b041b34b058d365d6a572c193088e25f24cdc1370272) (ReplayFast.packedGroup 6 0x168c0f780f30bf620fc42591cb100608a40be81970bf6212c4018841239e1ecc41f87e9022a05bc1ab805d00f648445d689c10fa225e4ad98ec523c2055c311839f0d161a1407f8d0f000e31f20bec0f303de07c42d185fb107e472c4258803045221048e787b30ace16dc6b28ba32d9a29ec0b780f300ba01ec0be89da8453159c12283010bc2484460941f183de017403d8bc10ef60b120f7c16f0eee01720bec9ef2af603fc660416f80f608bc0f880830ace16dc079805d04d205f40b78d3b1a7e168c20f826682df020c17e8197078e05bc34b8801104a08a20b7c0830ace16dc2d1816f153210942fd85b1107e21044218827239e1ebc3a594b903de1b5c6c181510a8214fc246850b0a26154c378891685fb35941a08a8c84d307c402e876d00f608bc041856701e601740e683010ed642120f8c22f01e601ec2eb80970b4617ec42087b3188a168c2fd88430f5e159c1348d3b032e07c463542698b4617ec42187af0ace242c5d1819703e22d92133c26912dd08be0be877b00b9028e31580a282fb03cc03d81cd00ba08bc2b382fd060205f412284d904d2099a180c197032a304a17ecd3b281a3012133c5670b6e10642d18020848b11e460f422f9aee30cc6a9842503260f1c2dd8a011b1e05f63b5907082df363c69f8a311b1903ce03d805d04ce05bc079817d0106168c2fd8841239e091411796cd0d160efa122c26702de03cc2d1807b05fa01740be80830bf621048e7822f073d05f697e882910b606ec3d1817d1201072e27f8a7281e70bf40b7826700ba01ec0e580f30b4617ec420884b239e200c4bf82450baa3b2c19587a681e703cc11488411096473c4018301048b0914192c5a32d9909161928683048a0d0478c42458baa082c21b801f23ee0d3c1224325864a0e3e1958cf8864b5e1421f88ca860308a442091cf10260e7a0e5c0831aa603cc1c78db082df05bc1a48267086a017403d8711115645841ef806d03964b1c45f95f90dce1d4a114c5a30bf505be2d1807b00ba099c11488bd0bf621048e7861d02de301460f8be714620cac4c58c3116622fd20b7c5fb107e472c02e934b02dd08a645e80831b1e30cc6a985a3083e110441d85bb07a2280447d83372f0a08dc6d8802119c6200407085b10ae2076c38880d1086e3aa44128da110ca08a42ef86d709ee4e8c62383f10ea619a404588fe82bb0c045cb815d177d0c060ac815b1aa10b166c7886b1865099e17e82670d3e2eb2133c5a300f6017417e82c50bf60c941808841239e099c1cf8841239e47c41dfc33d18990e7e30e8ccc84cf0d241338433077d0c062d1807b00ba0bf416285fb10821ecc77f8d3f06564d2c18043258b4601ec02e82fd058a17ec42087b31dfe473c41f91cb064a3b14345847b08662f9cb968ccc82df5cb40b78d0e864b34fcb968c16858b168c6c78bc110d630cc1928d53045e0cdc671422f87be0d2410688f5045e0b14ab786e708d90c966c78861087e4d2c69242fdaa1601762b6805d1b260cf464b405d80f615b46dc89cb1af6065c2b385a30bf624f44208843239e1ebc30e8ce700ba143c4f68aac80bb168c2fd8841239e187467388430f5e1ecc41f87e9032e159c2db89e9178a0c9402e95b312f23b1417e815701721a0c3448685241e325c694877f000f0e7c37b86fd000d272e03d856d1b72168c2fd88410f66473c2618bc5064a56cc77f86d702a248ec6ab498b91ba21161a08a3c8f53480c30e47a79a4628c467c456d8b4615b403d87a70ace17ec41f88411106473c73187a9108a262c2fd883f1106159c42091cf2ef6083430e89cb199a343c1be89e6908b01ec2b687a70bf620fc4418e63108a5dec1218d04908b130c3d4c07b0ada1e9c2fd883f1106398c42091cf0ace1ea4422898b93963592422d1cf0f660834bbd861d13962eb44228d0f199a0d248f7843300660efa3d4c07b0ada1e9c2fd883f1106398c42091cf0f661ea45d1897923e23b14bbd80b919821a0c9078d048f5301ec2b687a70bf621048e7883f11060834bbd861d07c61ea4216847b16f20df45c547a9a39e18743d989f526b20c023d3c0831c32363c19582431a4915b62d187a70ada159c0e385fb1082473c3d489cb183d1ea60e385fb107e220c42091cf0c3a2f9c21b8e632e96304a2b6c07b0ada363c19e8c928adb01ec3d38c3301061ea46bb81cd2e92064c769856d2b021ad46d8906b163e1a523d4c43107c64a8c64983271a491e9e2d1898b0f52071c2fd883f1082220c3d991cf1cc6305c8f88c130f4e2f9a4c5c5a30b7201ec5e08c33085601744358db11b1e27e477f95b31aa605444c583e9039a4b424fcc5b90f621ecc3dc888310822204a6f96590bbd27b60f88c9693cf204c4bf4845908a2eb23d4cbc5038e2d3a313c431289117d63d49161295622aa2c6c197032a303a079c8290b1a03cc31385a90bea0fe406687a30ee614524f2c2591f7d278e370950e93871f04445960885fb0f1c17e424581a6032c3b982448bf716dc75e459b866e2f8a17ac43701a20bd207fc463041a1cfc16091ed01fe47bc2cd85fb061d23d6106822f07be099ca4242f5a5fa216c1d082f5044118a62179468877f473c3d9959484cf1cfc2199317058611741a4820d2ae2099c13286290ee64df41df859a91670b1c3e4488f98c60c7462a48699992)) (q (ReplayFast.packedGroup 6 0x1ddc07c838f14de0cfc62c40f981f238642b840f981f20b941938a4885cb0b9420380f9071e1b4c69f877f885e1bfe3b5948c8da703e413f8d5685cb03e417243558da60d522f9c3ed12e915c607c838f1a7d101e07c800716290e0612e8b7085cb0cb41908a5a84ab5cec8f08b7082ef21c49dd93ae81f303e42318e1f04aa03e4172817684ab03e40bb87e1063508365ba8baf1762187490a8a3a82ef03e43bb8176835317f45b94177871e2bfa0b4c3df0ae103e61c786ff02d238646c985d70ee205dca9583eb01f208342eb8ad90202174c70f8edd0efe10041fb84070352095427b88652c62037426f84f525f61474a7d4255ae26363cbbd888b104a2cba0b4c6ff1f121bfc1c78169153e13fc1c083eb0b4a4a6466a801d2a56177cab1884082d32cc400e80830be60e044e18a892ef61bec4448789110e473c00e808308660fac2eb877113da478454d86d71c0a55140c7825502d12cc61c089c314be478cbbd49c38b4a0a9a1c0cf89070118861f391e702e653643108581138657c21c0cb31175905a61c081690e892cc6310831a965f1764591c55f1b192c6641f888315bf398c6b246ff8dfe0e3c56f8aff800e2c9256fc3e9000e2b144bac45529cd1ea650f87a92ef5253e30e8a1e8dff1bfc1c7805d1c322c923fbce6316311d9630e8af28dff017411f85a5054e284a2fdc6ff103a1fdc3fa93a6871f17ec1c741af800e2bfa002c1010ba6387c76e83f7035206bc3d1800510621d92456cb9b0abe2e622a4c8111dbe25040b385850a91219670f84031dba3894a5388648bf70cac53d8adf15ce03e44ba85fb0ef622b45c78b85171a2e4c37d8e6311121e244a78e04915b25d42fd83eb08ce175c3b88e1f0efe10041fb869521f622b4738884116465dbc6974b23910e2104731976f1a0d2c0e02e8b0695cf001c5834adf82ee01ea56cc0d5159b10cc4f64ac3a40e18724bac45b06920f74ad6477f8866387c3bf84012b1108fe0038b3881f3479ca6c80cd018e03e20bbc23f02ee08fc0d9808f03f920ae37d8e6310563812172c85b08c60fac4ba86590f3655142ff86e705c92a461a08a8094f70d04508c32b067a291a503c34114c52056949881493eb57b467949ef8562221a385c70b255127b61f586ed06d251d439e8737069a59124f3c2b1108125d623186010bfe05dc4ba49cb9562398c54749c3a5da08124c5c8831cc635d240ac5b7010515c63888570879716dc21e841f0b460f2c40a4311aaa250a2169c2d3062107162d581c5045a5a0c7c7496f88625bc240bc08f03f2205a22ec45d0e220f944a4c1ab2d0d158621286e10b4e2524286856129852526370946291ff0a0c47f493d8026003c0e94283927a0a0c114493d895a12e425d8f9c922f43947b781e5205d2446815901703be3d3247fcf9b1f450a8e7d691a105464542045c0910116008a47acd9b1b11232e19e8ca0917f144c68a83271905060e00781828e37040c38d8312917b4ff4138808f04091e4e03682028ebf0254766423faa4e0d2c48040f98ebe160c2c08241047e100407c89010f26053a432c08f0ebd1456b1181fa869f0d3c0b5851484f709ecbbf4861865e0c74630485da5a64eec09848438f02221a099c4f7026520a61f29312902704fc0b0806890031704b4047538efe023c3a9424f849e11a23e8c7712c390db6160836c8a9303444808549035e02da3e3c0fd00451eee28181388f4f140cacf477f9c3e3b7420181a9035e1d7c2f794a68ecf0d141e196da8ea73b7408081a9035e1d1e2f781308def540c0ba890703fd0db6bc6836c8c571174b59461f8112008a305c3492c4917ee78083eb012a477a181c503060515c622e924f27ca52ac3b3456d82d205dc01145538a06252215ec18f2b6109e6215834502a61b6c1b186df0fba0e6415e82788a7f1eec9824513867a0b0e1958c60849b0b0ca53424b849609343f9450f8b5e53ba26cc2bb0c15128e215842915711236212842b15790996132802288f34d749aa44738ed2037a1f8c6a12c150eb6195832115e50dbe2e7861e86031724a2042fd956e0f3c55e42f5ad525c12163c9c326090b161fd82c7281509a6ac294ba84cf0f0c4744251866e0d0450342458d7a43c2117c36f27ad08a68bc918f096a3e920f8c65309ad070e0e18b03068228220e1c32b065a283a092cb370386049434a876f24be2bd2092c76f03e2049456a842f08aa2b9ca418b0708e61d1c768822916721a8487f885d216a09dca328b1a84532b9c9388e5d10ba0eb485a8277163504963b78a13024a1d74a418229167104965098ac5024a2ce4b308229a7de2c1a092c22b142649c4a418b0701ce3fc495684eb024907c6a2a949516722b140f88b070452386456a4229a9c6221c44585050f661f04488897883e352545629455167250f4b308ad482fb1094128416f827e1a4a0abc4370f8d007e1058437003d049e19b8af481ff063c40740f3884a1f7468782bb199902ce27f8a8c812f18746554007800e07bc2eb807b012e03cc2d185fb1086212c3d7880305fa159c9088a990efe31f2003c16f01e6017403d81ef000e03fc21a873f08c6175417a92fd2b9e216c9d083a12afe50d43c780b301be26cc9be40ff81fe16dc2b3824509b2049c1e584a2824f304c2d18ee081ff35dc6c78c330faa107c093400783e2) (q (ReplayFast.packedGroup 6 0x1b8e58d95b91671166e0038b3287cf115c42b417b856203e42cd817b18661edc340842d142e47fc20083e708ae0da437185a30b761f7c6dc89d71b611ede158817b0642338a3d4c5a50f0f16ec62d85dc83f713dc8e780b082f7166c03d83e70f0e0ac43d481fb02f64a0478041fb87ce07ec0c285a3022a10b43ef87b7093e1f844f794e28fc327a46da8da50ad60b923dbc3e703f606142d187df08961f8435094e32b021edc44347e18b76339c6da8571033e36923efcbc50d425de4ac08a71031e23823dbc7b3031e37ac73041fb869605cca6c80c7019a1e8c4c6808903f51ea63c382b10b460e3c571478d8f5228ba3c4c9f9042d1e1e2cd82b101f206142d18ae1186d187e047861e8e4720dc10146ff8bfa286a37aca4316ae4a645f646e39c76285a34ec42b0f191a4e2d285a116a1166e2cd82b10656363a340c0071669180e2dd8083076218746c3809509e1166e158832b056203e460f85a30b2601ec1f5834b089616ec24f89990bbe20fc8e58235031e129c2cd85ef049a15b4011808f0401166e19383211891164e2d1838f153113c643b887f23961e2c11a82bd2b650fc6345842907e10e3e27f896485cb169422585bb1f2654fc2ee805901d221048e791f108f90ac604b8cf884fb0b2c399919e833f15ac4e1409795ce03e40cf82e5012e10b41f585a31a5216e45fa844f04fa38ec5c582b10f7a2104b148ee70bbe063c07084f703fe080c09b8571011203243c8427d97ea34a42d18097085a285c13e838f080f11ec03e438fab72101c536427d942e56e4216827d071e27645c683a586920da21c7cec92eaa341a13ed5b9089e157c7c98e11031e1bc4bb588c71709025e5fa838f012e16ec1f5827d074a32ac22785bb07d613c427c8d190ae34a0404a81510f6e080a278c5bb1e190e9665983b123e2348443f8e13250109f62dd80990ae2537c13e81cb2a3a246213ec5bb013215c4a6f8e870c92113c21582130b46253452c84ff13f21a742ef891310f225e4ad987e10d1200bc0aa827d13a2180a04bc097071f0354691409789e2168c1f5859323ce05cc1118d29089e025c27b9281071e54fc93580e10749164e2dd8b6f17260ec434584291712190c24f855f171d13c60e580978b76168c2ef8841239e025a1c7c55f0ad63472172c777033d0a7e27f86d284fb329494c8a6c833f2b9c07c829f071e343c4f582e5033e13c471d827d0b76107c21985a30bae1dc42c9859b13da34bc322c5f70bff1af4361960a8b370e14682419f871e34a407c8ae7053e0e3c68782e513d613c471d85930bae1dc413e841f07d60754ab688d70dae1cdc39e86f102864b8c78383c92c4e06640cf89310f621a4a278c27d086600742eb877113da166a13ec27d09e238ec2dd84330b461c8c2c988e5013211ec2af88410bbe0e143468d328b270cf45ad427d89e238ec2c985bb08660fac04c88672e0a09f415887bd0bc20e4c3ab8c628b2716ec20f85a31726260cab688f089e30fac50b86ff0abe28ec1a488e51082473c46b86d71e062d6c19d8a2085cb0e3c07c8ae7053e343c4f5841f0866168c4868bfd0b720b945fb817b0dda0da42c985ff28ea10241a68bef2cbe3c9448788552c261a0c33786230ffa1a6c340888309e2453c32286f50dc50b962dc841f07d61e1c71d8b4505ca219c2af885517f20e14b2f4787868228ca1c7c0f917ea343c3c3872301f22fd4687838f0b76168c47d93051a490e3e57380f9053e2fd4687838f0b76168c47d85e1031e3aec19e8c5e871f1e1c1c787228f0f16ec2d188ab031e23ec2f04723867a315a1c7c38f1c7616ec5c5886704fa317237fca170882168c2af8f9303461c8a1c7ca170b460e3c2af859b1bf205a439185bb0b461be647d93048b370d0453a438f88823e4c0c781a311561c8a172c43313ce5cca14fcae701aa166c57380f905ca0a7a192c349086a05cca6c89070a290a7e14f85a313ea0c6c1c789fb147621048e7878906490e3e2d189f50b76088c1c78099066e32cc2fb868d8d7a537a14fcd1713b6329c2dd87870dfe157c78691cf053e344a343c5a30b76113c104855f0a1a190c708953f274e1a3434386f30df2038c3ef459b81f2166c5f842e581aa2fd418d8d0f0882168c4fa886513f60b942af9703115527ee19b8cae90cb0454687822310c927d619b8cac90cb0cdc432856b093e32a24edc0d51a21204e2d284410b7620fc42091cb0f66178411b85e310265c5a4eccb932b722e12172c55f1f26068c17249c38b46187427c946a91cb10cc22085bb0b4617744ed89d9108105be02c816f042d21962dd85a30bba21048e7861d0f661e1c5b7894d083e54644fd821900b2029423e40d9ac6202bc06c47e1908220fc1f4842d08a20d2423d942917251e1e2d187870dfd1e2630e86b70d8649b465946ff8c3a329a172c2e51a011b4e0d18ed28ae329e412e8cb2871f0cdc5b742e5866e32920d7c119157503e61c780f905ca06bc07c838f0ae233d45358eb919f616dc369842f0f122e0c2d286ff19fe13fc2ef883f1106398c4fa478981f20e3c0d7857119ea2394369c38f01f206bc2b88a6b19461b4c5c18ac32a411b4e07c838f035e15c42f98cf48ae33e2468744078b4616dc27f85df107e220c6948e631a0906be1c780f9035e0b9670c8d0e835f03e40d780f91606) (ReplayFast.packedGroup 6 0x56e40d183731b31088eadc8b191476359a0dfd5b903461c3c7c9400980fa002420381bf04460cdc6718cc100fa479c2cf85bb0df1088e0b9843504160d2422c890d1df906fe2038337080e01f400481730a2e088c0df85bb0b461a34458883f06ce177a346c34114d1101e03e800907d605cc21a840729b2031c0668f830c1b55fc0448204880f01f400495790b7605cc203857d0a2e020c306868d1026157c12e8a9a902716ec2ee883f23961b9e9828d648d1b297c14f8cbe8c1b118439f83eb02e610d410583490c1a3bf4afc86e6880f01f400482432af216ec3468083080e204c62d88679476177c27f8a9a880f0024041824300fa204c66a86eb089e3844adc8f930de2101c65f481387d605cc839962b2e36182c0e988c68d1b1a34409807d00120fac0b990732c56081401d8855893e026a409ca990b7613fc62d85de8d1b204c03e8009037e0fac0b984350b4621548398453118e5024102818f2646102497683190d365604534868d19912156667856b093e332a409c0090b76204c62d9732902716ec03e85a30bba20fc8f385830b023ad4673432587ba0c923c3c55f2b72330a387cceb0abe33ba375cccf0abe3342352c5bb0bbe13e424f8cd68c8b5c9c66a44a3a9ae307a203c18f2f1d06a63348738801306a4004824317cd00260d4807d0012535c20340098d4a16ec0d480090b460bdc1ab807d03aa10ac37586ab09461c3c3228cea8e1f11042dd85a30132219c2b586ff2e0a21041e0870f0bbd1c5637886028e1f1b0c35e8ec50eb213c404a8cde894716ec53284a314d11bae21586a50b7606a400485a305ee01f4a6b8cd512ae333c4fc87890d3a08640b0815513051a960d48b79035200242d182f706ae01f40ea86a50d561bac670807d07d611042dd855f0ad61bfc42085df2a02336c361809509e23b1237fc42b0f66473cad082168dd729942af856b07d62aa437f8a608d57110421585bb04121774a8c8f9310821ecc73f881302dd1a960d4807d29ae33320d4c1a9048601f4a6b8337183d145e1f585170e1e499c35586a50e2a1bacb0b8738835306a4339c5a30f0d06a60d4824300fa19cca6b8337184119ce12181a900fa157c2b594d70ce6127c19b8c1c8ce70cdc611420d893e2aa20d4c07d0ce606a4a6b8337041a25345d9467383521f9c19b95010419180e04a915b09e252f22bcd2e31e0e215474341a98b4615e40d4835700fa109c0ea860323e20cdc43b887f1b32271c8e5878b13b1180e03e83eb0b76157c2b591f1066e3c348e784f70ce6180c2278d9c8ce702c424f8d8a8af3535c03e41a98fce540419b81999646363a004c9d70af216ec2d189db0bba20fc8e5807d07d600240cc8b81089e3844b1486f1031e5e3c49a8b72833316ec2ee883f23960454a808083260a4d2c0d4400993ae15e42dd85a313b61774420883f00fa04541f5811913ce00240418199069238dc22c942919a906662dd85dd107e472c9828841239e332427f893723c210ac311823e8013279c2bc811913ae168c4ed807d07d60bdc2a3899712c210b42dd85dd1082473c3d9883f239601f40ea91e11d8a10ac4bc8e710c4602f405d834303323324661844f1c2249ac77396290db2039400441998b761774420883f0412111c7c9953f1cfe1fcc0cc89d10ce5279e2bc811913ae16ec2d189db0bba20fc8e581152a02020c98287e7269632fa4edc5790b46275c4ed8b7b0abe15ac5be849f16ed276e08a811913b65404041855f0fce333a4edc35700fa07542dd842b09fe177c41f884123961ecc8e795b323c2149c4b18ceb13b358a40b78ee692c3175c3b88cd5197e431c27f896124d1275e42f8578903b16ec241457984862f9c03e811507d615e41219299103a0adc37a49978e2e265a40ecb510abe15ac0418b4d0dff145c38789d724cd15e612185790dfe2d0a2bcc5a3253201f41f5824317d213fc2bc88410f66473cad9881d02a214a436b83831d7e432a4ebd5470e29260eb1480691dcd25967078a3b16f50afe4e882be91670dfc01987e0903b4784b9d8b428feb068c50047e186925304108856c8de7019cb0a4211842222ca371cadf1b2501f603e83570f6e06f403e83570f6e1b8ca5680070fc21a0456a46e380fa0d5c3db81bd00fa285c2db80070fc223942d185df107e472c56a930516351a3627f8ed2847f08242ee883f23962104227926b1c223b9cb148e7f0cde1924379854d103a4e9c05587f480fb01f40038127164901f63bb807d1db61f84498823f06ae1edc22983e9000e2ce43718349285220fc51d859a847f001c56a407d8fc2001c3bb807b15aa01f411f44a38bee02643464407961e2dd203ec42d094601f457c8ab92b72101c578407d86ae1edc229861d0d1621dc8e786432396220c03e96291d0e152cb018b1c8f13168c2158788929b16ec30e81fb83f63c32340c00700f61b8c340493180f61a0221cc4392dd5243eb2188408dcf1b9c9cf490da6121852483caf11cc62bf23fbc7f7165923c621385a5042d239627f8a1291af292c7318a568fc30d5c12187b68f1f1e3c11046098c12181438f47b781f20ac40bd87e1000e1ddc46b87b715aa10b459c807d08f62b123dbc8d70302168c59c87b713c1235e3718ad490cb40747ad48578c3a2fa242ad5eb02dd1f86158800706562c923dbc55f1665)))) (q (q (ReplayFast.packedGroup 6 0x147648276854f006c5348321048629e2111c2230b6e090c18e845b0b4a120c1538caa88b7120c673431d84460ce45bc42238ba6006c12191dd01f228ac1038423155a298c48c8a7309b22a320e2c6bd0eb503ce12e8b8080371dec00d89b50446006c12189b51a0a0c74660401b800a299c079824300362f046dc8ce30b72081c07c8425068a1fe469240f3848603e422d8e63110e07141a2844901f2001400d91cf0912081c70c80f2891318745bc445b838a38646c941c5800a006c12180f90af20f0c1a2843d083e2f1410381c519cd088e70c8d64831b1ffc34b4005831a088c002876d04ef090c18d4223831a17cc13b82230486348c1948d8c84ef088c0028aa684470014111824304ee020c0c68343aa4e06cc4b3801302e2257c244427781f2157c73d4223844609dc75c8d9284ef001404185b70abe090c55680f909fe096a111c0050486119cb90970c800b00140c6c223031a205411183430486116c26e8ccf195a54143b58667198642d413b8c4e89bb0634111834308b6137424182230686090c22d8baf171a54143b58667174a575c5b344dd8cc22a6a22dc343031a113619b834114c90d0e1a1929304450d0e12180f9031a0aee28a80828447088c2da82bb1d72090c1a1844d0b72116c667951d09f6127c6c2445b866a3382226c60d1b310d0e12182bb1d72088c0c68a750a5a299215dc5b5044606342fa824301f2137415d8db5010611542e98241031e57b41a18cc3068a398c95a8309110d0d0ea90898b0f610aee07c84230b4a36646888ccf2a56113415d95210c761ec41a183451106359c3ab81b108b60f94a1344dd848603e42da82070446063453a8aa909ba29922fac223031a020c2fa860b066a0ca4656460d99d60c74697460b8bea088c0c68a75063a29922fac223001217d43058335197215e4a5a8cc28c170cd467545f5844606340048ab1150615e4a5a8a8e8b6b088c5df431f8e2e26ba111c22304865a5407c4223863e090c2d0818d04463ae45c38a27054e2eca111c24301f206342da82231cf516d65e68515a2e628ea18fc24308ce063418f832b144111a65d98e63174106363bd87eb0a2a090c2348e1914ce03e40c68ce91a560c746ca418d840e16d40c68d988b6b36d46ba85799cc646fc34b4515848603e42348bc90fd62e9428a8a67178d1456731888d10061a5c2fa4469848603e428a964b08461ec43d988830ffe21042bc8a3b01f2168431f88a70c1611a48ee81b107820f3c2da85dd0ad6183231fd525087606cca93952d01f21a5c2348869078216e4a5d86f11186080c04789008c1b080c04a8c8a8c171a5c684831d1989145670c824314ce1fac28a8bc0831b090c3f58d111ace0634ae045f59c322eba2bcce190af2299c6c745799b261fac76e818f1056359228acedd031e2f144158b73170a0c745d044ddabda2ac4547884313950f6ea96808286e747c452d432589fe5d5a111c55f010506fe2af863e831b333c3c08d6681ab16dc0cf40cd907e210444191cf0c3a241a004c0cd06ae00241ed40cd819a0d5c00480f917cd033603e818d2af20d5c03e818d00120fac0bd82230aca157c0668e2b2e3a02546cf40cd844603340df807d001203541ab817b012e0cdc2af838f1535088e11180cd037e15e2111c0cd037e0d5c03e818d02e610d4004817b0a8e025c26e80d506e60c9418e822286e7157c03e852d26521ef48e7831d06e623f4b9d44dd819a06fc1ab807d031a05cc21a8009012e112c0bd85b70a8e58dc7c985dd034621048e7831d09ba38ac192822289bb2a2447e8890819b06fc0c6835700fa0fac004817b019a15942af84dd1c565c7404a8cd889bb0d5c004817b0abe01f42a3809701aa1372066c0cd037e0d5c0048097089605ec7c9818f11561b72066c18d06ae00240bd807d019a145471583250d1914561ab800902f603342af81bf031a151c04b84dd030219141948a692b72297226ec6eb06522992066c35700fa06340b984350012025c22583eb02f616dcb1b8f930bba063c41f84dd29b2145406380cd0c19137626e8a68837f0d5c03e818d0012025c1f5857d0c160c840df418d8b4606322bcc3570012025c225817b1f26063c0d188ab063a3592296c31d153506361ab8009031a0f6e1908096831b0d5c0048097089601f40bd85470d0e0634455818f1f260f6c195878687b71dac2fa418d8d0e0d5c0048097089601f41f5817b0b6e151c1ed818d0aca157c409841f01aa07542eb870f19b214b45bd89630e2a15e2409c357001205ec0c6868707b601f42a3878781aa1baa0c6c68707b60d5c0048097089601f41f5817b0b6e17740c697830646223a0c6c841107e0d245ba8cd5031a11ea1edc34906ae01f41f5800902f6151c21683690f0e259451d870f07b62dea3c3c451085a0d2441f8841285211ec5c04687837e0d5c004809702f601f434386dd01aa157c2db85470dd61be466146dd88963e4c0d1832b197d1a1e975807c837f0d5c004817b012e01f406a844b0a8e1a340df868686cf0d9c6b3468d8a8e1e1c387468793c23322296c6eb14ca04645bd451784ba286a0b7d1cb041208dc125816e801301f406a80088947168c29640098486002436e807d0486002425144078b7230da111cd8f04460d9c6b6437386ce359c4d28a891ada10a43434367888e) (ReplayFast.packedGroup 6 0x21dc4418185081a30f460a977b068a11245fb87f30c1a11d2024c01b000600340cf80d50ad6199c04a83ed2502002433981ad0316012434a868b1f2a2f621acc32117a109b61ac8bd68267006c349800d033e03540018b510ad60fb42068b4d25022d240a894c7078a2d02006c26d033e108406a80030036002400696950b4616ec09986dd0762369a36ec5650c3a21dc8e5860b260a38cca858d70801b0fb43438bc70aca18745db8877012a003494091cb0406063c0d5818b008608cca858bc88d0f0fb42b5855f1dda2ee443b8095001a4a048e58203031e06ac0c580432a162f34119c23901c2154a099c0950b760fb40069281040605440c781ab0316010c10b87b10f66472c42082330bbe0384099426d8036067c06a868b00060fb4004826d187215943338095250250ac5ed86951f2909b62af8c32833f0354001801b001209b4343819f030a0fb42dd861d1e1a0ec443f91cf09ee1e2c4788151250202c4719419f8b76127c0cf46878012006c00180d504da22b41f686610d0e35646ae861d0d4b182c43b46878b7615ac2af8d4b1ac2113c2b8426d980e0fb42b5855f1806302494088e1035a062c021875e81ab000c06a818504d914be2dd890f0bb909b606a800307da09b434a852f003600244b789dd0d4a16ec36e86870c3a21dc64b967918b91b7634a8dc522d6448c8a8829318d51a966028bd90d0f0964345912284db006c343800301aa103435283ed022a09b436e80c116c91b7600183ed01aa103436e426d801209b464b46a58b46304c5a78c310d4a2f62206c3ed105206e438b840d08a2377404a808f1292563492d46eb93862d8a36ec00904db09644e4826d212d1a960b188c48d0f002434a8dc521c919ce1f682028c1b1a6c15c85ff8206511a297c4310a570fb495140d5800603542d1852b0a5e15ee218857d07da36e495183f11a4914be2d180030afa000cbaa800308620fb4951852f1a0a0fc46bd452f888e4e52295c5a3003600246028c3118661b84286861d037e16dc43e815104b6208c29584810c1913664e1868b0c862ef20cfcb99033e2e5206ac6730006198426c80d500060fb42d1801b00125cd429786672502025410181ab0316010c30e887f104a176427b813a8a5f006c2ff44d98036136206ac0030036002400680d50cce187443e8823138615ec2db8b53187224e429746679c522d322ffd735138503566048c0701aa300a006c3ed250202544dc8203028a074a001c003001a3332247c5b70b76308a18ec44f2a7e152c783400d80060ccc63e4003866e281c2ff8003066e002465b85a3001a02542478ce10dc224744148cc0801b002419b8cb7001a16ec001831d19ae199c67045ff8012107c00685bb066e000c65b8ce30be6145466085ff19c1123e0ba8f090d0e4c6c24780c713191a363a488768d0f05d42888225263607fc0fe83f9018e022440b431d82ea144418e931a889716e422546679dda15ac43f88252e6518fe28a8a3e8c1b13dc34a8ad70d16025426b82050e62469a2ffc3e50ded17d62db8a970b4615942ee44fb893e472c44185f5010513c62d185fe8897110c010439f97ee3bb415840bf9b325a546a24003817e006c00184fb09e2040c60f85bb01c2343c22582370f7a473c1cf434f889e112c68b422383560d3a08dceed174902fe0018ccd0036088c00184fb01b6002460f85bb153202fca8e8fbd134e046c69f809318fa09ac4f244f1999a307c2dd848315310efe44387bd108217d42ee427b866e298a111c223000633341908d0e818316ec2d285dd13c20302111c63f09f609ec00183bf199a088c27895011b1d13c62dd85651b06025499892210e221ca46b2844709e21872111cccd0b4a0bdc2dd81150012364c06085df1332127c6c795b91aca18341f280950b4a23c4b9c8151017224fc2da83fd044606ac0114645805e054c31d88768c7f13ec13d80030f523332060c83f239658a442087b30b4a109c4789739018204fc31dd1cb0412113c12589828b6b0f940da820089f7000c5d6427b8006006c60f400380060cdc1958caa8007003400185b5066e137413d934b2a024cc467186f11e42330213dc3370b4a09ec67188d50d4909ee20e85bb19ce31341e78a010a9609ea26ec009196d0a9e00d8be682cb300c2b28c0880070efc2d1800d0a3e000a006c01b17ce006c1978bd8800716ec2ee88410f6611047c9951903aa0cdc00682a7067a178cb8b815f014a370c3cc892d0005003602c8009162625442f19717005e04fc0b280a500190efe1df8d8d077e002427d84dd0f722204004897e89f70efc5d644dd89ba13ea306c7b10c17472c44185f5930258a22f9c3c30fe90efe19b83be8b6b0cdc5bc452d80362d3a27dd64b196913764788d8d02c634fa26cc00918090c7e4f08982854f11042dd841900420f3c19b8b5884ef0f94b7984591292008a00dc01b0cc20012111c093009d006e00d8276809f123c2a09407009d001600d822309b20a9c111801b000a020c2e781b325ea55f424f84dd063e13ec4d3833519ad0c7e2d186f1063e381a26ec0050446006c04185cf03664bd4abe80f90de20a9c38b85b9135e2a343ab888d10061a5c54c42a78446006c15384d99d72020a153cce7054e0cd46c94489868a0f0c95a431d82ea16c496f853d0dd22022111c2230036)) (q (ReplayFast.packedGroup 6 0x2f6212836a814716942fb4035806a028a00dc00306da00361958b8a8007013c00d8003001a3b240768be70b7603d40048a6316f232dc4ae842b09fe393c43c85df0d0a20fc42087b3239e227ca9991e1017a02ec0a881530dae0d742a080e507da09cc673876b1c8503b60cf81650b7600340768003009e3b245bc8ce7089e0fb42b84165809e0a9a076c00d000606fc08a804f00060034764801b17ce16ec07a800919ce2de465b8cd7084613e44fc87890432177c017815301da20fa07ac5a516f103b6bbc863a809f000c1f6800d02c2013c07a80ed0b7605940fd95212a3e1ec427d845a83f703d402780ed02ca07ec24f80830183187435280c083f72ab40b2c0f5084e169400183ed01da4a040a88ac3042d03d6027885f000600341f680f502c3115c0b040f5801a000c07a8ec9129e21dc44183ed01da013c3c68a2f14423a1c37880db07fa1e7c13b8a251cc60c9207ac0030cc200340018ec9178a000c0068ec901da02541f682030b46063c02784290d1618741f8960b10ee1a6c8e5823901c203d41998b5a81eb114c91c852a81db013c07a881d01da059455040f581da013c2dd8003001a3b240b2825d145103b6001800d01ea115c1f6876b01da1ba430040f5822a013c00480f50b4a109c199860d18d2191464741658c1a013a07ac003009e0034764801b001203d4210816506662db416c85a307e215943458b5b16d2582c229852b12d21a6c1fd84a5282505962dd8bbd0c3a13644a688770c162ee207ac33316b9013e00d804f01ea4a6451e40f580060034764852c809f000c07a800d003600240b28095009e3b241f6876b180a4a0486390a304b205441b095391681059607a8003003600241f681850ed643b42a98165214609b412c856517b9013e13592d32856013a07ac003001a006c00483ed0aa607ec04a879f2502080c0b580f506b234e436792d881eb03d43dd41fb86665cdc1d88bd6833f000c22b819f001906fe22b819f87da05863b5867081cb472c104844f1dce0afc3f9400d81ca003467041338b7616942ee883f23960c7a072c00d01ca000c1f68431254613740998927195504ce00680e5000615f467340e58266003407281610b761684466819e82c3003409980e52d2a000c0b08185001a04cc07283ed0b76006c004868716fa096c0df84f902a24a045bb41618006003409980e507da16ecb4a8b811dda21dc4418f1b29be11d45b7415584664a8a072c5bb00122dc434e842b12a208242d0800302c2296c72784ff0562177c43c88410d0a1ecc8e786ff12f2085c12a80bd0176055429093a701ca1f9c65e40e59dce136c072878282c300244a88003022a05843308cbc82c316ec04c869d085616843c48f1b13f23b9cb14815502c201a44bc419f943e067c211820c833f287c53084230ad6067a099c2a7001b003400d8133000607ec2be891504b9003600d8133000607ec0068a3f0b4615f455883ed07e229d415bc45329cd07ee099800d0006006c00482b710be07ea15bca3f0b76168c1d8861d154621dc43f88250bba0c948e5860b260a25dca858a8e83f72d4424185b7122a061461c4133826616ec006825d06662942099c0030266003400d857d03f60adc203825c856f15f41f684312e5e290c776887711063c6c9518a3283f7006c0048339146904ce006813303f60adc15d8515064b127c04142bb8b7600242418380856f003415b8132841b067c2af820c856f187443f8825147608320fdc5a1001a000c00d8009056e07ec15d8185010616dc2af832485775a541b98516856f286cb4a8a3483f72d1c24185b90b6e30340c28c08833f16840b1852e8267003400d819f0ad604cc2af8083000615f400481fb10be0adc61741fb8ad6273c53f972f154a07ec77641338036067c001800d001215ac2af82bb0106199c0c2813285772e5453f881d1805067e006819f000615f400d8009057617f42be85a12e5e39ca15dc5fd2e5e0ec453f419f80061684006801b033e0aec0c28e7306e716e42dd86f485b35cdc37542bb833e003415d419f801a067c1b942ab85560b647e542ab9e66448a0cfc00900360034001818507da067c2a990bb212e0aac14982ad1ed642ac87197651bba385a2a9d42b277608121b9c009010616dc51d8841239e0e04a8f837287030e04511419fae6e29242418b5c81ab1c8c1024049812a1c8c940400d8036000c006857d01aa0fb402480950406063c9408167186236d430e8877239608e4070855309421e8a06ac049093e035400680030b46157c2bd8003001a15f421883ed2546012400d861d10ee220c0c5977b093e2fe20c5c49f1881012600d8003001a15f400480d508620fb4951818b0d2a168c0cf8049186236d42ff868b07e210c41f692a312de0e1462f8d0704b20f1488a45ff8aca0fc4695419f801235420c5c56b0093168c6138da507e23462006c18b009200340cf8421000604541f681850b4617fc339928102a22b0c4784673884218346d586458d1618743c483f10c8a1b2a306c5bb076117fe5e483f10d162e34b058475a5461a6c119c3fb0bfd062e06a8049001a067c001800907da06142068475250223840a8818f035a062c02196950b42183430e8877239608ca306cbab118a2db223ac56b026725347194049801a067c2108003003604cc103804910ae) (q (ReplayFast.packedGroup 6 0xbc5838059024e2b142618680824f00bc006800702f6045446d86a129c60fc4ac08887034211fc18e40b1878200bc003800d1672184458d4059800e0034592800d00fa001c58a800d000e02c401780590b76106449885f326962c6a02cc00d000e2ce40068007164a09ac017c00d000e2b5470c800d000e2b54121802f001a001c1d68b06805f016458f802e80b300340038ad5001a01f4003814d162a00340038b2500b2001c006812680b304440068007158a5e1c34d8058829b00340038b250163001c0068a4e80b31d6c59c402f801a053403d881112b604049308edc801b000c010842f07da11bc21d86610a5607bc006813500b216ec0b484f713ee13e40c59385005e221c3de80b10eb23b9c11a869b21624de20c5c021000610bc0b4800d00b213dc1f6846f087608dc09c416980b216ec010800307da00342d285df108205a4017c7b3085e11bc200955312f239c4b37802e82d301642dd800d0b4a008400185df10821ecc21783ed08de10ec48980e1040a0854098413383fe080c044861880b300840018135085e19842959493001a309c02c8369026504d61f680498f4e01243af41338006008421786610a56524c02c8ad7001a30dc099887710fe220c4128f1b24e62fda099c5a5073e27842b58c3080b3000c010842f07da11bc20189d329262b5c06484010cc214aca3d81ef06b204cc1018797036e5cd401083ed000610bc0f7947b0cc2524c295846f0806032456b89d308020d6402c813381124e1430c85410dd222f439693d705d621c4091812f02560bfc5e840598042000c217949315ae03241f6800d0b4a080c102879702a206dc02c88410bb215946194059a39e1ecc2158ec504361a0c017c0b927850086001802f0042062c00685a5295a040c02c80950a0604d405c842b12f227e46c94059800600bca5682c10042062c2dd800d0b4a26642ef8d9310822ca4139402f8042062c2dd800d0b4a00bc099849f00b206642ee405980060034109802f0266062c010809500b207ec0c685d10a06032404a83e50e22117431581690d461aa412981b5293e008c38c846d0cd21242129c3e5077624fc4dc828a83f707ec6cc80bf085603d41f5855f057504ce0178021031616ec00685a500b2364c0b7818d0bbe10ac09987bd239e1b0c3a6418d907e472c099c6e7054d01660178021031601641f282a72b72359202cc18b089e1d442dd800d0bae180c37892e31d0e063c4438e57127d00be010818b0b7600342d2802f00b2151c07a89991346177a017c021031600342d28115133200bc02c89031b263594a2e8eba80b30454006818b0042343c4e0831f05c900be2dd85a50bbe20fc8e589712c5216ec2d285df10821ecc41f888329c649a415889731a26152ca99889f0336057c0994021831600bc129800d031a0254010849f067a0162129c18b067a094a0c6c003295a0bdc2dd800d0b4a075408a818d0bbe09ac4fb402f801a062c017825513e20254010849f132a157cb4a80f51aa50086220841d0b76169401083c1057509560c5802f001a27c424f826b04b627cc0b7832b1a4a099c682416f8ba2095202ccc910abe324a017c441001a10742dd85a5040e075408a96af0bbe20fc420884b23961ecc8e788030bc25c5c2f1928d00b204fc01780a5031a0bec00d91e102de092c3f986d907ea0e341a3426d8d9a183c377418d90821ecc2f1883f239617848e78441083a16ec2d282bd23c20634293816e831b11042d282bd0d55062e0c580030ea6307a0c5c18b06b6063400685a5012a040c281813501725c5c3d9884100061d4c6188a3b093e30ca0c6c00306b652b43a9840700060d6c3a98ad70316003408194ad0b4a177c420835504da110c427869b165249d20c5c00306b652b43a9800d069e16dc2dc97350316240c482818c869f175c001835b001a040ca5687530b4a0d3c04a8503093e04d405c97170f6621042ef87710d960dac5668c0486d71ad43ad8c36869f00342d28ad70bbe0d3c420435b80061d4c1ad8c1e86d316dc2dc891501ea5a54606435b80061d4c4ef418d981a0d3c0c68c1a86b310cc1b44355801a000c1b69695067a2f6a1a7c0030f66473caa985e323c249049974325887e169415e85de863f360c2b28d8e85b34f14997423781c208da15ec42310825a3c42542378b76169411b89130f7a13dc3d994b102750aee2d2852f057a3e4a153c49f1b1d09ce2dc85a52ec109b69e88c0c801b0034001842f04da3cc4068822110c604c40b380c90f8d09b6001800d07da10bca49866104da2d3c2d187de84db2e2c001892b001b0034001825981a210dc110816712823cc4064802301fa04c2006c00d175909561f287110c561a8c35486e5274606a200dc5a3088216ec10484192d5e177c17d884110961f748e788032b260d6caa4400d8036003412a826b1789006e12c801b06562d1212cc00306da0962135c41f0b4616ec278857f164d096e19582b084b30cf45a0401b8006152400d4255a95a000a126c3dd0fc108be204822e8473169ca63423391ca04920abc5c902ad08362d389e283f711041a741ef885e4eaa0dfc5bb1001067e0ea81ee82f7168c0924165856233f2027c2cd009d05361ab87b681eb0d5c0bd40ed829a0d5204bc357012d01760ea805c81930324126400783aa001a072c445125d) (ReplayFast.packedGroup 6 0x2ec05185a3086e05d416080e9239e1d343a586830dae08c4176408d800610dc0b080cb1d5205d42d88005044609dc4df86f10b6a381c04697628147013c31f804f0af2110c20c80050a2a2a3c1f2824f079e294a04bc0bb000a000c02b804f042a025c51c404f8006003450b4005803601740728ae7009e028c07280b10b7203b407c9675003600145768483157503e60278e1908aa174c07280f9141205e4af68a47048229b41e287ac8147028c07283411a1d028e07680b10b72039402780f9005e288453781c5014505e6072818d141103b6072804f046e2c1a072c01b00ba03b4072804f1c32007c072804f1c3203e4af688d9036205e400780110bae0fb43cb879f007e5d8c284909521720d7c81441b18006285c02780e50ec603e41f68515151e54f452940e581ca03b613f80b081cb06d400680e48163006c02e80ed034a02c40b78341036102c602780f906ae006c058807b010614540d785b7084a168c0d883ed038613fc2ef88410f66473c50a95b305b21d2a0e1c01b178906c600d80b1017506be00d8db482df006c6c940ed82de03b40d2c01b167105be02780f9003602c403d80830a2a36d2027c02f009d03d600d80f4829b2b4c4858c008133285c2db8a1b147e28ec28a8099108228d4731843308f628da07ac05d15b903a62dd83be812f56e421b8161019605d454483e5044621642da880b00c617d40a4883e809f006c04b804f186e09fc5fa4097947a013e02780971c9e03d407480bb2b72002403e8433074a2a32074c009059a03d404b807d0b7602ec78d86a1110e222cac087c1104a063c0d08ee7147603a4457826b08fa2a6c4638a2c8223153426d8818809f16ec03d804f1c9e0ac40e585a3084a020c2ef883f1082473c3a5874d0dbe0444305823e8223006c694404f94e616ec05d85a300f62aa400d801f009e039454089191152145478d9581154e221c18e81a11d9203a423e8a2a81cb0cac54c40bb80362ab200fc0071425006e00d807d003e1cfc004846123da0084160922126621abc1f5870d0e42551432083192462568c101402188660f74108824d06924e94a608264803700bc010801b1521008600d814d0042300400f8007162204440014021805e006c0a685a30b76007c53e84ff10be177c65a883f142e472c982934b1a6d007e00d82b1065600bc0a6801b01f2307c00d82b1029a164a00dc007003e090c00d401f80361dec00f814d0385007e00d8021003d02ce21e82bc8043000c088814d004229ea00fc01b003e081c0a680210006285c28a84250b4604442db8a9909fe363468789c10bbe2c9c41f88410d121a143f487b3239e0c24a99889f0e96057c0a9835d01761b6c0598d65088a039413c86fd034a2482059c003029a008400e84632aae06c41f2816f2d1a0c7c8b1401f829a007c5d6401b805e094410d801f00364d2c05981af0682280a0d7c5b7083217cc55f8119141902ce10d884500364d2c10d83410b6e10642f9851504aa2a3a00dc5b70436007c00d80b3156a280c56784ff064902ce0598329035d02ce1958a08803721141a085b7083217cc28a85a30036235470785df0b6e10642f985a311f617842a580290e2202ca00dc01f144228b4512801b02de13e4514421b829a086c0178a1700062bcc507885f15a5086e017814d04364d2c60f85a3153213fc3698d64843705342d1821b1531007e017801e84a301ec04141fb80f60944041401f83f6001c1a0801f046e284a128c5150b3503b69158002803f07ec00f8003000e094200fc01d010616dc129800703f610641ab85a304ae28f427f85df1082473c3a58ad506521b5c5fa92df269603b400f4257803a020c2db81fb083217cc1a08007142607ec12aca8d269605bc53997630035094e03d808303f6145420d41fb805e07ec0a68aff046f05a400141fb829a2bfc0fd8357029a000c2d18a9904364cc4910801f26961c8407692de8437307c1c78d0e842b145454d41fb829a168c03d848f03f601ec433808283f705341ab89a280f701ec00e8002833f000c579951f158103ee41080fb05bd05363f3814c8333000c0048aef1416217c568418d942e000a0a6c19f03f638640fd876d031a007404185b7033207ec07c83570baa115c2d1821509fe1dac6fe87850de21234300861b164e1a145838357091a16dc2ef883f10821fa410d8ab7029a2afa10dd1cf0e961b6c3d983092a6608640af815306ba02ec0728b1a842b06645048327140907ee0c68199005e007404185b703f62b3c50485a309fe177c41f876b23964c14a868b0083f706640da8e4f15a906d60178a128333523c0c6c18d0eda0634001819915762bb494c8e19141106363b5950d030a06340ccc00306422bd20c6c003159e2c045858aed0a7e18720c5c523218505a60c58167128a05a400b88588317250432c8401086e088449191ba82d3174c0b88167128a18d441841618b6235f2093c42306ae095c9e29769024d05361e28896824f5904a9940c18b02089a02cc5670b6e177442588031216071c4db8b4a805f003449880b100b2001c006807d162a1dac28a8b33005e1744a8681610f0a2c6c1e096e281630034498800d00fa001c58a8007001a2ce402c8127018210c415b974b0161030602c802f000e003408a8ac50182598457a4127800e003459c800d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc402b800d003e168c003804f0b6e007421995b901d2473c1358ba108563b144f6868906ce157c11f401f800a000c00482c100fa535c219801b0bae1dc474d8e9d0f91001e001807d000a535c006801b000e290c1a08c24800f000c004807d000a535c2eb800d00361dc474d8e9d23de03342d1804f0b6e001c08c86f91529001e001807d009e003400294d700362a7c14f8d6c800700bc001801f00b2001c94c8cb68007007c001805d000e01ec58a401f8006001c02b801b003d01ee50b856701c5000e02e8007000a000c217807b2926028cb308c048147001c02e8003085e001403d94930b46015c511881b168d01ee02785b700ba0014001842f0b46001c02b801b150e247c5cf405d80b2001c1a08d3e80b3001c540401f80ba2af2003c02f00f60164051801f000e05ec2dc8057000a08cc5ff85df068221041ec8afe803f016400f40a3800e015c562407b8166016607285a5009e16dc001800500f603b407280bb00f601641a085a5009e16dc002801b09fe177c41f88830c160524371407b81ca02ec001800500f610bcb309493147901ee07280bb009e16dc00d85d70ee201ec54c844301465a4415e875707ca1bc439d8405094619ac3cf827080f7013c03d8214817703942d2804f0b6e000c00280bb068205bc076c42f123d039602c804f0b6e000c02b85a3019a0394076842f292613fc2ef883f0c162d3a076c04f019a039402b85a30b6e13fc2ef883f1106182c076801b068211a2076c057000a52d41a08b4a81cb015c51540cd80ae070a059c007034902c62888e532689028e2bc8a8c812f112437d84ff1c0d01ee02c804f0abe106a02cc02f00f6016404b80b10b72028c2d285dd107e210444187b3081e02cc07180cd0036398c4839521141902ce2dc85a50bba21043d9840f1096200c41f888300ae006c0bc830924ee067c3fb8a168147033403d80590162168c2dc85dd107e220c04b80571cc62afc0e380a3169102c603d8059012e02c4076809700ae006c0038aca816301ec02c809701621b2400d890b1c1e2c840598b2c8163015c00d8acb17562ecc1e58a1701c9025e04b85a5009e383c42087b32a66473c18486b123c21b5c1ae8127212d025e02785b7000a000c1608057012e02c4229842f0b46177441f88832d36398ca498b488163025c02785b700ae006c2d185dd107e220c7318469144a0cec5af4097809e16dc0018057000a006c5d585a30bba20fc425888310061a5c495846880b3016404b80b10b4a03cc2dc85dd10821ecc20780e301ea547c57a40f58f66103c50940f380b2025c05880ed81c6042436440e3800a03e450b40b180b2025c05880e30b4616e42ee8841239e03b400380570bfa2ae2076c057129d038e1f19359000902c602b801b145e02c450b85fd170102c61f18057003628bc00285b726b203ca04bc0b100b3038c2dc80f500b216942ee81050b4a16e42ee88410f66103c8e78057084a0014507819f0c86478450b86df047e090c0a6405981ea038c02c85a301d9016607180f502c2015c2dc842500f6147c2d18ac10c86177442091cf0e961b7c36d80590106025ca968b4a81eb038c1f285b9084a006c2eb85a30bba21048e7874b0ee21b5c8b6873d06c60d8482a88e72249038e0c681910236066450b808301c654b408c80f48333006c4858b2d06762baa08dc01b14322a7c08d890b07b506460c6804f1c1e21041f283092175063602b801b145e0d045d94179941e1a5c506405980ae0014121805882c3015c2d180ed144d0526a5a89908237006c50c886b1485042600d85b712162864a8f8afc81f310bc3e18e0e81db106402b844b07a20bf2072c057003628bc19a8b8081c7015c00d8bb3153e3354a8f80050036090ca89407b80ae01ecb8480830b6e177407180e50832110c22583cf057a015c28a8b6681cb001402b970900f6020c2db85dd1082038c0fd8003107e220c73191cf01ca02c421792050235039603d80830a2a3632071c515035d03360278930816300141f0800280af006c02e8056812f16e42ee883f1106472c104844f1dce58a4a6f8e870496038c0c886490cde17ea046d5b90105015e0468115000a03b405880ed01ca025c2dc8057011a045400d84ff0b4609742ef8841019a473c0418eed002a2bda076c0e5011a045450b809700ae13fc2dc817b0bbe20fc4418e6316350396046834100ae05ec04b85b9011a045411985df1082473c076876507c603b40728057012e023400280f904862b5207cc69502f616e408a82330bbe20fc441807b000a1164743814928521bc4142828706a20b2425486e5035103b600282c100ae05ec04b85b9011a045411985df107e116457f83e32d3625d456a40e580ae023408a807d03f62c52058c2430331028e1218004812f006c59c8057811a028c1a080050006015c04b8c1e814702342d180a304d6013c05195b90006001405884ff1c463592058c0a3009e113c2db800500060b0408a801d08b213fc2ef8e07107e1bc48e5967f2c520a14143818f07ca0424254894904ee202c0b8820081470d04002801b1b26025e4958002811b00bc50980050006015c51e804f01760014105800300ae24ac046826b14fa28e41be95b91511023605d80050006015c0278097088615e405185a3011a28dc002800300ae013c04b841906ae) (ReplayFast.packedGroup 6 0x8c6001899c8453000c65d422580062a1210fc003162d08760018d428437000c6b1421580062cfa100c003159107ee0018cc683a7000c5f541cb800633920e3c00319a5071600189468387000c57441b5800632720d8c00318e106be0018c608353000c62941a580062f7a0cfc00318f506660018c828323000c5ce418d800632820c0c003193105ee0018b6a82f3000c52a4173800632320b8c0031a6105be0018d3482d3000c6784167800636ba0b0c0031b4505360018d4c8293000c68f41298006337205bc0b723a103fe22785c10e4a221c3de8e87046a1bc407f411b9eee238c8764119815a04acb45410f8886378a00bc01709be04a205ac5c9110a02d43e640f38a0221ea076c3f7278103ae2d791f281c7000c6c880c5800603cc07180c501d62e746af8c0b1a7a58f447440eb8006031407180f32dbe03b408a80eb023252b408741198006107c5e58b55175216fc2f9410f8006501408783c3066e331a087c003066e029c5f540eb81e6038c06280eb0212000c16694052dbe045408780a706565b3a053c5ab014d043e00196950b56306461d83c3068a224c48e86d7024d031600180ed01c6031419b832b197652b40b240c581da03cc071934b01d60314084c00317850316001934b107a5b7c08a80f5018a0f3c16140c58b560b34053c41f251a3e3c469822d0ffa1ffc34287b32b66057c1ae87f3014e03143cc832b0ee903d60018c3481d7000c07540f38ef603b600180e301da0cf463840ed8006038c07687e3021203ccb488337021e040c08c81bf01ea537c3ab869b023649d41fb963d05e9046e0018cc70df633b208cc003187e310c2bc8c18821f000c3f180f9037e03d419587571a621bec685410980061f8c20f83e502122f3c5aa832b1722040c12783cf062a0cdc5bf410980060f943f1841f2d220cdc082810308b204244658003049e0f3c18a8c528213000c61f8c4317d616f43ac869b24e90416001851281f3000c61f8c432b3a2fea07ac0031b7a099c6c040f380062f2c5e78b550ece2ea2076c0030ea6090c075c86119c903a60018bbb2d2a36a2073c0031aa90396097967081c71a7c072947301c60cacb4a8d2281cb0cac67c80e38a0a040c43687a7027202249ae40d9812e0d0444a40bb80065b8205bc9d517a502ce0018d431b2e08e46b540a380060b2c646409991fe0a0c04c8229096245fa04cc4bd22ed00760018a77003a2a7204bc0070106013c253854280fb000c5428a9304722aba031c17102ce02da003c003000e53e43848003000e53e45554007800e013ca76807d0682018c540407d9a7e018e027800729da013ca48807d009e16bc00380630e5e0264162809702ea0894a81854107ee58ac02392bb1ec1025e027807d1d8e025c06c804e8133013c03e8ec72456038c04bc341012e0cf446b4063809e01f476380070a8e018c0518243016602ec04c815106823c640724099813221d2072c0e5078608e422640e5951e158454540b382ea540c04cd62b10ea07fcb8d81d280ff17243834063809e01f476385af000e01fc21b8543245646ec0a880b300c6017c07189c50132039434d831281cb16f43ac8341012d02661a0809881c7013c91580d980fa3b1c05dc97f10ee220c37140b3809e150c003807f00fa3b1c10180b3138a063c379869b017616f43ac88890fda20cc19e8c78816702cc10140cd8dc201ea059c04f0a86019c00382c100fa57fc379843b0d3602ca05dc341155902ce027922b1d8e364c2de87591326221a051d025009d026654a896d04722ac204bc887239e3bb419e8a5280fb013c1f28007204a00e403e809702ea48ac96d8204812f001c02783e500fa16bc94285c5204a151c04b809880fb21d4a1183fd02e2059c03e4099809e16bc00382c507ca11642a3820b2e3658ac9bb820502e208749378741043d025e2e284590b5e082c21b82c10a861d0420a8019050a043c28e84e3114101f601183f92981015e0018c94809f000ca5f4007809e53e40038cf9009e51c4027805700fa013ca7c8007012e4fbc6024097809e53e40038a8080fb013c76394f9000e355a027c003000e013c0b28a7700bb000c384404f8006001c02e804f1d9215f403e86211a7a356c6b181690b4e398c65d888708521a2caa5407d800615f403e87090006290454995b9156501f60018a851a7a302c6b180e70d42534a03dd5cb0e95013e0018007009e1c2400f405daeaa57b40018007009e10d40b981811dfa1b5c02e87090006290454e8ab3155e107c2d38ea50e95017621a817307ca0d249d2820b1ef60364a6c404f80062a141948d42800f001c02787c500af250c18d404f8006349c1958003009e5b8402b4059800636ea02bc003153a2accace8ec9110e45a4557404f800615f46c8402f800635e200fc0031555001e003834114e60cac003401d86462952003c00728e2343c0039471183e001ca38801d000e3b1c9f78d92803b001ca388a988037000c693400780065b84003400d800636ca004c0031b21001e0018425153a29dc5208ec90b7e15f45578ab30dc2169ca278f1a800b03ac001c0050486001c001800900fa0014a6b80570bae003400e843300361dc4017801f13da0d0404c401f805e000c03e800529ae003400f85a3000e013c51c8097181d00be2eb801b0006002403e800529ae)) (q (ReplayFast.packedGroup 6 0x3ae410789bd0816007475c957d0366083c4de840b054d083e3949527041e087e27485f0841f55f45338eb9017600720f7ce1904860b620f1c21f079e070a0edc6a129c65604a30854f110d075e83b8f9103be458a0e7d095228e598c7c341c18b064f2a01bc639006d06ee0f49066836f09f469c41ab922206ac0eb81e520cd06ae7b581db1ea906062c2936c82f326f4942416d888609a2005c431001505ae051833d0666071a0b2c5ef13110536216858a82970c9c19081a8828b1cb4b8f41358a0a1a62099c76f0cbd03f61a488b32949034ead187930519032e065886503d2079c7a540cb9eae41e40f2901a817b319c63f969516c101f63458ce680eb1dac002405d88aa387c02e80750862173c75c84552b9e0e2c05e407580ea017475c812508aa173c12085512a5a1f1421889ab0442054470c827f02f20f34451807c80eb0174889807500ce05b2060c25b11da059203ac075017b5b0c4ba805d1d7204942e785512a5a1f1421882b10d2a0fa439996f126460ea40d8819f11da060203ac11500ba11542e782410f8a26acb1796fa80cf00f401d907280bb3864041800700ba5b649d08067029a10c42e9861702960882033c05d1c32020c00384550862019c1d080d301820902033ce190106001c092824300ba1f1403387632db24e8403a827f04f255040bc4075886201d40a2814b01fa030203ac7c5026a41ca033c455276a10c422a805d00ea032c70c8083000e049412187c510a220dc0339381026a21641bb859f04fe09e40998255088a0ae42b180bd07d208920a6c05d1c32020c003845508620e849bf88f9048101d6113814d0b02573a02ec455276a38640418007037607044298e190106001c0dd81c1024a1f1402e907310b24bb41f182b10d2a42fc7b781e3205d01761f187c51c32070402b8083000e151400f812500ea01747b283d301cd0536110822724960fca0a5c4552be21e841204135822a032c22a80d306de020c0039381098216043b995cf039e5b0c4ba81150106001c399921f2c720ad402b413388aa10c410581332be209040a587a1082a161c9c0413388aa10c42c0858f0f9e4e0207ec4552ba22162074c34502b25a5a059c0c507dd028e0cc8337035100de025849c806703a4019825901c603f43a980b3006603a401b80a3295a040c3b880390f562124189829b0d3606940da819f058e063206ac0d5027503f601b80c9250212842b640b38192187c7988089012a00cc0748037016606ac071879103fd02ce044809501d202ccab982d91c2e0b040818f6106260fdc356926305d902ce79880c90c3e022404a803301d200dc05182c1295a040c7b08771080203f4059873d0e764d3c1478657062502ceb74814f018a0af40a88619016503f628d972310921c6a051c0e905b100ce01b80c90b96028c47080fd0c3e0d2c252803281fb00dc10180a38192263404780cf035a028c09d40e981d2172c217803708de100c064813501fa07fc10184a501121e4401940fd931a023c06796d5040903a670c80f503de00bc217803708de115c074818d2b720932074c42f006e11bc22b840101424a8c0f780c901d200a4193816f0df605c2074d4f50c121c9c9d788710112023c138856d136503961f580e2806f00dc1f583ed04b2038a031c80711761af436291b0809b03a40a64037806e06dc0fb81ad0bde04c408183ed05b100de02680370b96032428181fd094e138427480a30c32018c2d980390e01028e25384e90e8d0146270859c809b00dc064813b0272033c06880fd00460144026956503fa14640b585b309dd013601b8139020604ec17380cf019203f4011849f269a397c18c8099014500de2e580c9012a022430f931d069614640269323063200dcb3780790872015a01bc0950192187c1a58089263a01340478519130e172ca7983f9006e0c644e9932308023cc411782f10a8204ac2d9830f063a083a019c0c9011e263479881330b6600cc064861f09c21c041ff841101ca559201bc12f0a32023c04494f3130e0fe407282f080670324047898d0c3e14642ae97590192023c4c681330c3e146402b81ff1e6216cc18c808900a221c401982710b3a00dc30384ed0626098c064861f06320bf409582e310e205cc0d7848b05b20c5417f43198e263c4a171c0c90c3e1464047898d0112014479880332cd259bc9e282e3063253cc0b585b30b3a0c7627688bb063a50cc36186bd095a461a18ec149064e05ca18cc40108de0b6217ec0c90c3e1464047898d01120144798813705fa00ccb37803729e6261cb5342fd8192187c047898d0112014479882ef05fa53cc724803782d600dc2d98556862b10bc3aa846e85fb0fe4ae442fb83ee205a131c0890515021e2938263247e0972000c3910d8e377c381800110de1f6404342f5896615d440242e58b7e065446f42df880659c40764003800623d216cc003117d0b1600188ca824b000c09242c380062cea15ec0032c790aee00187e28563000ca2d42a780064eca14fc0030aed0a1e0018ada8507000c57d427f80062a4a13cc00314ed09ce0018cb084d7000c5fd426580062c3212ec0030ae5096e0018d0a84af000c6c0425580062aba129c0031a5909460018cec849f000c6d6424d800636da125c0031b7908fe0018c2c846f000c5aa42358006302a119c0031655) (q (ReplayFast.packedGroup 6 0x127c04180bf2b7207e426684c90be20f941f5872f1a6e1504b4a8d8c817f096411b81f9099a13242f883eb0e5e150405f430da1c6152c834430981060f041808a9f07ca0fac544861114f90c0619e8a5084b303cc11b42398472170c03c84cd038108e626685f082c7058c6338c75047231fa097c089012a141497281c12dd2187c07b8478818f08dc18081f90b5e46ec1fc8875025e031c0e08258860308dc0fc887500760aa4b15809b099a4ada17fc2ff149a0c9c53742ff867e0cb462c414f8b9209042009369011e04b448081c1029d0bf62e4824108025844aaf8744852f212489a8296846f0fb411b42dd85ba50440bf824f227e0a4488d4237846e007c17dc03302d50bd602b832f039508de08a823707da0022026c4b500990bc6332804c85db12dc02642e389660132167c4fd00990b1e258804c857b12bc02642b989760132159c56900990a5625f804c850f12f4026417f89720132000c293000102d60bf80b4841f10d43c740fd87ba03f2062c467018903ee2d880fa8293194c0a4405b80b6083a136d4790219036608a80d884c3082418841838b5e21d401e8846803300640c1424f895a013211bc341003d078611a82871bfe08da0c2ce1b030a540416c41d783c2075a122d09b215e000487b423f8ade013203bc0770099087e41b81d082c731fc5b0816318cd076610281d10249032ebc881d9019506ae0fe81aa841b004c00c809c83d308fc10f41e1841a07a44dd40998132135c02641d983b207840ee8f4e847f1b1448442338466436c36290ee84671b0436190d8843f091486c420d9f4607847ac41eb80ca13840d984a883c7265c1c241738ee20b640b3d4ad02d505860e682c3210d05561f380048293132c931412987be18541c1410b8362078c11940e98c12042a010d1ed0041013615e80e91a8e052402682c7116e2ed2074c0e9009a0b1c5da81491cda367a074c0e925ee1dbc0b040e982c21dbc3bb81610ff605842d6842d0dda0fa439e87370ca21c7c1a686d106f60dfa026c14902c21dbc07487b123960134163812902aa05cc0b087b1239604a40aa83e902c204cc2a3876f009a2f5c97b8c11056504a6094816702c21dbc074804d058e05ce601830104c207aa0b3c1610266309a094c0e90f62472c1158167030a04a46b7959b1b4904a60b0876f07c61c5c39d87370c6204a470e88b882531c5c0c281610ede03a43d891cb1a9e58a40c7880f0251059e0b0876f009a352c21683e928ca322c6b982b281d31ec48e5816101d21dbc0b9814902aa020c0b386e1075e369a0aad3052ece05520b9c04d024a05cc0b083010ede0b1c5da815906ae01340f5c187206905ce0b0876f01d21ee444087b10fd2220c1638bb5185605cc6d2839d2b3a47c46b78bf317ca0f8c238417382c21ed441180e9185608347728c2882cf1ee444082c723c22ed20aacd6f113a3692074c1610ede05546b78161009a061409280e9184e087c76840e98f6a1f941638bb5084603a41e38159068a1ebc3d887e92396064c223959b073207ac14a8c8e82ab05841ab83e30e2e1cec39b86310ff609b20a4c04d024904a62e183e30e2e1574a8d89bd0b2e0ae2026d47b02921dbc1638bb51d7201346b78129049e47c443b88831cc61dac0b341498ed61dbc1638bb5025247c443b868b0d9608fc215804d1ade059c1678394825309fc094404d8ede052422882c71bca240c1a4804c82931dbc13f8129058e2ed4127876b02ce47c443b88832b3a05240aa801f066205ca163c2c702c1084610896be858f52443b782bdaee2360a15ac4432f0a1ff444183d10b82237474382b514010ae639b83890e750ad60c786f1101e020a130c151288a0982159d2f71ade0734b0f421d8b8617a20d5c1ab024906c60d883d507a608720d8c19907a206c2154d495012d0a9e24c907b092d0a3e5448a9b144e23dc53e427f817600cc00f40758eee01d213ec5ab07e2076a134c44704121fcc15c965283230644092425981120bea10ac5ad267650ea100c10304d106460c381d082f73a1cb21888682ef05543b7960c82ab130c33c821502aa1bc40bb817b0352063421585ab1c321a2c3a686b9034905de1f1819102aa470c0a1817707663b548e1819107c605540a1827d042a1bc412c820084fb154c298909084b3470c0aa819107c6050c0bb83b30a624244a1592d08403080414342158e2205520c8c2152f1a114c1e0935929ce055437891c30e22064413c8259034a0ccc0e94279831a0ccc0b442599d0e221c18481088323064411a822904fa086a10ac3c126b2114ca7381550de2470c38882211c3209e410083d3032208a410d868b04b108061008283042a09f635c91f084f308d40d283d3050d09a62828136844f42d414890a282ab0f8c113815484b31a347624227844e028212ac1d32b0205a2126c3330505089e3b78226845f1a2c626422788b24a8c21784170d36539c15882270d4e38640d286af2c160632113d2a3085e1a5415891c308b20fe41db830d10ba089a112c225054a0acc8934227a1360a9485f4225a2de0aa488a42218352070c0bd963b0361083e3259340836716b495e40018c9a0002086c0bb0219030613280c104a504360f7801e820f149417a401daa4e00740d9820303fe041c24f879b021a18641a18a672ec900760d98a672afa) (ReplayFast.packedGroup 6 0x294202ec01d155a007c3b783ed00ba520c03c8a7314a2066c4c78a8c80bb007c0638007147a113c1ab820914c6036c78c86951fc645c41688553225500762128007147a007c2e3889d030a3b1c5468aa91456068c2df85ab04ce2a6422b8e5d29d65104378842f154e3c64370850d0e9e21dc41385548017001c51e801f00162ab444e8185151a2aa42df8ae514560d3c3ae8a98801710940038a3d003e002c54c883b056a2a9a005c007147a007c0058aa90a1e28ac07f9695154d002e0038a3d0b82113c00f8195119e25f4546800b1455001e00f85c9000e2a6400e812500ba2a0403d8a8d2a5a2aa4a208a31154d01ee02e8a81003a04940038a99003e1724a2088ed154d017600f800702662a6200ec01f000e2a6400e81331501007600f9467151a001c54c8349155a3ae4554805d145616ac21585c928820334553400780f62a041a68aad003e001c09280b51c1a2a34515837904f5001e1a68aad003a020c03d8a810886007c2e49467000e2a3451583c3068a1bec7318489040e221c444818f02fa1fb4120839b08be0be4539401d80f62a04a968a8d016a007203dc01f02260494a7c8a2b0b560d34556841d28ce2a341f581570106398c03d88870dae473c7628f192a8a01fc50841578226007600e812482270d34556801f022628ac4688edb151a2a9ca598aa9066e228c5314113869a2ab408983d514a1044e2d58e0d08861074454801f045a1f6c46488d30c46054455386d72e8e020c2de88c102da19bc32489a0816b0d34556801f1c1a23b451588cf154e16bc5548511016a0fdc0899422816b16bc0ab8885016a5b2c43a434d803e1da41a6434f803e28ac1a78a3d25fa216c4b5827a869f28ac20f8185010609642df846b02490d36426801e86930d243bf8a6286930cdc3308a98808f011c09d426984d21ec2188c10d01e90c2e185801f06220d241a5c3830fde0762188c30b003e0c441a4c4d10ede5d3a188d58b0617490400f893b0cfd0a4e188801e811b10b4149801f00ba28f4287876f28ca02345464293803e1d745564245867a0bfa0f1c4e700ca13cc09b803b03c6009404e41e389ce0114872829309e604dc01d806526ce193c7458349069600e439682451c2e0a2c185809d0e2637740f1890312921c121a5c4e721ca4674127918886934594127915e852744741279094848b09148a4824f228109162a382930e4e091487c434785320a94886434389e6018a19dd2432e550ce67fd8ff7200e0004804433587ee515a198d0bb1eca013485b432f872200a211bc64d046d0cae27391aa8653179c4bd43259846064c6b44323850e0b1c93291a0863f3a0c73c804d05390c763998098858f0b1c15c918081d34eeca0d80e928310c568d1828723250c4e189918323260b1c7d74313862645f415c8fa08627093c0268fa8853b3db414e8f6a851f0a3c86a43118ede4bda184c5810b064d42147d0ed009a3dda140d3f9050204ea10fc12b043d085618485e7051e0852186c009269604120f7c1ef01ea064c017423d81a226120a3c613028e55c20c4c2c108b247bc0c441a1847a20bc14281a085fb01dc7bb42eb86be4142153c341067e31f214fcfb305c63e8214bc4e9052d0a761718f66821f2d040878be0852f4c8c273831284e33f447eb82e31fa909660038082847308e4121811506820bfa11cd1e5048609fc196833904e507ae0208499050218140f54237898e0e5c9874215a19a096487141f999362db41728c9e829f170c2d685ed0a225d1c29e863d0e5e0764264814e83ef3d9485d81df20c106860e692e7258e500a0cdd3850f26487a0a7c49923b61c740ec40c78b5e001ca1f80828043116401040bf83f60f240d440bd838e07ec12881d311d22de203cc42f2841017e2668178804b0fb411b81f703f201e405f80250b924da40a7824100be3df4ab383f7080600ec00e84e905d612a47578232804b02fc0128041092e08dc0fb81f911d602f2012c23703f200942a0872f0429009605f8079004a07e40638308825f26f4a1f40c78e5e30c4062c5e5107102fe0fb8237012607e417e823703f2075403c80c50e5e07dc04a823901061ca4264854107ca4c8c0148769004a024c05f83eb018e40ac87490cb053a14a45ed40c78bca152c60a8c07091230f2062c5f121ea43b481a84d3053e435205fc2fd183d01e611b81f70e661cac2e285ed137a4d9a012c0bf00f2009405ec041046e019428394730135009603c80bf018e08dc05e802500ca4d7429c85c50302046427a40bd80f24d9a012c079017e031c11b81f700ca212425485c50c0a00940478505025e031434c827105ba02f2012d2ef0052020c186828f09d200942a582e320c50096032809b004a4bbc014884920ce3fac85582971f86066c0d080a504922554263428f851e0af417190d6851f432c0bf90c884b3093c86c4079817e031c11b81f703f20f041f283eb11d64c8c12c8079054e1ca40bc850509d2139c147832b062629ca153d46d06121cac4de407983f208dc05f825903ee170c1538583137a01e43958309a1da435417190f4854f02fc0fb823703f2096447583eb018e50fc399872f068202f4178902d21c614d46c6425980820a9a05fc095093e020c0638259017e0c245d995b907ca2e8205fc0bf0613025424f825906820c2205fc237012a)))) (q (q (ReplayFast.packedGroup 6 0x1642002c00520d21aec836404f8066006405d801f238601d40a680570876018c002810903de0474027849f05e241a2033c0bb003e000c068810900ea470c03180330032001403381ef20c2417c83482a10239019eb85814c80b3538c02c406387d202ec00f8063238600640ea810d00ce04c44d681d880cf00640ea810d25d2073424f92f080c702ec00f800301a204240c7807500660fa402b95630f7a04ca02bc10d04d60c9c0d2404f837e00cc00180192ac6221c3de8e2704963c6c0b84047800602ec064801e8067069c0b340038562000c01987d108a6053401980050176007c34a804f00c61ab400187d108a605dc081801903aa043442e8139026e196cad180af1336011c3628161093e019a023c695008e015a027c0bb003e140c34a800521de0bc402b4003806602ec00f82f500320754002810d0d5e4cc434a80630a061f9c0c28711070e000c16190828067006c190814b04e5006609280bb003e00cc0b58019024a0fb421892a304fe0ac49d580cb00ad006600c8125009e042405d801f02ee1034330827f00da05bc190816880db09fc05d801f0cc205dc086806d01f2478c0e9406d8b5602ec00f827f02ee006c1f881ca8033006409281090182034c036866104fe114ca6b92a307f604b403f819f066607ea03fc279021a398c2de88871116473c3e091f103a602fc114807f0da901b606980c101c6055405180bd038e1a2c991806c81c702ec071801e81a702ec069801e818302ec00f80c101a70fb407240c18176007c01982d901820014330819b10e203a49d740cb800a01b4144921f0c0a3abc007826f044901b600280bb0196007a00cc0050176007c0c280c3024a0fb413f801900da4d5c06080cb90e24ebc04a93cf05e2455414c916e818306a419081ae80db061406183ed0212006413f94d70aa60bdc0028695044a063425280d2803309fc15840058226030432a80bb003e042c036845102ee0f8c145949f29ce050c00c80050caa527cbae80cb0249050e97b87272ed501b608580c12872114caa1814d01821954146814300da385c08980bb003e0064110824d019607bc83840cb8e66032a0a1c0c1280250e4085842f034e4ae49cd966a8217044c0b9810b028a431c08981730216050c16c93310ee105ce16c816782d6055605d801f037a52b406141458176007c0a282d907be059c061414582d60b6408983ef01820a1439981450226030432a80bb003e19b43198165041a0a3a0a2c113024a030432a925d0e66133c08d411382260f9406086550176007c0a282630caa527c1014145822602ec00f817705f5044e0608655009e0fb406940bf821a074c0fd81a304a102f605e8337017d02f60868337017903060608045022605540a28173061a1dc4113817c82e705142ed8112828b05cc0a2818b0e6600120c5c11302e603049008df3066905160b9814d07d2051405041738226030c0abc0bb003e52b416c41558176007c21b823c825b06d41998250822705ac08680bb003e052c096947b02261adc02b833304e60a0c0aa817703de0952089c16b025a51ec0898143031604340ab8317030a1d8416181cd241a422a0abc14b0212043405d801f031a0ccc0b481d304e60a0c0bb81ef02ad04b60a58113031604240b580c128361ccc3b58173025a44540c6862f241a1a44199867d29ee09ca096c14b0176007c3618057212a0ccc096959704e505ce0a580c10176007c0b982d70d86015c1398291226604b4acb417382960634199829104e644dc229862f02e5063608681a5037606ba089c18b021205ac086814b03321dac0dc82a5035206940d7818d085616ac16b81132c1506ee0c68113263d06e6060941b00ae0a648474199878202820c5c16b0182506c158869503160f0415b814b068e06ba0c5c16b0d2a0ac4060941b02960664399862722b2062c8954199856e445489b818b852206ba0bec30d02120434051818d023a5a840d241739d5e48342fc82d282db10ac1e3834504d222da0abc0bb003e2c14ac04133ac52016208ec10d017606940e281af04fa0632089c0bb160a007a060c0570176007c08e829b02e606dc05d801f023a0a6c19383330226272439682b729ce030413984511db638ec092867f04b6094c1e6818b1f09044e3968727021a0424089876b018222e4b10825b04d609cc0b7956304fe17043de927b04c903069e2942511ce4d6413f85db0a820302089c0bb02e6007a033c4a709e604e4033809c81fb043411a883b186103369e288e70131030e061833d0011030e02781c3021a06940cf81990186063205ad251001e4dc2023d54f22910106020804680230044007803b0b51029e99182ca811b043415d407f81c2108c1038345256a1bec73183a3110e09d418291cf061e47c4139407380e607dc0ee81ba80f718e494840218866008407e87430c2901e6155975e80bb01e41f2805d105101e603c81b90a0a0c24942407980f2013e17d804e80f31144414802508de0fe46f2405d894e53c46ee401d852a01348c2400b853e3eba003c00b15020c0454c80070eee2ab2003c00b1502007454683011532007c3b783e9000e28f40468a2b2b722aa407f8aa7061643b435f90d4803b002c540830105262a62005c00b024a0074556805d153209ec54c8007147a113c104801f059a0aa451580a7079e) (q (ReplayFast.packedGroup 6 0x498c84a803d00de0ce204dc01f00da01ec0928079013604ec10f81d680f700c400f814f01361ccc06a4079849e0ae403d8f66807b007c036812b003600c4022803705de23bc6704031829a02fa00ec01d00f201940a79436803b007c00e8275017a0b7403c8065007a053c0708b09006102f603c80bd01c203f49cd86c303c502f600f803d21ad01e6070809a807b038400f813900f600f405e814f024a038c0f3801f00f242e2071c01f205102f603d80bd003e432205ec01f00f60b8c86c407b80f600f601e814f270501ee0bf824f219a053c092807b049e079c813407b849e42dc03cc01f02ad0076070801d00de01e412790a680f3007c854406f8136053c00f9389268d007600e801f21ad007603782bd21c6038404d814f024a019400f8653008a4d9c0c2801d01fe01e4494872b0e6601ec336820d20860394136812d0c0e4b140e4812902b901e6070809b01fe007c3299367003a01140a790ab268e19b49b0803b007a2624b0b80788137007c09c406f81c2007c89e806f027101ee980872b0e6604b2037c07100de1b148bf406f829e4d1c92b803b026500c600f8115013601ec05e82d500de02f415e862d006102f6071912080df02f48bf4037803e013a00ec03701e9002e005801d23460bb48c14061832e064c5a9400d80de13a4006401b8036018408f83bd00e7000c04f406180c20764a1780732ae60262039c06103b250bc08f803900b20cc4083833b040604940398f38820f39e46e6804d1d05018639980610132013c92340618e66047c01c805900c250bc04ec29d013a0a5417690ca813b438c02690cc80c306ac19d972b063e052c923401b803e006a019d0f121ce0a547b8401b8036025408380bf029a0414393855d00b9006e03e811f020e5cac05f814d0e6618bc00d810300c1006e08f80bf02464d5434a809500665cac00d81250ab601bc10f813b013a5bdcab9873882430fdc16f410780824bfa071c2bd2231027609e809c817b02f489e4031a24200c480540bd857a191c9ec9000813709c48c790031bf6451203dcfd3057a3f62030c68f266619ea02ed367126604e2027c08f017500fe030893d013500de39680e28007127c032800300f6028c031804f013653c401f814d0146013c02e932300da02f4012872d0706002484a81072092458c01b9166820f42541c1810712b231aa083c9cd05d5000e03d80250146013c0ea8121012600f40ff8155020e411c825800305c64132083c54702c242dc08390ba82c342f4001c559000505560128121007a07fc049805d007e01ec051804f0a8e07542ac93230ab6000c0aa816102ce05944388a1d0f9620b4871852504b905961af8107055a4a0c3e587f121560594014416782c2433486589ff065e429a0b0d02d20560b8c813415582aa40e481e82e3207505568499099020e425a001c0a30ca613849b0866d01e2121400141218146013c42a40bd8146013c04780bd0a22019438e93b080f7028c0278120806f149c1b28d50803702f400d8037014601ec04c804f00ca127ca78407b893e55ca00dc06d00361cb405e815500f605820b2c39107ad058605d849f0299006e00d8155004a07fc1c180450ab61ce200dc1551be6055401281ff017a156c39c801b2a0d055605e8155093e491a0abc73300d90556102831d00d902b63af80ad0271053e04a804e81e318c4078873680070ca4001414d842a000a0a5c14f0005031e063800280bf017c001412f825e000a0a3c1eb000505166f38002828708ec00141358306000a099c201000504c60d98002825b0874001411d90f6000a089c1790005043677280028217254c001410988e6000a082c1c1000503fea6a800281e703cc00140fd91e6000a075c0eb000503ee07f800281f3249400140f59132000a076c49b000503a644e800281cf21cc00140e593fa000a071c8b50005034eba6800281a3508c00140cba876000a061d4c9000503068f28002817f4b9400140bda5c2000a05dd285000502be34c80028147170c00140958b8a000a047c5ad000502362e3800281131724001407f8a02000a03ec769000501d63b7800280db17c400140678bda000a031c5eb000501662f3800280af16bc001404f8006013c2829479038206049b392e1012a12ac329808f26e2022418c871326c21cb433687690c3e15740b280f7031e07ccb8880c50d36078c618958100f9013e0018095003e1a642f582810429011e15c91a0806704d4001402f8006163c2c385ed0e5e104c2cc85950652131429d401f8a0a000a00dc62f0c6e1ce200cc8a50032574c7af401983ca077c80f400da4864982004c2cf000d0016b0880038176007c0018005001210bc006845302ee006410580d1008e41ca00cc109021a03d400480bb003e00340bb84530066001400180192cc2086c0b68256801b006c00480030176007c027810909862c7c02b8019005e23b40064057800a039a027c3110066001400182cd0176013c11881db0435013e1888019006622dc3d8888300b100260048105006602340618005000600640ea810d0176007c02780fd01f60782027c033083e006416280c3000a000c8f581b12f15011e0a385cc8067000c3148157000500160b983e90066470c001814d00ce03b408f828900ae1004ab7933300c6011c00c804f041e00140c9825b00d6) (ReplayFast.packedGroup 6 0x2c0c895c3077655fca2f80dd08ca26c2007c001099e003a015c0010992007c0208095015e127431983430271006607c801f023a090c0298123001f007c119400b803e04e410f813a800700040058003013d002e0058313001e0064015919905723eca015c29502fe3ea200cc313001e0c547d7400f816a03d4932400b8076003c0058019005a468c0158f2d007201bc39a402b9f5e3cb4000803909d219740309013024a490442484a909ce44948a991ab0056191c1838054805b0064007803b005a00f4005803900c200d40379241109201741a98043052a3e047dc80851ea5010e8da9129010a416a01ecdf7052a3cd201ac061129500b600c800f0016000401d803d0a96020c05192f50cfe491c9fc80351e3a00f42a5800b0ef200b201ecfbb052a46da016c02d052a3ee47c08f5306e2021a016d1b522523f8482d82db010d0066007800b000200e401d801923b6012c01682b303be020c6fb80610e6900b600591a31c2a00d4359832a801f046c016800f0086494a016c001007600f47d784e920264dc48c1802d009a2124928915309ce46ac183864b00aa012409240558492015406380831e163f7408b80a501de01a43d2819d2725013601d8653009a26a42a3805f0e2646ba02fd1ad0ca61bc4363873700be454c11b814906e9017e0388e4d024901367d7804980ee01ea01ed371023601240268043007600f42a581411f750126000803b0092020c2a581412319012601d8fa103be010e03c81248077010c840807f210a00ec8448043210239a473582e3052a41f40a38f5e8077010c840804909aa026c01d40498086420403f8f5f1cd239ac842804d20fa499405a808f1489010e27b806c8077007c04f90851ebe013414a907d21124cac00c8124806f010c108818927e5004e009803b026900beb169324805319fc1a5401d8182007c0a780010ebe012409c806d015a00741d3806b004603fc1f583e50e5200a405981ad022500a600f814f003a026402483eb278a00041f293230ebe00dc8858029039e1b0c1d44029818201241f283eb006e03fc1e08162802f005c001820303fa00a4032825f005e558442482ca805f000c10183e500f2029a014c00304060f941f581fd00fe033499181b6802f000c02f820307ca005c0a2849f0e52020c63c80290df6325a00bc003040607f404a8065076a49043bc942f093205d4057802f006a005c11780d705dd0196001820307d607f404e87330e6201e492880c701a626e202fc00300fa04340fe81450ef20a3a001c0650126053c9db805f0006053c19f800680071bc4001807d029e0224060809704b2001c63e8bd916ca246c64b4097893e019202fc065012600940ff814f00be096439c93fd016e02ec43880968177397c99182772f1e14da04bc029029e019402f8083004a025c63c89350176152c83040bb87260e4482f40b780b601960a78065004a203204bc0250775022676e9363011209041fb80b700ae025c9f840b781123944060802503fe4d8c08c82410f36048418d400380da01fc001809b25de009439d409b80064d9a024c049000101ee00f800680b7023c002401d803a007c0ab804880a7007c98384cf0039013e027894a8063014c19287d5045a00c2029c1970b1a06545a489c5119230c2023c0ff010500d67b78035009a439201ac027006a3cbc77c86330f3900d601a80271d16011c27090cf00de016c252813100a64994030833b00b21cd202dce8b00de490427484e71092252c05a83a900ba016a029ce8b00de490427484e102624fe43bc926523423f7c82b9127202a46cc843813f03ca091c0298365103d01e6101872b0e6604ba023c047006a0b1c8bd4047806a009c7458079008e04c4932919505720c8a03cc035004e01e4023c0b5008d016e8939015236245548d9905700b647641d540798b0a00d40138e8b00f2011e023919480f3499499580b6806b009c7458f9f1f6237b431984950932023c0079251257a138405d40279d16009c7cf8ded1f5a05fc7d380351f6a01be78e809509c2496201acfad02fe3e9c0008ded0cc63a2c01a90f909ca4cb47ae92411efe1384030884912960ea429980831ea20acc042406189c24cb409880518ef206aa01ac6c71f5a05fc7d38ded0cc63a2c9208f7f00a2147c0478ff5075200d47a8805d812a13842994051a4823dfc7d687791ea2149c1788034804f433c0138287052a3a2c791919100a213840988779122d01467918e8b012a13844a58533122d009e14382950cc600048c8805110920a8c8a884e909ce40340929241234a09648918efb0fa61f5c91e802b0f2a20d401382cd01b63f6a028c295050e46447918e8b0146490489182af00ba023c288805080bb490489193f91fb613a43bc900d1e3a414c01383b9234d0116000809e807b00040414031958e01845d34001812a000400f80af0501007600e848700010076000801f027602fc04793f88003007c018806d020a000409c813b00ba028c39387330aba20dc0ec4001800204ac00f803d00da006c018811500ba02fc022818500ae040c08082ab05de32ac4ae8be716f2076c6734001829e007c036803d0062007409b805d008a00ec39685471fe64d1c3938733201e3fe480880011ff900f60188653003e01b403d8125056608fc03c8031003a1cb439387330136))) (q (ReplayFast.packedGroup 5 0x5c0928047296611dc6b286f107be11641be81a08037000400b8125047e00e4003807727de343c00c8bad086a082c28f80eb01a200dc6b28f6b03265e5483340198002147c00b8125000e084c0ad801900fe01dc11f8f6b005e40aa00cc001012a005c2278125020a39b417287b11d6a020a00bc0171b2601f400c8c1f01be5aec03640198002005c6c98185010603a46b2807d011a4c143de91cf00320fac065897e8033000400380d9175a16ac21580171b2603a46b2818501064c143de91cf0e961b5c03e873d0e6e03c4079870d0cd9005e000800701b22eb421585ab040e270400c8c1f25324fbc6668d0f002e03ec04195b91aca0f9422c80211a7e007c3d888772d0a085c3a581510dae0d8c00d81270039007e22785c12396220c1308ee72c521d5ca6f80a90cee1df4088401d84461c2c1f282c1085616ac3d8887704321d3405c868305e60ff416483f92982189424980228037023c22785c1085616ac10385410a7a1b5c285953923c2054c0af88772396220c40c82611dce537c0558675057d005e00080070032307c06c8bad1b1a5a5469f83eb0002113c2e0842b0b56005c0c7962926161ef40a891cf00521d2c36b80c48033000411c8006801f00249328f1d0e790026004801d008a003c04e4009801e002400c801d0002020c240809509ce04944a582b3011e0114033803321c6006c3598026803b00641f2829701820a9c0608001048a226c17f4019801e002400c804f013100660128044802b0054058400980320024394800f0002016401c8073094a129c00d809d003a121419d401da68a0142004c00100e60004004800f21b2435c14a8f688033003c0518019003a032c78e401d97aa000a00cc00100e60272007c00f004a1ccc398800303ea039c932828e801f002c022873305fa0492005c0070003007c04a80af0016000402092448003003c00f8001026e13cc0f44001812a007c00586950192000400780990116024424f811f000a16242c3810b020a047405783030032007409582e905c203f4966802b030e00b41878f6101024dca016c40108b25a8a015c00b012a007c0078099025603f499a811d023e4b3434d869505c20ba417380b90002024424f80c90d0600142c48587021603b400e8125015e0c0c00c957f037a4ffc91b837f251610ec1e08c7d021e00c4ac081f8801f025400f800b0d2a0324a168001000a16242c3810b00da02bc181801d0e5a1ccc334867d099e04ec0c882e705d2033cb8f92368017000400285890b0e007c04a810b020a01b408e80ed003a04940578303003200ac0078139027607c47b180f70206397c393872d0e66) (q (ReplayFast.packedGroup 3 0x343a002c00b0032001400883411759004600080190012030c00680171b26343c09285ab0856090c60f844f000e34fc0ac96952e8a54e40bd8d8d01061b5c3788014801b0d040054009865a002a002c0950002002c00d8063000a00444cf4005812a002c00280630036049403b8039041600240e88f65001a3ce2009c85b021213ac08e40118022004a00dc0c101b1006600c81430011006603a80a0800f000400c8d8d000e020c72280fb1759001e000801b0012001c00b812500ee0654bb382b30f7e1ebc0f6809f02a2076200dc01900b6363200cc019093e006a00cc001000e4fbc6878019175a10d4105844f0456) (ReplayFast.packedGroup 1 0x19000e0014047800d1b26004c000811d00fa0614074807f001e0a3c01f8002800f0034002808f00ae36345d696951a7e001c60f82430012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35024 : (runProg 6 (evenMask 217) (s35024,get4 s35024 0) p35024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h99 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7130 u108 108),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),Z4733,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1489 93),Z5236,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2504 49),Z6046,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z164,Z3879,(R Z7376 u64 64),Z164⟩,⟨Z960,(R (R Z4829 u38 38) u102 102),Z960,Z960⟩,⟨Z1712,(R Z5367 u84 84),Z1712,Z1712⟩,⟨Z2731,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z335 103),Z4163,(R (R Z7486 u16 16) u80 80),(R u103 Z335 103)⟩,⟨(R u24 Z1155 24),Z4967,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2061 103),Z5521,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3022 u60 60),Z6560,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z504,Z4398,(R Z7749 u108 108),Z504⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,(R Z6805 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R (R Z7188 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z718 u80 80),Z4754,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5261,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4002,(R (R Z7409 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z998,(R (R Z4859 u38 38) u102 102),Z998,Z998⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5411 u84 84),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u56 Z2796 56),Z6358,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u24 Z363 24),Z4226,(R Z7546 u108 108),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5001,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2146,Z5550,Z2146,Z2146⟩,⟨(R u124 Z3079 124),(R Z6632 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z530,Z4466,(R Z7818 u108 108),Z530⟩,⟨Z1385,Z5127,Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R (R Z5755 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,(R Z6847 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7216,(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z4779,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z5302,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6190,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z264,Z4055,(R (R Z7440 u16 16) u80 80),Z264⟩,⟨(R u93 Z1070 93),Z4910,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u35 35),(R (R Z5445 u38 38) u102 102),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6412,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4278 u38 38) u84 84) u102 102),Z7592,(R u1 Z420 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5057 u84 84),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2186 u108 108),Z5602,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6710 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R (R Z4517 u38 38) u102 102),Z555,Z555⟩,⟨Z1413,(R (R Z5159 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u45 Z2398 45),Z5956,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3465,(R (R Z6938 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,(R (R Z7296 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z907,Z4803,Z907,Z907⟩,⟨(R u93 Z1594 93),(R Z5335 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6268 u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z300,Z4094,(R (R (R Z7467 u16 16) u64 64) u80 80),Z300⟩,⟨Z1131,(R Z4939 u84 84),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5474 u38 38) u102 102),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u62 Z2965 62),Z6504,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z477,(R (R Z4335 u38 38) u102 102),(R Z7696 u64 64),Z477⟩,⟨Z1322,(R Z5077 u84 84),Z1322,Z1322⟩,⟨Z2244,Z5642,Z2244,Z2244⟩,⟨Z3259,(R (R Z6779 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z575,(R (R Z4598 u38 38) u102 102),Z575,Z575⟩,⟨Z1445,(R Z5207 u84 84),Z1445,Z1445⟩,⟨(R (R Z2460 u16 16) u64 64),Z5998,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3560,(R Z7026 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7150,(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4737,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5241,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z6062,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3883,(R Z7387 u64 64),Z172⟩,⟨(R Z984 u84 84),Z4838,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,(R Z5375 u84 84),Z1736,Z1736⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6328 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4190 u84 84),(R Z7494 u108 108),(R u103 Z342 103)⟩,⟨Z1190,Z4972,Z1190,Z1190⟩,⟨(R (R Z2082 u102 102) u120 120),Z5526,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3028 124),(R Z6602 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z509,Z4422,(R Z7762 u64 64),Z509⟩,⟨Z1360,Z5105,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z5712,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7194 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z722,Z4758,Z722,Z722⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5270,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),Z6128,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4013 u38 38) u102 102),(R (R Z7415 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R u24 Z1002 24),(R (R Z4870 u38 38) u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5421,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u103 Z2830 103),(R Z6374 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z372 24),Z4250,(R Z7556 u64 64),(R u24 Z372 24)⟩,⟨(R u24 Z1209 24),Z5006,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,(R (R Z5558 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u124 Z3085 124),(R Z6644 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z539,Z4475,(R (R Z7826 u64 64) u108 108),Z539⟩,⟨Z1394,Z5133,Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z5769,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3418,(R Z6862 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7240,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4786 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5316 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R Z6206 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z4066,(R (R Z7445 u16 16) u80 80),Z276⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1848 99),Z5453,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2907 49),Z6426,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),Z7607,(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5061,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2193,Z5610,Z2193,Z2193⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6733 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z4526,Z559,Z559⟩,⟨Z1418,Z5177,Z1418,Z1418⟩,⟨(R u109 Z2412 109),Z5966,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R (R Z7301 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z929,Z4812,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5342 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u124 Z2662 124),(R Z6290 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z314,Z4119,(R (R (R Z7471 u16 16) u80 80) u108 108),Z314⟩,⟨Z1141,(R Z4947 u84 84),Z1141,Z1141⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5488,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u124 Z2986 124),Z6524,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z488,Z4347,(R Z7711 u64 64),Z488⟩,⟨Z1329,(R Z5082 u84 84),Z1329,Z1329⟩,⟨Z2251,Z5657,Z2251,Z2251⟩,⟨(R u124 Z3296 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z585,(R (R Z4617 u38 38) u102 102),Z585,Z585⟩,⟨(R u124 Z1452 124),Z5215,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2482 u108 108),Z6006,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3572,(R (R Z7074 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R Z7156 u108 108),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4741,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3978,(R (R Z7400 u16 16) u80 80),Z180⟩,⟨(R u24 Z990 24),Z4843,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1754,(R (R (R Z5383 u38 38) u84 84) u102 102),Z1754,Z1754⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6336 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4202,(R Z7500 u64 64),(R u103 Z346 103)⟩,⟨(R Z1196 u88 88),Z4980,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z5535,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6612,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z513,(R (R Z4434 u38 38) u102 102),(R Z7798 u108 108),Z513⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R (R Z5720 u38 38) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R (R Z7199 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),(R Z4768 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5278 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4022,(R (R Z7419 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u24 Z1006 24),Z4888,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R Z2835 u120 120),Z6384,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4257 u84 84),Z7578,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z5014,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2170,Z5572,Z2170,Z2170⟩,⟨(R u124 Z3093 124),Z6658,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z544,Z4487,Z7833,Z544⟩,⟨Z1403,Z5142,Z1403,Z1403⟩,⟨(R u109 Z2362 109),(R (R Z5796 u38 38) u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7269,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4790 u38 38) u84 84) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5321 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),Z6218,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z4075,(R (R Z7450 u16 16) u80 80),Z287⟩,⟨Z1101,Z4924,Z1101,Z1101⟩,⟨Z1856,Z5458,Z1856,Z1856⟩,⟨(R u113 Z2933 113),Z6434,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4317,(R Z7613 u108 108),Z459⟩,⟨(R u93 Z1293 93),Z5066,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u35 35),(R (R Z5618 u38 38) u102 102),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3211,Z6759,Z3211,Z3211⟩⟩,⟨⟨Z563,Z4551,Z563,Z563⟩,⟨Z1425,(R Z5194 u84 84),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5974,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3498,Z6993,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3861,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z933 u84 84),Z4816,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1654 u88 88),(R Z5347 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2687 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z326 u39 39),Z4134,(R (R Z7475 u16 16) u80 80),(R Z326 u39 39)⟩,⟨(R Z1145 u88 88),Z4954,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5502,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2999,(R Z6542 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z496,Z4374,(R Z7726 u64 64),Z496⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨Z2260,Z5665,Z2260,Z2260⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6789 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4651,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5224,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6020,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3585,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7175,(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4750,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6086,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z189,Z3990,(R (R Z7405 u16 16) u80 80),Z189⟩,⟨(R u24 Z994 24),(R (R Z4850 u38 38) u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5398 u84 84),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u24 Z356 24),Z4211,(R Z7524 u108 108),(R u24 Z356 24)⟩,⟨Z1200,Z4991,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z5542 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6620,Z3038,Z3038⟩⟩,⟨⟨Z524,Z4446,(R Z7807 u64 64),Z524⟩,⟨Z1381,Z5120,Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z5737,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z6840,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7205,(R u1 Z45 1)⟩,⟨Z750,Z4773,Z750,Z750⟩,⟨(R Z1552 u126 126),Z5292,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2554 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z4046,(R (R Z7436 u16 16) u80 80),Z247⟩,⟨Z1042,Z4906,Z1042,Z1042⟩,⟨Z1835,Z5436,Z1835,Z1835⟩,⟨(R u56 Z2846 56),(R Z6398 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4263 u84 84),Z7585,(R (R Z404 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5028 u38 38) u102 102),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6680,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z548,Z4495,(R Z7847 u64 64),Z548⟩,⟨Z1409,Z5151,Z1409,Z1409⟩,⟨(R u45 Z2385 45),(R (R Z5806 u38 38) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3458,(R Z6882 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,Z7280,(R u1 Z99 1)⟩,⟨Z894,Z4799,Z894,Z894⟩,⟨(R u93 Z1590 93),(R Z5329 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6242,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4083,(R (R Z7462 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u24 Z1111 24),Z4931,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,Z5466,Z1871,Z1871⟩,⟨(R u62 Z2952 62),(R Z6446 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z471,Z4326,(R Z7626 u64 64),Z471⟩,⟨Z1309,(R Z5073 u84 84),Z1309,Z1309⟩,⟨(R u99 Z2230 99),Z5632,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6771,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z568,Z4586,Z568,Z568⟩,⟨(R Z1439 u60 60),(R (R (R Z5199 u38 38) u84 84) u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2456 u64 64),Z5986,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R Z7016 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R Z7346 u108 108),Z160⟩,⟨Z953,Z4825,Z953,Z953⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5354 u38 38) u84 84) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4147,(R (R Z7481 u16 16) u80 80),Z331⟩,⟨(R u24 Z1149 24),Z4960,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u56 Z2047 56),(R (R Z5512 u38 38) u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3016,Z6552,Z3016,Z3016⟩⟩,⟨⟨Z500,Z4382,Z7742,Z500⟩,⟨Z1352,(R (R Z5093 u38 38) u102 102),Z1352,Z1352⟩,⟨(R u45 Z2297 45),(R (R Z5675 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z6793,Z3320,Z3320⟩⟩,⟨⟨Z605,Z4675,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5229,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z6030,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3596,(R Z7100 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7145 u108 108),(R u1 Z7 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4734,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5237,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6048,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,Z3880,(R Z7378 u108 108),Z165⟩,⟨Z962,Z4831,Z962,Z962⟩,⟨Z1726,(R Z5368 u84 84),Z1726,Z1726⟩,⟨Z2734,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),Z4166,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z336 103)⟩,⟨(R u24 Z1158 24),Z4968,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2063 103),Z5522,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3023 u60 60),Z6562,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z506,Z4399,(R (R Z7753 u64 64) u108 108),Z506⟩,⟨Z1357,Z5102,Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R (R Z5708 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3710,(R (R Z7189 u16 16) u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z719 u80 80),Z4755,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6114,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z4003,(R (R (R Z7410 u16 16) u64 64) u80 80),Z194⟩,⟨Z999,Z4861,Z999,Z999⟩,⟨(R u99 Z1800 99),Z5418,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u103 Z2827 103),Z6360,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4227,(R Z7547 u108 108),(R u24 Z365 24)⟩,⟨(R u24 Z1206 24),Z5002,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2150,(R (R Z5552 u38 38) u102 102),Z2150,Z2150⟩,⟨(R u124 Z3080 124),(R Z6636 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z531,Z4467,(R (R Z7822 u64 64) u108 108),Z531⟩,⟨Z1386,(R (R Z5129 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5756 u38 38) u102 102),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3385,(R Z6856 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7220 u108 108),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z4783,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),Z5306,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,Z6192,Z2574,Z2574⟩⟩,⟨⟨Z268,(R Z4058 u84 84),(R (R Z7441 u16 16) u80 80),Z268⟩,⟨(R u93 Z1076 93),Z4911,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1843 u35 35),Z5447,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6418,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4286 u84 84),(R Z7596 u64 64),(R u1 Z421 1)⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R (R Z4518 u38 38) u102 102),Z556,Z556⟩,⟨Z1414,(R (R Z5160 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2409 109),Z5958,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R (R Z7297 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z908,(R (R Z4804 u38 38) u102 102),Z908,Z908⟩,⟨(R u93 Z1595 93),(R Z5339 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,Z6278,Z2628,Z2628⟩⟩,⟨⟨Z302,Z4095,(R (R (R Z7468 u16 16) u80 80) u108 108),Z302⟩,⟨Z1138,(R Z4941 u84 84),Z1138,Z1138⟩,⟨(R u103 Z2006 103),(R (R Z5475 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2970 u60 60),(R Z6506 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,Z4341,(R Z7705 u108 108),Z478⟩,⟨Z1323,(R Z5078 u84 84),Z1323,Z1323⟩,⟨Z2246,Z5646,Z2246,Z2246⟩,⟨Z3260,(R (R Z6780 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z579,(R (R Z4599 u38 38) u102 102),Z579,Z579⟩,⟨(R u124 Z1446 124),Z5208,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6000,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3563,(R Z7030 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z7152 u108 108),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4738,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3885,(R Z7391 u64 64),Z174⟩,⟨(R Z985 u84 84),Z4839,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1737 u38 38),(R Z5376 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6330 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z343,Z4194,Z7495,Z343⟩,⟨Z1192,Z4973,Z1192,Z1192⟩,⟨Z2083,Z5527,Z2083,Z2083⟩,⟨(R u124 Z3029 124),(R Z6604 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z510,Z4426,(R Z7767 u64 64),Z510⟩,⟨Z1362,(R (R Z5106 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u109 Z2318 109),Z5716,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u1 Z38 1)⟩,⟨Z724,(R (R Z4759 u38 38) u102 102),Z724,Z724⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5271,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),Z6130,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4014 u38 38) u102 102),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z207 1)⟩,⟨Z1003,(R (R Z4871 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1818,(R (R Z5422 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2831,(R Z6376 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z380,Z4251,(R Z7560 u64 64),Z380⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5007,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2157,Z5566,Z2157,Z2157⟩,⟨(R u124 Z3087 124),(R Z6648 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z541,(R (R Z4478 u38 38) u102 102),(R (R Z7829 u64 64) u108 108),Z541⟩,⟨Z1395,Z5137,Z1395,Z1395⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5773,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3430,(R Z6863 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7241 u108 108),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4787 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5317 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R Z6208 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z4070,(R (R (R Z7446 u16 16) u80 80) u108 108),Z281⟩,⟨Z1091,Z4920,Z1091,Z1091⟩,⟨(R u99 Z1850 99),Z5454,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u84 84),Z7608,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z5611,Z2199,Z2199⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6748,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4527,Z560,Z560⟩,⟨Z1419,Z5178,Z1419,Z1419⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5968,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3493,(R Z6952 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3852,(R (R Z7302 u16 16) u80 80),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z930 u84 84),Z4813,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1639,(R (R (R Z5343 u38 38) u84 84) u102 102),Z1639,Z1639⟩,⟨(R u124 Z2668 124),(R Z6292 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z317,Z4122,(R (R (R Z7472 u16 16) u80 80) u108 108),Z317⟩,⟨(R Z1142 u88 88),(R Z4951 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2013 103),Z5493,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2987 124),Z6528,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z489,Z4350,(R Z7713 u108 108),Z489⟩,⟨Z1330,(R Z5083 u84 84),Z1330,Z1330⟩,⟨Z2253,Z5658,Z2253,Z2253⟩,⟨(R u124 Z3297 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4618 u38 38) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1455 124),Z5217,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6008,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3574,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z7157 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z671,(R (R Z4742 u38 38) u102 102),Z671,Z671⟩,⟨(R u93 Z1498 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3982,(R (R Z7401 u16 16) u80 80),Z182⟩,⟨Z991,Z4844,Z991,Z991⟩,⟨Z1758,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1758,Z1758⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6340 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z347,Z4203,Z7516,Z347⟩,⟨(R Z1197 u88 88),Z4981,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z5536,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z6614,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z518,(R (R Z4435 u38 38) u102 102),(R (R Z7802 u64 64) u108 108),Z518⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R (R Z5724 u38 38) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R (R Z7200 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),Z4770,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5279 u38 38) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4023,(R (R Z7421 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1007 24),Z4897,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1832,Z5430,Z1832,Z1832⟩,⟨(R u56 Z2841 56),Z6386,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4258 u84 84),Z7580,(R Z401 u80 80)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5022 u38 38) u102 102),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R u124 Z3096 124),Z6660,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z545,Z4491,Z7834,Z545⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z5797 u38 38) u102 102),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3452,(R Z6873 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7273 u108 108),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4792 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5322 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6224,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z290,Z4078,(R (R Z7451 u16 16) u80 80),Z290⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨Z1857,Z5459,Z1857,Z1857⟩,⟨(R u113 Z2939 113),Z6436,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z465,Z4318,(R (R Z7617 u64 64) u108 108),Z465⟩,⟨(R u93 Z1299 93),Z5067,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R (R Z5619 u38 38) u102 102),Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6763 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4555 u38 38) u102 102),Z564,Z564⟩,⟨Z1427,(R Z5195 u84 84),Z1427,Z1427⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5976,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3500,(R Z6994 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R Z7319 u64 64),Z141⟩,⟨Z934,(R (R Z4817 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1655 u80 80),(R Z5351 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2688 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,Z4138,(R (R Z7477 u16 16) u80 80),Z328⟩,⟨Z1146,Z4955,Z1146,Z1146⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5509,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z3011,(R Z6544 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z497,Z4377,(R Z7729 u64 64),Z497⟩,⟨Z1346,Z5090,Z1346,Z1346⟩,⟨(R Z2265 u60 60),Z5666,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3317,(R (R Z6790 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4654,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5225,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6022,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3589,(R Z7088 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z7177,(R u65 Z26 65)⟩,⟨Z696,Z4751,Z696,Z696⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6090,Z2522,Z2522⟩⟩,⟨⟨(R Z190 u84 84),Z3993,(R (R Z7406 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u24 Z995 24),Z4852,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1762 u97 97),(R Z5402 u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2787,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z357,Z4215,Z7525,Z357⟩,⟨(R u24 Z1202 24),(R (R Z4993 u38 38) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2128 109),Z5544,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3043,Z6622,Z3043,Z3043⟩⟩,⟨⟨Z525,Z4447,Z7808,Z525⟩,⟨Z1382,Z5121,Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z5738,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R Z6841 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z7208 u108 108),(R u65 Z62 65)⟩,⟨Z767,Z4774,Z767,Z767⟩,⟨Z1553,Z5293,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,Z4050,(R (R (R Z7437 u16 16) u80 80) u108 108),Z249⟩,⟨(R u29 Z1044 29),Z4907,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z5438,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6406,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4266 u84 84),(R Z7587 u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1218 24),Z5042,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2183 u108 108),(R (R Z5589 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6694,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨Z1410,Z5152,Z1410,Z1410⟩,⟨(R u45 Z2386 45),(R (R Z5810 u38 38) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3460,(R Z6883 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R Z7282 u64 64),(R u1 Z100 1)⟩,⟨Z904,Z4800,Z904,Z904⟩,⟨(R u93 Z1591 93),(R Z5330 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z6250,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4085 u38 38) u102 102),(R (R Z7463 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R (R Z1894 u38 38) u39 39),Z5467,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u62 Z2953 62),Z6494,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z472,Z4327,(R Z7629 u64 64),Z472⟩,⟨Z1311,(R Z5074 u84 84),Z1311,Z1311⟩,⟨(R u99 Z2235 99),Z5633,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3237 u61 61),(R Z6772 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z569,Z4587,Z569,Z569⟩,⟨Z1440,(R Z5201 u84 84),Z1440,Z1440⟩,⟨(R Z2457 u16 16),Z5988,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3517,(R Z7017 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R Z7352 u64 64),Z161⟩,⟨Z954,Z4826,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,(R (R Z4154 u38 38) u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),Z332⟩,⟨(R u24 Z1151 24),Z4961,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2048,Z5515,Z2048,Z2048⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨Z501,Z4383,Z7743,Z501⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨(R u45 Z2302 45),(R (R Z5679 u38 38) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩,⟨⟨(R Z612 u80 80),Z4690,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6034,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,Z7120,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7148,(R u1 Z11 1)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4735 u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5238 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z6050,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z166,Z3881,(R (R Z7382 u64 64) u108 108),Z166⟩,⟨Z979,Z4833,Z979,Z979⟩,⟨(R Z1734 u38 38),(R Z5372 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z340,Z4186,(R (R (R Z7488 u16 16) u64 64) u80 80),Z340⟩,⟨Z1160,Z4969,Z1160,Z1160⟩,⟨(R u103 Z2065 103),(R (R Z5523 u38 38) u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3024 u60 60),Z6564,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z507,Z4402,(R Z7758 u64 64),Z507⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z5710,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,Z6808,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R (R Z7191 u16 16) u80 80),Z35⟩,⟨(R Z720 u80 80),Z4756,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5267,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R (R Z7412 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 Z1000 24),Z4867,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5419,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2828,Z6362,Z2828,Z2828⟩⟩,⟨⟨Z366,Z4230,(R (R Z7551 u64 64) u108 108),Z366⟩,⟨(R u24 Z1207 24),(R (R Z5003 u38 38) u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2151,(R (R Z5553 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u124 Z3082 124),(R Z6638 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z532,Z4469,(R Z7823 u108 108),Z532⟩,⟨Z1388,Z5131,Z1388,Z1388⟩,⟨(R u45 Z2333 45),(R (R Z5760 u38 38) u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7224,(R u65 Z67 65)⟩,⟨Z776,(R Z4784 u84 84),Z776,Z776⟩,⟨(R u29 Z1564 29),(R Z5313 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z6194,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u38 38),Z4062,(R (R Z7442 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R u93 Z1077 93),(R (R Z4912 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1845 99),Z5448,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6422 u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u84 84),(R Z7605 u108 108),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5059,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u108 108),Z5607,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z3175 62),(R (R Z6716 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z557,(R (R Z4519 u38 38) u102 102),Z557,Z557⟩,⟨Z1415,(R (R Z5164 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5962,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3488,(R (R Z6941 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3848,(R (R Z7299 u16 16) u80 80),(R u99 (R u65 Z118 65) 99)⟩,⟨Z926,Z4806,Z926,Z926⟩,⟨Z1604,(R Z5340 u84 84),Z1604,Z1604⟩,⟨(R u56 Z2647 56),Z6284,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z305,Z4099,(R (R (R Z7469 u16 16) u80 80) u108 108),Z305⟩,⟨Z1139,(R Z4942 u84 84),Z1139,Z1139⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5476 u38 38) u102 102),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u124 Z2975 124),(R Z6508 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,Z4342,Z7707,Z483⟩,⟨Z1327,(R (R (R Z5079 u38 38) u84 84) u102 102),Z1327,Z1327⟩,⟨Z2247,(R (R Z5654 u38 38) u102 102),Z2247,Z2247⟩,⟨Z3261,(R (R Z6782 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z580,(R (R Z4602 u38 38) u102 102),Z580,Z580⟩,⟨(R u124 Z1449 124),Z5212,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2469,(R Z6002 u108 108),Z2469,Z2469⟩,⟨Z3566,(R (R Z7069 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7153 u108 108),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4739,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5246,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z6074 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3886,(R Z7394 u64 64),Z176⟩,⟨(R Z986 u84 84),(R (R Z4840 u38 38) u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1752,(R Z5377 u84 84),Z1752,Z1752⟩,⟨(R u62 Z2752 62),(R (R Z6332 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4197,Z7496,(R u103 Z344 103)⟩,⟨Z1193,Z4974,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5531,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),Z6606,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z511,Z4430,(R Z7768 u64 64),Z511⟩,⟨Z1363,Z5108,Z1363,Z1363⟩,⟨(R u109 Z2319 109),(R (R Z5718 u38 38) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z6817 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7196 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z741,Z4761,Z741,Z741⟩,⟨(R u93 Z1527 93),Z5272,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6138,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4015 u38 38) u102 102),(R (R Z7417 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1004,(R (R Z4875 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1829,Z5424,Z1829,Z1829⟩,⟨(R u103 Z2832 103),Z6378,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z386,(R Z4253 u84 84),(R Z7563 u64 64),Z386⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5011,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2158,Z5567,Z2158,Z2158⟩,⟨(R u124 Z3089 124),(R (R Z6650 u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z542,(R (R Z4479 u38 38) u102 102),(R (R Z7831 u64 64) u108 108),Z542⟩,⟨Z1396,(R (R Z5139 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u109 Z2356 109),Z5774,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R Z6864 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7242,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4788 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6210,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z4071,(R (R Z7447 u16 16) u80 80),Z284⟩,⟨Z1095,(R Z4921 u84 84),Z1095,Z1095⟩,⟨(R u99 Z1851 99),(R (R Z5455 u38 38) u102 102),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2927 113),Z6430,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4313,(R Z7611 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),Z5063,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5612,Z2205,Z2205⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,Z4531,Z561,Z561⟩,⟨Z1421,Z5182,Z1421,Z1421⟩,⟨(R u109 Z2420 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,(R Z6958 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R Z7303 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z931 u84 84),Z4814,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1645,(R Z5345 u84 84),Z1645,Z1645⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6294 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z321,(R Z4126 u84 84),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z321⟩,⟨(R Z1143 u88 88),Z4952,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5494,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u124 Z2988 124),Z6538,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z491,Z4366,(R (R Z7717 u64 64) u108 108),Z491⟩,⟨Z1341,(R Z5087 u84 84),Z1341,Z1341⟩,⟨Z2255,Z5662,Z2255,Z2255⟩,⟨Z3300,(R (R Z6787 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4619 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1458 124),Z5221,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6012,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3575,(R (R Z7078 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7158,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4744,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z5251,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),Z6082,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,(R Z3986 u84 84),(R (R Z7403 u16 16) u80 80),Z185⟩,⟨Z992,Z4848,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R (R Z5385 u38 38) u84 84) u102 102),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6342 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z353,Z4206,Z7517,Z353⟩,⟨(R Z1198 u88 88),(R (R Z4982 u38 38) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z5537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6616,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z519,Z4442,Z7803,Z519⟩,⟨Z1376,Z5117,Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z6834,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5280 u38 38) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6154,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4026,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u24 Z1008 24),Z4904,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z5432,Z1833,Z1833⟩,⟨(R u56 Z2843 56),Z6390,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4261 u84 84),Z7582,(R Z402 u88 88)⟩,⟨(R u24 Z1215 24),(R (R Z5023 u38 38) u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2179,Z5580,Z2179,Z2179⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6670 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z546,Z4493,(R Z7841 u64 64),Z546⟩,⟨Z1407,(R (R Z5148 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2382,(R (R Z5801 u38 38) u102 102),Z2382,Z2382⟩,⟨Z3454,Z6875,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R (R Z7277 u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4794 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5326 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z4079,(R (R (R Z7452 u16 16) u64 64) u80 80),Z294⟩,⟨(R u24 Z1107 24),(R (R Z4928 u38 38) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1863,Z5463,Z1863,Z1863⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨Z466,Z4322,Z7618,Z466⟩,⟨Z1304,Z5068,Z1304,Z1304⟩,⟨(R Z2215 u35 35),(R (R Z5620 u38 38) u102 102),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z565,Z4562,Z565,Z565⟩,⟨Z1430,(R Z5197 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2424 109),Z5978,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3501,(R Z7009 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z158,Z3868,(R Z7331 u64 64),Z158⟩,⟨Z936,Z4819,Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5352 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2693 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z329,Z4142,(R (R (R Z7478 u16 16) u64 64) u80 80),Z329⟩,⟨(R Z1147 u88 88),(R (R Z4957 u38 38) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2027 103),Z5510,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3012,Z6546,Z3012,Z3012⟩⟩,⟨⟨Z498,Z4378,(R Z7731 u64 64),Z498⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨(R Z2266 u60 60),(R (R Z5673 u38 38) u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3318,(R (R Z6791 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z594,Z4670,Z594,Z594⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5226 u38 38) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z7094 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,(R Z7181 u108 108),(R u65 Z28 65)⟩,⟨Z714,(R Z4752 u84 84),Z714,Z714⟩,⟨(R u29 Z1503 29),Z5258,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6098 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3998,(R (R Z7407 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u24 Z996 24),Z4854,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5403 u84 84),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u56 Z2789 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4218 u38 38) u102 102),Z7526,(R u24 Z359 24)⟩,⟨(R u24 Z1203 24),Z4996,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2133 u97 97),Z5545,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3044,(R Z6626 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z528,Z4449,(R Z7811 u64 64),Z528⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z5742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,Z6842,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7209,(R u65 Z63 65)⟩,⟨(R Z771 u80 80),(R (R Z4775 u38 38) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z5297,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,Z4051,(R (R Z7438 u16 16) u80 80),Z258⟩,⟨(R u29 Z1057 29),Z4908,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,Z5442,Z1837,Z1837⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6408,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z406,(R Z4267 u84 84),(R Z7590 u108 108),Z406⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5046,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2184 u108 108),Z5593,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6698 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨Z1411,Z5156,Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z5856,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3462,(R (R Z6886 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7291 u64 64),(R u1 Z102 1)⟩,⟨Z905,Z4801,Z905,Z905⟩,⟨(R u93 Z1592 93),(R (R (R Z5331 u38 38) u84 84) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6252,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4086 u38 38) u102 102),(R (R Z7464 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1127,Z4936,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5468,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2963 62),Z6496,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z475,(R (R Z4333 u38 38) u102 102),(R Z7631 u64 64),Z475⟩,⟨Z1317,(R Z5075 u84 84),Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z5637,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3244,Z6774,Z3244,Z3244⟩⟩,⟨⟨Z573,(R (R Z4594 u38 38) u102 102),Z573,Z573⟩,⟨Z1442,(R Z5202 u84 84),Z1442,Z1442⟩,⟨(R (R Z2458 u16 16) u64 64),Z5990,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3524,(R (R Z7021 u64 64) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3876,(R Z7361 u64 64),Z162⟩,⟨Z957,Z4827,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5364 u38 38) u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4155 u38 38) u102 102),(R (R Z7484 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u24 Z1152 24),Z4965,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u56 Z2049 56),Z5516,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3019,Z6556,Z3019,Z3019⟩⟩,⟨⟨Z502,(R (R Z4385 u38 38) u102 102),(R Z7747 u64 64),Z502⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨(R u45 Z2308 45),Z5693,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3323,Z6800,Z3323,Z3323⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4691,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5234,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2500 49),Z6038,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3614,(R Z7121 u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7149,(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4736,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z5240,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z6058,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z167,Z3882,Z7383,Z167⟩,⟨Z980,Z4837,Z980,Z980⟩,⟨(R Z1735 u38 38),(R (R (R Z5373 u38 38) u84 84) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2743 62),(R (R Z6326 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4187,Z7490,(R u103 Z341 103)⟩,⟨Z1167,(R (R Z4970 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2074,Z5525,Z2074,Z2074⟩,⟨(R u124 Z3026 124),(R Z6566 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z508,Z4418,Z7759,Z508⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z5711,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7192 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4757,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5268 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6126,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4007,(R (R Z7413 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u24 Z1001 24),(R (R Z4869 u38 38) u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5420,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u103 Z2829 103),Z6364,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4231,Z7552,(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5005,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2152,(R (R Z5554 u38 38) u102 102),Z2152,Z2152⟩,⟨(R u124 Z3083 124),(R Z6640 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z536,Z4471,(R Z7824 u108 108),Z536⟩,⟨Z1391,Z5132,Z1391,Z1391⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5768,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7238,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4785 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5314 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6202,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z4063,(R (R (R Z7443 u16 16) u64 64) u80 80),Z275⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1847 99),Z5449,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2895 49),(R Z6424 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4293 u84 84),Z7606,(R u65 Z440 65)⟩,⟨Z1278,Z5060,Z1278,Z1278⟩,⟨Z2189,(R (R Z5608 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u62 Z3176 62),(R Z6730 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z558,Z4525,Z558,Z558⟩,⟨Z1416,Z5172,Z1416,Z1416⟩,⟨(R u109 Z2411 109),Z5964,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,(R (R Z6944 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z125 65)⟩,⟨Z927,Z4808,Z927,Z927⟩,⟨Z1606,(R Z5341 u84 84),Z1606,Z1606⟩,⟨(R Z2652 u60 60),Z6288,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z308,Z4118,(R (R (R Z7470 u16 16) u80 80) u108 108),Z308⟩,⟨Z1140,(R (R (R Z4943 u38 38) u84 84) u102 102),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5480 u38 38) u102 102),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u124 Z2976 124),Z6518,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,Z4343,Z7709,Z486⟩,⟨Z1328,(R Z5081 u84 84),Z1328,Z1328⟩,⟨Z2249,Z5656,Z2249,Z2249⟩,⟨Z3263,(R (R Z6783 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z581,(R (R Z4603 u38 38) u102 102),Z581,Z581⟩,⟨Z1451,(R (R Z5213 u38 38) u102 102),Z1451,Z1451⟩,⟨Z2475,(R Z6004 u108 108),Z2475,Z2475⟩,⟨Z3569,(R (R Z7071 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7155 u108 108),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4740,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5247,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z6076 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3974,(R (R Z7398 u16 16) u80 80),Z178⟩,⟨Z988,Z4842,Z988,Z988⟩,⟨Z1753,(R Z5381 u84 84),Z1753,Z1753⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6334 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4198,Z7498,(R u103 Z345 103)⟩,⟨(R Z1195 u88 88),Z4978,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z5533 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u124 Z3031 124),Z6608,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z512,Z4431,(R Z7797 u108 108),Z512⟩,⟨Z1368,Z5109,Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R (R Z5719 u38 38) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z6829,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R (R Z7197 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z742,Z4767,Z742,Z742⟩,⟨(R u93 Z1528 93),Z5276,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6142 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4021,(R (R Z7418 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1005,Z4884,Z1005,Z1005⟩,⟨Z1830,Z5425,Z1830,Z1830⟩,⟨(R u103 Z2833 103),Z6382,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z392,(R Z4254 u84 84),(R Z7565 u64 64),Z392⟩,⟨(R u24 Z1212 24),(R (R Z5012 u38 38) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2159,Z5571,Z2159,Z2159⟩,⟨(R u124 Z3091 124),Z6656,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z543,Z4486,(R (R Z7832 u64 64) u108 108),Z543⟩,⟨Z1400,Z5141,Z1400,Z1400⟩,⟨(R u109 Z2359 109),Z5782,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3434,(R (R Z6868 u64 64) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z87,Z3767,Z7245,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4789 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5320 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z6212,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z4074,(R (R Z7448 u16 16) u80 80),Z285⟩,⟨(R u24 Z1098 24),Z4923,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u99 Z1854 99),Z5457,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2928 113),Z6432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4314,(R Z7612 u108 108),Z455⟩,⟨(R u93 Z1292 93),(R (R Z5064 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u35 35),Z5616,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6757 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z562,Z4535,Z562,Z562⟩,⟨Z1424,Z5186,Z1424,Z1424⟩,⟨(R u109 Z2421 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,(R Z6991 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3857,(R (R Z7305 u16 16) u80 80),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z932 u84 84),Z4815,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5346 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4130,(R (R Z7474 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1144 u88 88),Z4953,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5498,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2997 u126 126),Z6540,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z492,Z4370,Z7718,Z492⟩,⟨Z1342,Z5088,Z1342,Z1342⟩,⟨Z2257,(R (R Z5663 u38 38) u102 102),Z2257,Z2257⟩,⟨(R u124 Z3309 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4650,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1460 u84 84),Z5223,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2485 u80 80),Z6014,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3582,(R (R Z7080 u16 16) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R Z7173 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4745,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6084,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3987 u84 84),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z188 u84 84)⟩,⟨Z993,Z4849,Z993,Z993⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R (R Z5389 u38 38) u84 84) u102 102),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6344 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z354,Z4207,(R Z7521 u64 64),Z354⟩,⟨(R Z1199 u88 88),Z4986,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z5541,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),Z6618,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,Z4443,Z7804,Z522⟩,⟨Z1380,(R (R Z5118 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z5733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R Z6838 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7202,(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z4772,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6156,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z4027,(R (R Z7434 u16 16) u80 80),Z244⟩,⟨Z1009,(R Z4905 u84 84),Z1009,Z1009⟩,⟨Z1834,(R (R Z5434 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6392,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4262 u84 84),Z7583,(R (R Z403 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5024 u38 38) u102 102),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2180,Z5587,Z2180,Z2180⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6676,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z547,Z4494,(R Z7842 u64 64),Z547⟩,⟨Z1408,Z5150,Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R (R Z5802 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,(R Z6877 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7278,(R u1 Z91 1)⟩,⟨Z883,(R Z4798 u84 84),Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z5328 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4082,(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z295 u102 102)⟩,⟨(R u24 Z1108 24),Z4930,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u108 108),(R (R Z5464 u38 38) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2946,Z6444,Z2946,Z2946⟩⟩,⟨⟨Z470,Z4325,(R Z7622 u64 64),Z470⟩,⟨Z1307,Z5072,Z1307,Z1307⟩,⟨(R u99 Z2229 99),(R (R Z5624 u38 38) u102 102),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6768,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z567,Z4563,Z567,Z567⟩,⟨(R Z1437 u60 60),(R Z5198 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2435,Z5980,Z2435,Z2435⟩,⟨Z3505,Z7010,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3873,Z7345,Z159⟩,⟨Z941,Z4821,Z941,Z941⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5353 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2694 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4146,(R (R Z7480 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1148,Z4959,Z1148,Z1148⟩,⟨Z2030,Z5511,Z2030,Z2030⟩,⟨Z3015,Z6548,Z3015,Z3015⟩⟩,⟨⟨Z499,Z4381,(R Z7741 u108 108),Z499⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨(R Z2268 u60 60),(R (R Z5674 u38 38) u102 102),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4671,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),(R Z6026 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3595,Z7099,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7187 u64 64),(R u65 Z29 65)⟩,⟨Z715,Z4753,Z715,Z715⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5259 u38 38) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),Z6106,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3999,(R (R Z7408 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z997,Z4858,Z997,Z997⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5407 u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u56 Z2792 56),Z6350,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z360,(R (R Z4219 u38 38) u102 102),(R Z7530 u64 64),Z360⟩,⟨(R u24 Z1204 24),Z4997,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,Z5546,Z2136,Z2136⟩,⟨Z3051,(R Z6630 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z529,Z4450,(R Z7816 u64 64),Z529⟩,⟨Z1384,Z5126,Z1384,Z1384⟩,⟨Z2329,(R (R Z5754 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3382,Z6843,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7212,(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z4777,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z4054,(R (R Z7439 u16 16) u80 80),Z261⟩,⟨Z1065,Z4909,Z1065,Z1065⟩,⟨Z1838,Z5443,Z1838,Z1838⟩,⟨(R u56 Z2852 56),Z6410,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u84 84),Z7591,(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5050,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2185 u108 108),(R (R Z5599 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,Z4515,Z554,Z554⟩,⟨Z1412,(R (R Z5158 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z5954,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,(R (R Z6932 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R (R Z7294 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z906,Z4802,Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5333 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),Z6262,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4087 u38 38) u102 102),(R (R Z7466 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1128,(R Z4938 u84 84),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5472,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2964 62),Z6502,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z476,(R (R Z4334 u38 38) u102 102),Z7692,Z476⟩,⟨Z1321,(R Z5076 u84 84),Z1321,Z1321⟩,⟨Z2243,Z5638,Z2243,Z2243⟩,⟨Z3258,(R Z6778 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z574,(R (R Z4595 u38 38) u102 102),Z574,Z574⟩,⟨(R u124 Z1443 124),(R Z5203 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5992,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3525,Z7022,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R Z7370 u108 108),Z163⟩,⟨Z959,Z4828,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5366 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z334,Z4162,(R (R (R Z7485 u16 16) u64 64) u80 80),Z334⟩,⟨(R u24 Z1154 24),Z4966,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2050 56),Z5520,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3020 u60 60),Z6558,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4387 u38 38) u102 102),(R Z7748 u108 108),Z503⟩,⟨Z1355,Z5097,Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),Z5697,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3325,Z6801,Z3325,Z3325⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4706,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5235,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2502 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3615,(R Z7127 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35024 ok35024)
