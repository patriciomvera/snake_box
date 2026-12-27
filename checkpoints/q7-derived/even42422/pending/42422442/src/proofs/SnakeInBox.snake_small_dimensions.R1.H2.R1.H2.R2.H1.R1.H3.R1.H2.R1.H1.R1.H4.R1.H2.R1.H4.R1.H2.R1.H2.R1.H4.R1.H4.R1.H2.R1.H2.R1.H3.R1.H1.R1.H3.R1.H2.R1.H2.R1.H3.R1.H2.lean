import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s26943 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490139) (lf 90119) (lf 90119)) (node (lf 130304812884133) (lf 139648446742556) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 1130517864806744072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 129756331606096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900812293645844612) (lf 13087719478) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 1130538759554515012) (lf 134154513055892) (lf 134154513055892)) (lf 7852679251)) (node (node (lf 12282159239) (lf 810742501865848876) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 9298077833243826683932) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 9003074032256896827400) (lf 6510338135) (lf 6510338135)) (lf 66528440393833)) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 900815588220796974) (lf 13758931077) (lf 13758931077)) (node (lf 7986864231) (lf 7674728322658879438870) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 98967589650476) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 1130531059214909452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368015970476)) (node (node (lf 42334217805837) (lf 14362001443) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1130533264412213352) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114419)) (node (node (lf 85837127663780156267462668) (lf 1144008874291871788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 8855337967672552390696) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 91268860657676) (lf 123709958095056) (lf 123709958095056)) (lf 1024123)) (node (node (lf 2751782949) (lf 963882483530252364) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1044936279626416164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 7583670313) (lf 112161863598126) (lf 7583670313) (lf 7583670313)) (node (lf 62127843434569) (lf 1130538756333289492) (lf 62127843434569) (lf 62127843434569)) (lf 132507192058031)) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 131956428636256) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 6124985639985762959368) (lf 778315) (lf 778315)) (lf 2023543)) (node (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 9297942734051098345516) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315)) (lf 9335178535360133824700)) (node (node (lf 101716168319113) (lf 1117010366271782998) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047094345) (lf 9371864829330008408128) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 8560172046994641551398) (lf 136904835899593) (lf 136904835899593)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470512451469747699730) (lf 1130531060959739942) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 62129722695761)) (node (node (lf 1946329107) (lf 1144003926019784732) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 7379481341585722294300) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (lf 136905775440087)) (node (node (lf 125906229469349) (lf 1135007169977540662) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 9371864818334892130348) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 8707908119275567382548) (lf 15906709733) (lf 15906709733)) (lf 3482023)) (node (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 9372062992111659581512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 8560181070686570725444) (lf 16040943819) (lf 16040943819)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 100066832859176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1130537656016338952) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 130857722298476) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 13422362659) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 138551351017536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151175) (lf 1130533262130511942) (lf 5839151175) (lf 5839151175)) (lf 16577880275)) (node (node (lf 1543675913) (lf 864785697394393132) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 1144000075715428380) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 6124958620587021942796) (lf 8523604055) (lf 8523604055)) (lf 1693419988264583272)) (node (node (lf 127005338443943) (lf 963880277192015939) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848834) (lf 9150503890549486485550) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 108861718052886) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 112161729380396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806791) (lf 1130538755796418572) (lf 61028331806791) (lf 61028331806791)) (lf 69826572574799)) (node (node (lf 112710479093899) (lf 15033720928) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967255) (lf 1130534364192292972) (lf 8120967255) (lf 8120967255)) (lf 16443662517)) (node (node (lf 1237135) (lf 864786790262095907) (lf 1237135) (lf 1237135)) (node (lf 16980091053) (lf 918826688195428392) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 8560172032700990390284) (lf 942187) (lf 942187)) (lf 2056435)) (node (node (lf 7046766631) (lf 1117004870861127756) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 7527172400960118521908) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 7305793448880598712356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862459154472) (lf 131953073193006) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 62128917192781) (lf 1130512368188047382) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788374758)) (node (node (lf 9961593105863866925062) (lf 774708756574732316) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136902151184567) (lf 136355548954736) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827037) (lf 8707529810309797806088) (lf 1827037) (lf 1827037)) (lf 69826975260759)) (node (node (lf 1400995) (lf 1116991671687995444) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 828752501322055700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 115457101795695841518534718)) (node (node (lf 828755251310133384) (lf 1135024766928781398) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614661) (lf 9298276011418640646208) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 114360350015526) (lf 136905372803241) (lf 136905372803241)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764670996) (lf 109963377180726) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16309215443) (lf 16845684774) (lf 16309215443) (lf 16309215443)) (lf 13577312605488510992464)) (node (node (lf 10537312403) (lf 810740302842593320) (lf 10537312403) (lf 10537312403)) (node (lf 417835) (lf 9297942725255005323292) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 12349145096) (lf 6241755165) (lf 6241755165)) (lf 140204310421687)) (node (node (lf 6641602578041397330052) (lf 900825483422752832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9298276000423524368428) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7305649325995941199894) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 1135019264605536332) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 129755526299716) (lf 1941613) (lf 1941613)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 11274928168) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1130484879725854732) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309)) (node (node (lf 11476770955) (lf 13690830883) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 117661166649416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 16845946950) (lf 65426781003847) (lf 65426781003847)) (lf 2007157)) (node (node (lf 153933104447496) (lf 94568939372588) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107765) (lf 9298239962830412316700) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 828743704692031500) (lf 1843423) (lf 1843423)) (lf 136905641238713)) (node (node (lf 127005875364007) (lf 1117002666804314179) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 1116988373153202222) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 129752439291926) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1130534357884059662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438324271)) (node (node (lf 112711552835717) (lf 16107044931) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 16643981390) (lf 135801968418967) (lf 135801968418967)) (node (lf 991319) (lf 1130538762373087342) (lf 991319) (lf 991319)) (lf 16712114405)) (node (node (lf 122058542596238) (lf 1008901984982138926) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362592311) (lf 9150548923247225389096) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 8707754992490189996044) (lf 1990885) (lf 1990885)) (lf 14020088513050675216444)) (node (node (lf 57727112224777) (lf 117660831105102) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 9371864823832450269238) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 114360215797796) (lf 136905372803303) (lf 136905372803303)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 10067337238) (lf 132505178579145) (lf 132505178579145)) (lf 1144046262788341934)) (node (node (lf 95667109314694) (lf 900827138327379996) (lf 95667109314694) (lf 95667109314694)) (node (lf 136901614280873) (lf 139654620758136) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827027) (lf 828752500516749320) (lf 1827027) (lf 1827027)) (lf 69826975031351)) (node (node (lf 88255274414894044227608610) (lf 864791194952532022) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 936849887495585812) (lf 7047258181) (lf 7047258181)) (lf 1148555359906676926)) (node (node (lf 1044936279962452104) (lf 1135039058432458864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614601) (lf 8265060189303468556360) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063144) (lf 13154844740) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 138004548485228) (lf 14161584277) (lf 14161584277)) (lf 132507057856721)) (node (node (lf 12147990677) (lf 963862690173468712) (lf 12147990677) (lf 12147990677)) (node (lf 1548459) (lf 9297978754052024352796) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 8560181037701221892104) (lf 16980386013) (lf 16980386013)) (lf 135805189939383)) (node (node (lf 8412526040113556504708) (lf 963877535526600768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7231871356900223533078) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 3020201997) (lf 109961632350236) (lf 3020201997) (lf 3020201997)) (node (lf 1053954476615417994) (lf 1144052852273938510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 8781587036667273412678) (lf 68727060930605) (lf 68727060930605)) (lf 3162451)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 136350717116456) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 138001058463756) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965)) (node (node (lf 13624500363) (lf 639011) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 138551887888456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (lf 68727329300533)) (node (node (lf 1286173) (lf 1116987276527599660) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 7379481348182792060968) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297)) (lf 1121531563521933496)) (node (node (lf 8486285992611741450374) (lf 1144024267454660680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 9298276001523035996206) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 828753601907441700) (lf 16040911015) (lf 16040911015)) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 4362461225) (lf 98967723868206) (lf 4362461225) (lf 4362461225)) (node (lf 44535523156041) (lf 138001058529300) (lf 44535523156041) (lf 44535523156041)) (lf 110620845065368920025317422)) (node (node (lf 918828891447050372) (lf 16644595832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991305) (lf 16846340214) (lf 991305) (lf 991305)) (lf 139104664461493)) (node (node (lf 15101075613) (lf 1144009973803499566) (lf 15101075613) (lf 15101075613)) (node (lf 8523341879) (lf 9372080988917983051816) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (lf 1139548161054703836)) (node (node (lf 128104447402149) (lf 136352529055822) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 9150485886046581620800) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 1044936279760633894) (lf 136904835915945) (lf 136904835915945)) (lf 3506491))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 12080234548) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 1130533259848810532) (lf 131955422757064) (lf 131955422757064)) (lf 62129856946257)) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424628740264) (lf 7379472334386467536924) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056403) (lf 828753600028393480) (lf 2056403) (lf 2056403)) (lf 136905775538359)) (node (node (lf 99517413531813) (lf 918834384642531382) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 900814488709169196) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 7674737328758622568468) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 7181033515) (lf 1135043453861691459) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1135017065582280776) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 15839199340) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211591))) (node (node (node (lf 9740205152082650513412) (lf 12080144436) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 1130512371275055172) (lf 16443285653) (lf 16443285653)) (lf 132507124990160)) (node (node (lf 5838921751) (lf 1116999921246863400) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 9298023790048298139676) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 8781587002582412951560) (lf 16980353229) (lf 16980353229)) (lf 9150697582724241866934)) (node (node (lf 30239724199943) (lf 1135012670153392192) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369576645) (lf 7527136368864564609070) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 91269531746326) (lf 7449944167) (lf 7449944167)) (lf 3326223)) (node (node (lf 90673421238057828838834188) (lf 123155772080156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1130494775062216712) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 129755660517446) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211609))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1130531058946473992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 130855843250256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 12886237248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269451923604) (lf 16845930564) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986896979)) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1080949679992717340) (lf 1548349) (lf 1548349)) (node (lf 6510338127) (lf 129751499767816) (lf 6510338127) (lf 6510338127)) (lf 8121147509)) (node (node (lf 88859811120682653817520134) (lf 109956397858883) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8855337970971087274030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 8560172038198548529174) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 100067101294636) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 1130533258238197772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298226494919463764140)) (node (node (lf 9887652997285959254020) (lf 14362632278) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957911) (lf 131955086458956) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 1130534363923857512) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905641320629)) (node (node (lf 10537312397) (lf 1144021519279570988) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 9150485872852442087464) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1062950676525318156) (lf 843877) (lf 843877)) (lf 1040507)) (node (node (lf 22542605918217) (lf 1080976068271767619) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528773) (lf 864790089736650804) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1062950678135930916) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 7583834157) (lf 11677581358) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192783) (lf 16845537300) (lf 62128917192783) (lf 62128917192783)) (lf 140203907735727)) (node (node (lf 43433863536651) (lf 17046683715) (lf 43433863536651) (lf 43433863536651)) (node (lf 101717107974313) (lf 136354475212896) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007711) (lf 7231790284410349322248) (lf 1007711) (lf 1007711)) (lf 69827109511255)) (node (node (lf 352291) (lf 918833285130903604) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 9371729710346070769708) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 130851414065166) (lf 1925283) (lf 1925283)) (lf 14093884496544902529118)) (node (node (lf 128105521160357) (lf 1117010368419266646) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416009) (lf 1116998268757852224) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899561) (lf 107763280150566) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 136350381572163) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761491) (lf 1130533259983028262) (lf 1761491) (lf 1761491)) (lf 7584194665)) (node (node (lf 1946329093) (lf 1144021518205829148) (lf 1946329093) (lf 1946329093)) (node (lf 499739) (lf 783712102304301084) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 936849886690279432) (lf 8389402717) (lf 8389402717)) (lf 136905775440055)) (node (node (lf 99517413499013) (lf 1135014320695902262) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1116987273641574444) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 129752305074196) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 9372081006510169096264) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 108864805060676) (lf 16040943787) (lf 16040943787)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 105564391079976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1130538755527983112) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 135255768875116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 13423108168) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 1130534361642156102) (lf 7986667591) (lf 7986667591)) (lf 16577880243)) (node (node (lf 188437) (lf 878307491996762156) (lf 188437) (lf 188437)) (node (lf 8389140541) (lf 9150548916650155622428) (lf 8389140541) (lf 8389140541)) (node (lf 8523604047) (lf 7305550241306580729868) (lf 8523604047) (lf 8523604047)) (lf 136905775554793)) (node (node (lf 100616656707719) (lf 1080973869248479299) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 9298077843139431333934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 114359276273686) (lf 6912794663) (lf 6912794663)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 11543363628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 16845471756) (lf 44535523106831) (lf 44535523106831)) (lf 69826572574767)) (node (node (lf 112711552835723) (lf 15033172035) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 14362001486) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 1130537662727225452) (lf 794711) (lf 794711)) (lf 139104933028069)) (node (node (lf 1564823) (lf 864786796906020910) (lf 1564823) (lf 1564823)) (node (lf 16980091037) (lf 9150503887250951602216) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 8707745985290935238668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056427)) (node (node (lf 57727112241161) (lf 1135019269370642508) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 900818886755680308) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 8560172045895129923620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 136351119769646) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (lf 9372026984762366017710)) (node (node (lf 1216014783430647814) (lf 810737553593761820) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 136901614297257) (lf 138554572243056) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (lf 69826975260727)) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 7084369473998944649260) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (lf 1148555360443678942)) (node (node (lf 1044936279962468516) (lf 1144031964036055126) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 9372062987713613070400) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 8707908129171172032550) (lf 132506789159081) (lf 132506789159081)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 138001998348358) (lf 14430134419) (lf 14430134419)) (lf 132507192107241)) (node (node (lf 12147925139) (lf 819747502097350696) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 9371729701549977747484) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 8707745983091911983112) (lf 8389369885) (lf 8389369885)) (lf 135805995245751)) (node (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9372062976718496792620) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9076536757075279380502) (lf 15906676933) (lf 15906676933)) (lf 3293449)) (node (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1144026463994495052) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 130855037943876) (lf 68727060930667) (lf 68727060930667)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 117659019165736) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 1130485979237498892) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605)) (node (node (lf 13624254603) (lf 13691543628) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1130531063778312272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68727597867123)) (node (node (lf 237595) (lf 1008900885470511148) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 9298275991627431346204) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 82472767504396) (lf 17114587351) (lf 17114587351)) (lf 136905708437736)) (node (node (lf 127005875298439) (lf 1117002671837872200) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023044231) (lf 1135002771931119662) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 130851950936086) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 3154485289) (lf 136350985551916) (lf 3154485289) (lf 3154485289)) (node (lf 100949364644900102929465358) (lf 1130538755930636302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438291535)) (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 16912449614) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967241) (lf 16846274670) (lf 8120967241) (lf 8120967241)) (lf 136905641205941)) (node (node (lf 1581213) (lf 1080959579020197934) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 108861046964236) (lf 1876163) (lf 1876163)) (lf 14020088513050138345532)) (node (node (lf 7046766601) (lf 131948912164931) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 9150548930943806783542) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 8707908128071660404772) (lf 132506789404873) (lf 132506789404873)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 16845553686) (lf 132506252353741) (lf 132506252353741)) (lf 1144045712696983726)) (node (node (lf 5570207763) (lf 918823944650850332) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184553) (lf 139654889193596) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827019) (lf 7305649318299359805448) (lf 1827019) (lf 1827019)) (lf 113038991888536552793096246)) (node (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 9298023798844391161900) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 12349243412) (lf 7047258149) (lf 7047258149)) (lf 9408965512754617893054)) (node (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 9150503904843137646664) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 13289062470) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443400341) (lf 138004682702958) (lf 16443400341) (lf 16443400341)) (lf 1085498367919587536)) (node (node (lf 12147925125) (lf 1008898686447255592) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 7379562406379015110684) (lf 2056381) (lf 2056381)) (node (lf 1810637) (lf 8707754990291166740488) (lf 1810637) (lf 1810637)) (lf 9372063017957968363734)) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 7527091332868290822190) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 7305658333195195957270) (lf 15369543845) (lf 15369543845)) (lf 3293453)) (node (node (lf 7315234853) (lf 112160655638556) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 9371954913417183887446) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 114362497499206) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 138549740404776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1130511268005314572) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167116)) (node (node (lf 909820592747806859) (lf 1335374) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437512784544503578646) (lf 139651399532616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 1130538760359821392) (lf 135804116066455) (lf 135804116066455)) (lf 13724936103172250681444)) (node (node (lf 10478020865789331144716) (lf 1116999921515298860) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 7896026211044618059816) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905708339384)) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9372062977818008420398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 7305658340891777351716) (lf 16577781959) (lf 16577781959)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 7583686697) (lf 100067235512366) (lf 7583686697) (lf 7583686697)) (node (lf 53331750412365) (lf 1130512368053829652) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735787)) (node (node (lf 918828892453707914) (lf 16912769148) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076626847213796245654) (lf 136353804124246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248956272712) (lf 7231754255613330292744) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 16980549813)) (node (node (lf 15033958556) (lf 1144021519413788718) (lf 15033958556) (lf 15033958556)) (node (lf 8523341871) (lf 6715398563727063498796) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 82472901722126) (lf 1892547) (lf 1892547)) (lf 1139548161054703804)) (node (node (lf 101716168335497) (lf 138551552344142) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047028805) (lf 9298059838636526469184) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 12349390886) (lf 136905372803301) (lf 136905372803301)) (lf 3522875))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430988) (lf 16845668388) (lf 131956429430988) (lf 131956429430988)) (lf 7584211053)) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 9150359765465805717532) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056395) (lf 7674593206973476683784) (lf 2056395) (lf 2056395)) (lf 140204444672231)) (node (node (lf 95119098552453) (lf 963870386754863158) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 918828887218683948) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549)) (lf 3326211)) (node (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 8855401035659521736776) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 15973417070) (lf 7449976939) (lf 7449976939)) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 13087703092) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702859493557) (lf 109964048269376) (lf 134702859493557) (lf 134702859493557)) (node (lf 134155184259268) (lf 1130533261996294212) (lf 134155184259268) (lf 134155184259268)) (lf 132507124957392)) (node (node (lf 12282159251) (lf 1134999476013858856) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 9371810766343270563868) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 114358336749576) (lf 14832738461) (lf 14832738461)) (lf 9372063017957162926262)) (node (node (lf 56628540203047) (lf 1135014321366990912) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495621) (lf 864786791201767470) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 936849887629803542) (lf 7986815079) (lf 7986815079)) (lf 3408153)) (node (node (lf 95119232770189) (lf 131951865233436) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 138001058430984) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 130855172161606) (lf 139104396091627) (lf 139104396091627)) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 95668786282536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1130533257969762312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 135253889826896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 109962438189190) (lf 12885450816) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184144532) (lf 1130517868967493702) (lf 134155184144532) (lf 134155184144532)) (lf 16577896691)) (node (node (lf 14429905047) (lf 819749694678155308) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 1116978477548552220) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 5534662810227242549260) (lf 8523620447) (lf 8523620447)) (lf 8121147497)) (node (node (lf 100617059377319) (lf 109964249645128) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9371846805035894243374) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 107762206408726) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007367613317292)) (node (node (lf 9887797121270128132100) (lf 14362001475) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669491) (lf 136353133035596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1130538761970434152) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980549875)) (node (node (lf 14832345229) (lf 810743601377476654) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 9298059825442386935848) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 12349177868) (lf 876647) (lf 876647)) (lf 2072827)) (node (node (lf 57727112241189) (lf 1080976073842098252) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 8855301945472603127860) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1107986674409717796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 7583834153) (lf 117659421818926) (lf 7583834153) (lf 7583834153)) (node (lf 53331750395977) (lf 1130494776001740822) (lf 53331750395977) (lf 53331750395977)) (lf 140203773485231)) (node (node (lf 43433863536647) (lf 17047249022) (lf 43433863536647) (lf 43433863536647)) (node (lf 136901614297269) (lf 138553498501216) (lf 136901614297269) (lf 136901614297269)) (node (lf 778267) (lf 7305577260705321746440) (lf 778267) (lf 778267)) (lf 69827109511223)) (node (node (lf 1351843) (lf 98961281540148) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 8559964871516177481748) (lf 1990851) (lf 1990851)) (lf 14093884496544902398014)) (node (node (lf 128104447385737) (lf 1135024764781297750) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1135012667535769664) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 7674737338654227218470) (lf 128108474212521) (lf 128108474212521)) (lf 3506497))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 139650057355316) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1990867) (lf 1130534359494672422) (lf 1990867) (lf 1990867)) (lf 7584194641)) (node (node (lf 3557007381) (lf 774711505823563816) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 8855220867485170778140) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1044936277747367944) (lf 6510321693) (lf 6510321693)) (lf 136905775308983)) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1135001672419491884) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 130851816718356) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 15772016811) (lf 92369446043676) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747592) (lf 1080976068271784012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 114362363281476) (lf 15772246187) (lf 15772246187)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 109962437656616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 16845438984) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597)) (node (node (lf 2885787659) (lf 13422362691) (lf 2885787659) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 112163608428616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 1130537660177088582) (lf 5839052823) (lf 5839052823)) (lf 16309182643)) (node (node (lf 188425) (lf 900827139401121836) (lf 188425) (lf 188425)) (node (lf 4094074925) (lf 8855446047466539712540) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 8707502790911056789516) (lf 15101321431) (lf 15101321431)) (lf 136905775554745)) (node (node (lf 127005875314855) (lf 1080973874818842696) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 8707908120375079010326) (lf 16040927463) (lf 16040927463)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 117659287601196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 1130511268139532302) (lf 61028331806735) (lf 61028331806735)) (lf 62129856700463)) (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 15033172046) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885321) (lf 16846258284) (lf 8120885321) (lf 8120885321)) (lf 16980582645)) (node (node (lf 1564815) (lf 900815587817930787) (lf 1564815) (lf 1564815)) (node (lf 9298023808193998979228) (lf 1116985074618318888) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581)) (lf 2072701)) (node (node (lf 2751766537) (lf 1144026468625399884) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 918833285265195060) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 107763145932836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 1130538756467507222) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1080995317913796782)) (node (node (lf 11745222795) (lf 819744752848519196) (lf 11745222795) (lf 11745222795)) (node (lf 106115288703145) (lf 139654083887216) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 8707538817509052563464) (lf 1810635) (lf 1810635)) (lf 69826975162455)) (node (node (lf 1351717) (lf 1135006070465912884) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 7305658332095684329492) (lf 7315726437) (lf 7315726437)) (lf 1148555360443678910)) (node (node (lf 1044928033423917192) (lf 1144031966183538774) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 9372081002112122585152) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 127554489745446) (lf 136904835670185) (lf 136904835670185)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 12214452278) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 138002669437008) (lf 16309182611) (lf 16309182611)) (lf 132507192107217)) (node (node (lf 99516339626117) (lf 900812295390167080) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 7084369465202851627036) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 107761266884616) (lf 1843421) (lf 1843421)) (lf 140204310323415)) (node (node (lf 8412490009117514285188) (lf 105558351282211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512800755778) (lf 7527082325669036064814) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 90170020102166) (lf 15906676901) (lf 15906676901)) (lf 3326217)) (node (node (lf 3020251173) (lf 100066027552796) (lf 3020251173) (lf 3020251173)) (node (lf 13758980235) (lf 1080981565829988430) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 8560226107782356140102) (lf 68726792478797) (lf 68726792478797)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590573)) (node (node (lf 11476787339) (lf 13690830915) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 131954818023496) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1130533262801600592) (lf 135804116164807) (lf 135804116164807)) (lf 68727597867109)) (node (node (lf 221203) (lf 1080958479508570156) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 9372062967922403770396) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 828752500785184780) (lf 1827031) (lf 1827031)) (lf 1121531563521933496)) (node (node (lf 6715398561535624495238) (lf 1135017065582231619) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 1144009971320078382) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 134150485868566) (lf 16577847527) (lf 16577847527)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3228021) (lf 4630683653) (lf 4630683653)) (node (lf 4362461229) (lf 138550008840236) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929432590) (lf 16845488142) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291503)) (node (node (lf 774704907278172292) (lf 16644333688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010591510958326464662) (lf 17046683726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794697) (lf 1130538762775740532) (lf 794697) (lf 794697)) (lf 16712114357)) (node (node (lf 1843357) (lf 1116988376039227438) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 9150666016837537234984) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 114358605185036) (lf 1876131) (lf 1876131)) (lf 114852565098911132447113276)) (node (node (lf 101716168335525) (lf 131954482479182) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416069) (lf 7527172407557188288576) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 127554355527716) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 1130494776941264932) (lf 132506252353737) (lf 132506252353737)) (lf 1974385)) (node (node (lf 10134659219) (lf 918841536836894748) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992488) (lf 7379454319987958022172) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056415) (lf 8707601867903835865096) (lf 2056415) (lf 2056415)) (lf 140204444672243)) (node (node (lf 88255274414891845003001860) (lf 900819985864613942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 9371810775139363586092) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 7305793440084505690132) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 3154485291) (lf 1144046257687216240) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 9298077857433082495048) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 13960151120) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 136351656640566) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482309) (lf 138005219573878) (lf 16443482309) (lf 16443482309)) (lf 132507124990184)) (node (node (lf 810733704834072708) (lf 1080971124227833896) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 864776895597117468) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 108860778528776) (lf 2072797) (lf 2072797)) (lf 9372063017957968363702)) (node (node (lf 30239724216359) (lf 1116998268757762112) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512599404548) (lf 9297978763947629002798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 8560036930209727168534) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162383)) (node (node (lf 7315234829) (lf 10469621788) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 9298276037806919712880) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 9003056051943247773766) (lf 68726792429645) (lf 68726792429645)) (lf 3342675)))) (node (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 139649252048936) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 1130512367516958732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 639043) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 13690847308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951430) (lf 13959299099) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13724918087124272316468)) (node (node (lf 10478164998020038606868) (lf 1135001675037114412) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 900812289685913640) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 7305658327697637818380) (lf 15101321425) (lf 15101321425)) (lf 136905574121656)) (node (node (lf 8486322024707295297670) (lf 112155421147203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 9372080992216517935150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 8707610890496253411364) (lf 16577781927) (lf 16577781927)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 7583834159) (lf 105564793733166) (lf 7583834159) (lf 7583834159)) (node (lf 62127843434573) (lf 1130533258775068692) (lf 62127843434573) (lf 62127843434573)) (lf 132507192090799)) (node (node (lf 7527046286980775231620) (lf 16912449603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 7305541231908302716936) (lf 778333) (lf 778333)) (lf 16443547829)) (node (node (lf 1335331) (lf 819754099167117364) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515)) (lf 1139548161054572732)) (node (node (lf 128105521160359) (lf 139651063988302) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899512329) (lf 9150503900445091135552) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 7305793449980110340134) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430984) (lf 138001058676774) (lf 131956429430984) (lf 131956429430984)) (lf 7584211049)) (node (node (lf 945853788350218387) (lf 1134996726765027356) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1116998273120764072) (lf 9297933718055750565916) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1126021967398977738) (lf 8560036922513145774088) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 140204444672215)) (node (node (lf 125905692598437) (lf 1080963977066709046) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9150503889449974857772) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 108861583835156) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 11745468587) (lf 1144050653250650179) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 9150548940839411433544) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 16376070260) (lf 16040960235) (lf 16040960235)) (lf 3293511))) (node (node (node (lf 92368171745412) (lf 12215148598) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960373522580) (lf 1130534361507938372) (lf 120960373522580) (lf 120960373522580)) (lf 132506990739664)) (node (node (lf 14429642899) (lf 1144006675268616232) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 9150485866255372320796) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 8707908112678497615880) (lf 16980353181) (lf 16980353181)) (lf 9372058511608756486326)) (node (node (lf 88858040197222780681601030) (lf 1144021520621748288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 9298023799943902789678) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 12349259798) (lf 7047274567) (lf 7047274567)) (lf 3424537)) (node (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1130511267736879112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 8707908152260916215888) (lf 132507057873101) (lf 132507057873101)) (lf 3391835))))) (node (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 98967321215016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 9003074085033454960744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109962438189188) (lf 13087801408) (lf 109962438189188) (lf 109962438189188)) (node (lf 6936804533563976614036) (lf 136352327729216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1130531063107223622) (lf 1761367) (lf 1761367)) (lf 16443662515)) (node (node (lf 963870385950048390) (lf 864785690750451747) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 1134992876326469660) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (lf 8121131113)) (node (node (lf 96218610196615) (lf 963880282359513160) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 918829986730311726) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 7674737329858134196246) (lf 7986798663) (lf 7986798663)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 109962706092076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 1130537656284774412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1957999)) (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 16846225512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664576181)) (node (node (lf 990895282651824268) (lf 819750800632234030) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 9371846801737359360040) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 7305793435686459179020) (lf 942183) (lf 942183)) (lf 2089211)) (node (node (lf 2751782921) (lf 1117004865827602499) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 9298023803242437673012) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 12349374500) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474180087848) (lf 123156980039726) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 62127843418185) (lf 1130511268676403222) (lf 62127843418185) (lf 62127843418185)) (lf 140203773452463)) (node (node (lf 1215997189164187654) (lf 756690503801831452) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288719529) (lf 139653010145376) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 7674512142180183867400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440148023)) (node (node (lf 1368227) (lf 1080962874132160564) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 810742496161595436) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 82473304375316) (lf 1990819) (lf 1990819)) (lf 14093884496544365527102)) (node (node (lf 128105521160329) (lf 1135024762163740739) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028745) (lf 1144019866924728384) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803273) (lf 8560226090190170095654) (lf 136905372803273) (lf 136905372803273)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 105565330604086) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728659) (lf 1130538757541249062) (lf 1728659) (lf 1728659)) (lf 7584161873)) (node (node (lf 99516339626131) (lf 774711499381112872) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 9150368772665060474908) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 1062950676256882696) (lf 8389369933) (lf 8389369933)) (lf 140204310421719)) (node (node (lf 125905692565637) (lf 1144021519950659638) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 1144008871808450604) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6125057705276382412822) (lf 15638241445) (lf 15638241445)) (lf 3178761)) (node (node (lf 15771984011) (lf 94568469331996) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249731208) (lf 1117004865827618892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 127556503011396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539277)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 112161460944936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1130481581190922252) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091565)) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 13422411848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 1130538759688732742) (lf 7986667543) (lf 7986667543)) (lf 9224480056519836713138)) (node (node (lf 172041) (lf 918841537910636588) (lf 172041) (lf 172041)) (node (lf 4094074909) (lf 9150666010240467468316) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 6051198665889813790732) (lf 17114603743) (lf 17114603743)) (lf 136905775456441)) (node (node (lf 100617059360903) (lf 1117002669690388552) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 1080959575597367342) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 127553416003606) (lf 16577798375) (lf 16577798375)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 123156845821996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1130512367651176462) (lf 61028197523471) (lf 61028197523471)) (lf 69826438324303)) (node (node (lf 112710479093893) (lf 16107462768) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 16107044942) (lf 135802102669463) (lf 135802102669463)) (node (lf 712777) (lf 1130537662861443182) (lf 712777) (lf 712777)) (lf 139104933028021)) (node (node (lf 1826959) (lf 900815593925050414) (lf 1826959) (lf 1826959)) (node (lf 1564735) (lf 8855401018067335692328) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8560181039900245147660) (lf 1925349) (lf 1925349)) (lf 14020088513050675347516)) (node (node (lf 7046766629) (lf 117653516173379) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 7896107283534492270646) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 8560181053094384680996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3473789) (lf 1006706695) (lf 1006706695)) (node (lf 7717969971) (lf 139649654702126) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 10066550806) (lf 123709085556937) (lf 123709085556937)) (lf 1144046262788374702)) (node (node (lf 11745222791) (lf 864780749122306076) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184565) (lf 138555109113976) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 82472499068936) (lf 2056413) (lf 2056413)) (lf 69826975162423)) (node (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 2089151) (lf 864785691690139692) (lf 2089151) (lf 2089151)) (node (lf 7852597349) (lf 8560036929110215540756) (lf 7852597349) (lf 7852597349)) (lf 1148555360443547838)) (node (node (lf 1044936279962468488) (lf 1117024657037197379) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 918844280381472840) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063176) (lf 130853024677926) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 11543273516) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 117659958689846) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443400389) (lf 138004280049768) (lf 16443400389) (lf 16443400389)) (lf 132507192074449)) (node (node (lf 10537312389) (lf 918826693899681832) (lf 10537312389) (lf 10537312389)) (node (lf 1548467) (lf 9150404801462079504412) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037)) (lf 140204310192311)) (node (node (lf 8412526037914533249156) (lf 107215269249088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 9297969756748374245422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 828753600967917590) (lf 16443547845) (lf 16443547845)) (lf 3195149)) (node (node (lf 7315234859) (lf 105563585773596) (lf 7315234859) (lf 7315234859)) (node (lf 15772246155) (lf 1135043453861691470) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 8707800060372300988486) (lf 68727060930637) (lf 68727060930637)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 7449468943) (lf 131952670539816) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 1130494775330652172) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845)) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 1130534362313244752) (lf 118211661586583) (lf 118211661586583)) (lf 68727597867061)) (node (node (lf 221195) (lf 1080971124496269356) (lf 221195) (lf 221195)) (node (lf 8389107741) (lf 7084324435803647606824) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 7231862344203410636812) (lf 2089183) (lf 2089183)) (lf 136905708437688)) (node (node (lf 8486322024707362447522) (lf 1135017070347386952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 9371909855430677545006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 135249997512726) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 7583686701) (lf 139649520484396) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (lf 69826438094895)) (node (node (lf 918820095354028164) (lf 16643981379) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991329) (lf 16846323828) (lf 991329) (lf 991329)) (lf 16980549861)) (node (node (lf 1843393) (lf 1135002774548742190) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 9372062974519473537064) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 139104664527037)) (node (node (lf 92919941079177) (lf 136347495546947) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 8855337980866691924032) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 936849888703545382) (lf 136904835915977) (lf 136904835915977)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 1130531060825522212) (lf 123159329734856) (lf 123159329734856)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 963877533110681628) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 7084324429206577840156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 136905775538391)) (node (node (lf 88255274414894044026257412) (lf 918834390481076278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 7527172396562072010796) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 7674728321559367811092) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 3154468875) (lf 1135043456478969976) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 9371864833728054919240) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579047833768) (lf 1062977067757174888) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439))) (node (node (node (lf 4899282953) (lf 12080930868) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 2056376) (lf 14832672917) (lf 14832672917)) (lf 1085498367919587536)) (node (node (lf 1237015) (lf 1116985077504344104) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 9150449837458353291292) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 8707800026287440527368) (lf 1810589) (lf 1810589)) (lf 9372063017957968232630)) (node (node (lf 56628540153895) (lf 1116999922857476160) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758963909) (lf 9371765740242601426990) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 9076545764274534137878) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 2056219) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 127556637229126) (lf 68726792233005) (lf 68726792233005)) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 95669054717996) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1130517865075179532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8855504637150434525356)) (node (node (lf 42333143932939) (lf 1597518) (lf 42333143932939) (lf 42333143932939)) (node (lf 11437512784544503480342) (lf 117661435084876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999917328870719638) (lf 16846028880) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104933028083)) (node (node (lf 10478164998020038606860) (lf 1135014320024813612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 7896107275837910876200) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 8707610877302113878028) (lf 15101305041) (lf 15101305041)) (lf 2056315)) (node (node (lf 1384489) (lf 112163272900684) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 4362444841) (lf 109962840309806) (lf 4362444841) (lf 4362444841)) (node (lf 53331750412361) (lf 1130534358286712852) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735783)) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 139652339056726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 76974940848136) (lf 761931) (lf 761931)) (lf 9298276040563618513076)) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 783720898397323308) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 12349194254) (lf 1990891) (lf 1990891)) (lf 1139548160517701820)) (node (node (lf 128104447402121) (lf 1080981565829988419) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 9298077853035035983936) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 7674728331454972461094) (lf 132506789388457) (lf 132506789388457)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (lf 7584211025)) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 7084333436405832597532) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525)) (lf 140204444672183)) (node (node (lf 99517145063557) (lf 1135007172595253302) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 114359142055956) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 11611234443) (lf 1144050657881211000) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 9371909869724328706120) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 7674737355146901635140) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 109960357789828) (lf 12214362166) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025317) (lf 12885540928) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184259220) (lf 1130537660042870852) (lf 134155184259220) (lf 134155184259220)) (lf 7986913395)) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 9298059818845317169180) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 127552476479496) (lf 1826911) (lf 1826911)) (lf 2039929)) (node (node (lf 88859811120685952419553314) (lf 918844280247222339) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369609413) (lf 9371810776238875213870) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 7305793441184017317910) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 103915460010125) (lf 138548935098396) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1130512367248523272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 127557308317776) (lf 132507057873069) (lf 132507057873069)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p26943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162c2178f7910561ef43bc80ca9ef310bc2ed865b0c711dd642187748aaf07d42ab83fb1ec13dde3d282489eeb00ec0414f73807e01fa3dac8570f6a0baa79fc141034e3cfa7b8c583085e0e2a1ccc36507a60e6241ec1471cd91216369883d0f39120624084cb09093dbe0e380849edb00ec03e47db81921dde3bb87da9ed714bc3264f6989ae134c24e4f67807201f23d2c7a50f293d9617882269ec700e403f4f5187b23d427afc363008a3d7a136c27904da0c027b0c5db0bf13ce679c87dc9ebf106c1c144198832103426e4f5d892a13727adc21101a13d660918041016d3d5e36a85489eab015479e483d8f7a20f27a9c14703353d462b285d49e9f177430f4f4d855a066a7a5c35b00560dca7a4c5dd0c993d1e2438293020d3b960f283008f9b3b943e64f4580563cb27a1c1410b120a540c14f418282162c0c14eab8b263aaa79fc21303013cf61ae858709160e3279dce6f0fb13ce6402879a9e6f134c20e4f358a7e194a799c5ab1e633b4440c4f2f842a0602796c35b0ab60dca252c6f50c8a1522251c4a309a21292745c0731d153cae23184a09e531a142b785489e4f01040918efc8ed70a5478f42f5900a1daa15ec06301050aee15d82f505793c962b187110ba93c7e0a08f1e9e4708443274f218e9e194a3bbc8390eed3c7e2bf805b03053c76342870d0df10e561b28394852301b41cc428d85220bbc1464e6d80e639b223ac6df08e93c6e0a2804302d1189606a80f48c43189429786209e330bcc17687508f4320bc3d04f178afa16aa78ac57302e111c623884dc9e271a1435f4f118d0a15bc35f42a985520a941804f0f868a0ad2410c7bd1041054e09f802f03ee054a786c0f105151bee04780b88def1bdc29c86fa9e17051c0cec59d03393a0619f8e809e1303440ef808f04191eee17587c90f753c1e28a849c9e0b0a6c781c85b0f6721043d94f01840e083c0ef80b69dff1bd437982b3093d3bf604780b69df711943474833908a20ca77cc14903be008276fc0551dbd3bde108864c9deb004c2a44ef38b160e2e1ae838a9de30d7402f838c8f1f1e3c41bc827106d3bbe12883009ddb051c2cc85489dd719443b3483f875a20fa774c1bb0b3201940cc4ee780f21e363c68ee5908a1da2771c81d0f4f20e43d34ee18b52060476dc65110311e9642187a4907f20fc76d80789dbf0d741c58edd80f21f5c76dc8430ecd3b660ee82269daf110c5084ed58a921ca434484dc907f0d740a087950fae060c363838c82af04fc73381568ebf1d7c41f4ed386161cba1b8c35b06e13b4642187d69d9f04fc0a9472f8e421cba766c06300fd3b2e2c685ce9d9319340ee83009d8f15441dd85aa9d8b1aec39e40bf8a2e0d3c3a840bb8176001c05f4ec389e60ddc20f4ec18e4e144c377874e9d7f171c228867c9d7b1adc3528548897f0c542fb8732880b203440787c48803100425f84049d771c9427a86ad0e813ae639383430ea11cfe27c873e9d6f18a47014eb58e4a1cf439f86850ad21522043c145007a15c413f81c102dd0216043800501093ace2f083f0873b01c41ce4eb18a361d1c757ce15100d1df6420877c873b0d9424d859b07393ab61a687529d57051c15581bd033515e632e85790b593aa62a9815288eb0d243a6446f88de11d426e4ea784b20c02752c4f308451c6635a87189d47094415b4ea1908620623a9c7270ea53a7e1b181450096008274ec46309b93a6e2b9804b07051f4e40287d29d3321143c64e97879e3a562c88e928f27035c180475d8eba1e4a1cbc365072d3a4e1b283989d23165c2cf82289d170d947454e1982b600823f5ce190fd53a3e2ee86489d1b1c9c0ce85990b3a1d4a745c59f07313a262ce819a9d0f051c0ce4e85823204ea741c0ef01d20082740c1dd045939fe279847c9cfb0d941ce4e7b9cd2146a73cc3650b3e0e7273bc1470b3e067273ac31b06b139ce23184828ee320e43b847e990ae1fa2411c839104539c6392873e9cdf21143e64e6d8b3e066a735c78110111d863b087ea9cd321244044e678fa620143c84e65863639023fcc7cd108a1fe2731c7ad10821e0a730c2d30b9a1c6a3a6c7270e99397e3e688451035397611e8a3e9cb71a5c18887309cb3177430e4e578f5a2104426485584ce215442b87a89cab07741144e538b1e173a2ecc1dd0c2e057410345d78bae14b42ec4e518a7214fc3244e4f8a5a14bc3244e4d8ec62142725c09d0bd23902724c5950de920b63b0882c9c530c4c7144e479c2a211a722c7230a1618a43a14e37861e38da721c14902960c0271fc7230a160cd43148e3f06a539060ee820a9c7f1e1c3a34e1f9c3e2a5271ec2f1045138ee1228a949c731c9419486190e811f1e39087c69c6f1c8427586970e6138d670e83529c671f043c0c84b0f0138c60ac832104091eae42587aa9c5f0d9c1b484dc9c5b09ac7114e2b86ca165c03883989c5313ac2f887329c4f09447114e2586160c2457f4e2383ba0c841804e21822613ac08e4e1f8486289a70ec8490f81386e199833116e1204e126829a8f8f13ac398465190861e52327c64f0a6e19423b2c7650f8d1d5e3ab88130a553866417885c8f4720bc3d14e1788c611fa424c84b1091385642b88549c270c84103478790aa215c3df47638ec61e1a708ca3301422a92707c4430a06146a706c3eb0839) (q (ReplayFast.packedGroup 6 0x400a80dc55f1f89406618086878d0e097280bc06f05563d4a80ac0470ae20a140b7501381263aca808c7c106a5403e2be83b30052154c410500d8a5e07a4180500b8bc607a2410c82100f1402620384dca00f0f2440a4ff78aca0f5440ac04510291fd620187e30fe93cbe2b28ff68b0b16147975005808202d2801c1c30ace400613e816e9fff01c474a4ff98b223fe276fc583004a10a476f4ffd87d6179a7fdc25105713bae03c8eeb03013fe61e782909fef0f2c1c14ff58b3e06627efc2771fbd3e367c6807e9fe70dc472f85a8805f00bc0f88ece9fe315c40b74ee384923b8c2914fef899212827f6c03d01053fae1908e409faf071401e80651fad3fa674c881b0b513f9e3ea875d02a93f9602f858b1e5d3f8e03183d900fd3f8601b85531fc23e1c3e58e6f0ca2206c0c082370b513f860d783bb1fb13f7e0ff81689fbb12341d4838c9fb700f403f4fd98abe3b3c7338f869faf164c2b38fd59ea606640b7821f02d93f4e2b9816e9fa30bdc1054fcf80ca3d9a7e6c57302d93f2e01e81689f93019c74a4fc7807a01f27e2c0371f0d3f0e2bf81ab0301109e3d8829a8843108426684269f83162c02f8215085221127adc58b00be19447ad81809f7f184433b4fbd844a3eee2cc8e86908708944214fb9868e0ae2236c46d0d16037278ec05d1e391b4e33f8f2d0da61ff43e840c981160fdc0644fb7867a0d623edc0591ee2085c3ed4fb584a20a1a7d9c4ab15753ec60f285489f5f123c3694fad8a6e186a7d4c7111f5138a62ca8e289f571ad423d4fa98b1a158433585d09f4f14442904fa586920c027d1c4f10e713e863c387469f3f1fcc3bf4f9d89da11f23bac4ed09b90dbe277841c819303243ba836e9f3703ac06e4f8381f20e327afc21303013cfe17682be9e7700fc79cc56507053cce2c7870f0ba93ca601f806700fd3bfe12980dc9de706fc03280809b4336840d48d988b5f3cec1c645ad88fa135c20f45238b5e148c2d645a590321692770c067072d20fe033883e9d97145c0984dab87da026a6d4cdab1b5e0edc6d44ec5903639bc7c34ea980ae084c2bf81809d1b3ce47a04dab87560e846d54845908a3bca72dc56b070538a672886f290af393c765484b90b221243ff48458fbe1e740c048438b320662420c59f073520fe2c8839a9077162441f44a58b2a129241cc59d1dfd032e02b80ca905f01047af48278afe3b8240bc1471d1920561b18f32901f0ebc7c145578cb6155a406c0531e7d20161b18f28900704fc75444bf8e4212fa400c7251d890476089811c8e6b1c8439a4151827e05420aac13f02a9047e089811e8243044c090411b8226046a1b6c35b06d90dbe1ad836e86eb0d6c1ba417d828205f21c6c35d071906060a0818082ff05040bf47498e461d223a2c7230e891d0e39187428fff1c8471447c98e42396a398c7210e611cce39087328e8f1c8c3a3437387760dca3c4c7c90f111fc640787f08fdb203c40647e5901e1fb23dec80f0fc91d6e3de875a8edb1ef43b6479f900a1e7a3acc8050eb11f7640287dc8ee720143b947e3905e1f8a3d6c8410f591ee642587b88eab212c3aa47e190961f823f9c8570fe51ebe42b87ae8ffb209c41d47ef90721fba3b7c8450edd1ede42187b68007210c001452b902e14aa3fdc8150a55131e40184c68feb1ffc26347f38ff6131a3f8c801098d1ee63fe84c688c31fd423047b78fe211823cfc7f308c10bae3dc82ea8eab1edc17541db8f3e076a001c75500051d663ac80028eb71d6c001438b8b16017c215838a9ee301647b84f9980c63d9a7a0c05f1e813d561d88f5485230d941484f15828a3c5277dc7291df5054e2ac81529de7017c7794f198a1e3c62759c3671d651cfe392873e8d1f1ca434741e9829207a23a5c7270e951d3e393874e8ea31c9c3a84199828e06620cbc147032d0fc61b383f082e305140b8416f828a05ba0b5c14502d505b60a2816c832b051c0ca45e78e56179a39ec7250e791cee392873a8e731c9439c439b86ca0e6a12ec14b04b905a60a281688e831c943a047c7862e1f1a1c1c36307050ace03782b29d63166c7584eab80de3aaa760c3491d8102fe39380be9cef01cc73b4e9b86c63a6a71cc4f91c713cce20983829d130bec17b82b6871315f41ae8f33071139b6231849c8eeb1dd43e5420f837639b20c1c57f02823a240c1420984120bc41074f97879a3a4a7cac0671d250dce01a83729ebf048c07a801701693b860d48ee09e8f019c774c5971d253a862ee861a8f2b15f43ca8ea11e2d389e2b58f5e8447018c03e421f868a389a0cdc1bb00ca051c7748599043e088c0cd47d780ca06ec7a6479d8f7a1e723cac14106ba1e543eb81831e8e0e320cdc19b1f270a841804f9180c201fa7c7c07d1f1b001c0684ee18282085432e8ee09f173b6c2d44f89820e002403e4e899db616aa159c14705663a227bfc147055a16740cb4f4d828e3d321b9c35b0aa20dca78ec35d1efd11de2ce82ad1e3911c623b84709f0f0d6c1b94f858282060a0cec06f028e0acc0ce4f838a9e1c1c78b4e6d828e39b27c0c4ed0a413dfe246838c9e5f05047974e6d855639b27bec06d1cf93d362ce8f4c9ef7177c26e4e7980e639e2410c76d104216a27bcc8210ed93d7624c8f5c9d630d94038849b073520ae279847e8ef3141475840cb8426) (ReplayFast.packedGroup 6 0x442a869c43b21a941c627c90d2a0bf0c3c82f4fdd864241c27ecc05d1fb9209e0d888269ebf00dc7ec4035806a3e1a3dbc0571ebd1e7e1b0879e88c30d843db41db86c211820a1c14303b518261898608a0a70ce48295145864a4522890c317228940c603391209fbf017c8184f45877a3d12754c0431fbd18e60d48ea8885f10bc32d8583042e176c31c44178ada105a06bc27501ad3f360258fcca1670c7c85950c589fa431281ac1c520693cee1ec8f3a908301cc4204f1580963c528aec725201106261a68647031239528adc4e10892146a304c4e90c11456627483531c6618220c5c18b00c207328abc0ef024d442612880f1221141b618b84eb0f02212408e906d0f8d45560c28f0ea0a7142482951538a1e0d243a7515189de114c290514f8d6a11fa8a6c1890c8239528a5c643017d38f671e83589d5f3abc3a2503d868a40f2813c517204d4526357873aa28f0bec1778159040d416619082d102b24164838514589d6047a8a1c6110415450630c873ea2070d34321874c9eaf1b6c7ab4f4d869e145c05f874f0c7e3d5a78bc23d15293b2e1a78eca882f010c10181708817102c20b84dc9d8b06d47a645af8ad2440a14fc57d0056154414f8f17096216bc7c3429f80563b1214ec29f05ca0a7206bc0d70d0d3f0e0298fc2a2430f44890501b9cde406a7e4c3d91f9144fe2ee913d8b2e192289dc57b0e0216aa89cc26302a944de0028e929f173e2c0c051358e0e16aa2afc4110c350dc62af83709fcf157c01b8fe6908b017c4224371806e0dc27f3cf2d04c63f9a77bc58b00be194477b8180a26700dc2af8ece9deb184405b4e67802a3bd21b8c3711cce3b3a422c58b108944c630d80b10c3944be02180b49f0719447688f831e8144b62c5880ca1ff0f2487f512b879244a273dce7b0e6544a62088e9aa24b010c89251278dde0afa892c56d040605b27a8c58f1ea1448e2ca864ca24300e4040511f807202da773cee71d9d44760d18078a23715340d585a8a23313ac18b87329feb01cc7fa511789d61cca88ace1113f93b7e1d68ede9eef08547bb8584a22715842e951118dba127287dc56b007e0f5c87d510f951a27c40508a26889b197c214844c8d3f1a7c39e510da21a443c51282371509443e11a823d146144365248a1f048628f2885c711037a1742884c2c50515436e02390da9dbb015476e8f54a01f028450f4f4f8ad63d3a413c055201d1f6e02f88268117022c21787daa20f01243124f4f88223d3a882c0550719440e2ee8eeca2030d8c1b283e2a1ff15ac87d50fd8af61c142d550fb88220e0a87cc6ad0e79055e0ab8370905319bc22c482180aa198c2a681b3076615f44104825904a1f4c1b847dd8fba20a287bc217049143d60f88870900313d419288008c13028408f45fd8bfa18242a450f386d20d9424f50f188761384050811f20964352877c56b0ad211ea876c4e321d738d439950e98a2a1b9408284a08d730cac27e90c51ce21a7c35c50e78e5643962f084dca1c7139482f50e181fa040c0104e0d88a2183427c846306ee434423d8e0d1d79437e2828723022613943dc50dd88c611f286dc285218543660f1822ca1af0d8c1b3841ca1ab138484946b98c0e17ec2a446a78d4e1ae42a447f78ec21fda869c60d0849413e19c904e9cd739ac28d50d18b660e3c1ee50cf815e049a269c4d709a612827a7c66d1e9d43361dc83b719fd432e6f28ced078a379a864c4f70d5a4312863c5df07e14316195873ca133404c26e4db389fa42626ceccd51b6606ac6ce50c38ae205c2860c34d217f1b74117c5130e9d08ae11782f7045542f6306841ca177061415d50b98c8642d285bc50f216b0d343a850b389e239c20cbc59d032d42c627187c8a15f11ac06e50ad863e39c2855c06b032942a626d8300a14f0c340a78268a0db037c83650a589ce1cca851c187031e0b62850c06f0329427e2b6816aa13b1b7c3a7509b830a08a2827c505209d42661958e70a12f385483a44bf89ce12fa84ac5c903a1424e1f48402a1231abc39e508f831e3c3a3acc7590a55423630585ff0a9141ce2849072a1170cd43a250758a1641d283bc4f10652143c1a48e710e9e1d443019076a0cb0ca48325089870a1272843c62b0e8d4216128828aa1031ab4840508383160ad2840c32920ff13c439e507d8f7a0ff2781c29b1e061d1283dc3e907f9395e1888e570e6141962789064a0f315bc1c150778b2a3ad283ac6290e8d41ce3618744a0e30564144506f88c6127a836c691051541ae0ba8298a0d30fa4219506781be0a32832c60f1ce1418e2cd83948fd71fac21850618c6e1d1a82fc0e50239395e72b8266a0bb216442487c8a0b70a3c82cc2fb040d415e17b8206a0ab1fc442f50538da21d12828c339209f1b143a24261849a1ed20fcc26103f141368258120a087410c088504b8fc61e123dec7bd10a141262b8816aa08f0fc426e5045909e1f8c20150438f021dea820c47f08f6396e0248e5aa053011c814503f808e05a281ec185044d40ee2b3816aa07301c41cb50378abe00ba81ac567007a05b241fc3d3107d40ce06a8e9ea063162c0c0502f9dce00ba816c0d704b940ae37f85229f7b01ac7de502981b203d2813c34f0e9d4096287874ea04701b4774484380d6210a810c04302d9407e3cd901d873e0bd403c5003808e))) (q (q (ReplayFast.packedGroup 6 0x4b162b3816ea587158c2e885390d7d4b062b38208a57f039408d51cd88a2473295ed08f09ae3b0a95dc78910a638da95cc77302854ade35886a123094ad6275905ea56738846d382630f8d4ac63e091fc9c970c5c27587811092392a957c24d10b2216c3d587b304ce042c14d52ad807603d2725d1211c961cca955c33920e94aa606d825c9fa7012c7e952a78f061eb413252a5849a13ac072905f2547398c13352a190a21d8c82f529f8012004403e529d8d62152239ac4eb062e1cd4890529b80863fc294cc36906c611ea94bc04300820a1a94ac33520e946163229184a5270a2c0238288a5231654115528f88ca1372946c01b001a02d2945c3250d761cea944c38101e639fa943c4f3084a135c24142318a7616541188020a50b078c0548daaa0cf1a4483343d387a6374a941c3350a160d4c3c39050a50314fc29b86f8a4ff118c847c3771cfd0406080908e9f43142c7d052438b62490a93ed1ed0e8d49ee0a48147045149ae19186cb01e249aa93cc6d10e913b963958ee4a4ef118c279837708f549d608080fb0041497619f925ca3531ca48d45273845a089c938c5991ea549be1929090a01713cc74e4095812a402a936ce4309fa36cc8f985dd017d46668cc807ea3ab13ec19191d49f7b3db47b3812681db0c8c0768fbca30f0d1c8c34f0d8d6a3c32931c6b509ee498a935d26720420a1a934c8470e6542761a4909ca4cf0a1c2b8828aa4cb0d1c15b5083868e420a8b8c25122e1498e0788e16a4c3072c0e880651d0d1d662b68e5882f705ec0bc8758a4bf018403e525d86320d6292dc5150261496618c920aa4af38743e342b984a20ae292ac4f30839494e28a8105026149462cd86f4a49f167437a524d8ec6217a925c34306b11cd63c48734a4931364267847ca48f145c71752458c1e36ca921c59d0e2949067198352a47f01840328226a3e71c9481380bf0a2e16548f9523d859a482a82bd05706b107f6190826b03f948ee1908163240548e629d85410c9148de28a8103026106560078194a46b06cc0d38db8a4670c5c71052318a2642d2917c59d0e3548b62ee9190a12f0ce484b522b859a0d62914cce1035233fa913c251056946660319198a433027490c51e5862e13ac8f24ccb8216332a39ac8530e69479e275831705f6081c8f3820483fb07f41804ef59dea08128f3c5e923cd48962da8548a3ff47fc67052238602136c04d52218b3a01ac0cc521f8b1e1bd2821c3172086388290ec2710601486e3d7877ea4331d8c8904f8f80c23e3a90bc17519b1477618b91dca42b1ecc14e5213867e0d62908c06300c204c27c4c0631f11483e0c88228a41b01947a9520b86820d62904c39f0b55481e0e881cb00ca3c2a7ddc0651f75420e0809082a2d713ec8b552058696388a8b0c60b22c1480e0568204a30f1b9415cc10505711b2e27b918687f3139c1fc87328b4b1b2c36787570b4948060028194832f065c73b819500de128a8ffccd7034a33fa8fec33106a546de06f91b6a3f703e4368829c8f1f1e3c34e48178a2e0d3c40b51f986161cc28fbc6ef0ea547d635790c49e9b02fc31d8f4ca3e738bc75a4fbd82be0a1a40bc8171f7a462a39fc60d0e7d47c63088206a0c3142c83051ef8b9a1c728f6d17f10c147ae26584d7084947a62e48674a20707741a68643220646d42ce8e54a3cf02748f2c7331c9a44828eec8490f020c84275906d22421ccc17d809d23b9478e39581e10601478619081650d660a228efc061010146ee05991baa3bb17a410551db8d82409a8ecc5c902b2072a8ebc2531c45474e275831723a604728e0c0cf2381475607690ce9f333e6409851d39c9a1f1a8e8c1650419426609280b3213116f62288ec28aeb16f40b28574a39f039c0768020a39b0ddc21051cb9f9a1202786c3231e1947262ee8206a38f03c409d4817833a205c0358eca9ed714b47b54fbd9f7a205c0378130a38b1ad438e51c385f60bc47d851c1819a00828dfc6450c8e0d3439383211c46390c12a8548a37b13cc1bb916d08f546ee27d8126a373449414751b78d220a3a8dac229235e08b28d9c3eb07da07a2118c1e3046146c602283e69f63390c7d88300a35f01ac7a951ad82b207328d5c5c70cf546a612a8300a34f0d8c1b283dc8aeb0de435e8574a34b14c429686f8a2cf459c14751a38602390c0f08548a2df03c48b751a1802e041a344c6890a91467e1f383dd00ce39f28cec0650329466e111807d233301847654e2d83ba0c847168204a32f0ddc20e5195a04e448c05f519382c608228c8c321040e463e1358300a31b20c434e518b8a2e1d2a8c4c69d106e1fea8c3c0f1024d46163238548a30707847fe5181866238d28bfc76506a545f63e380df0d221202756c5171d5945ee19380b3041545e61939177816639028bac6df204d45ce3218674a2e30d1c180516f864205648a3828ea2db135c20e516b864203c40598126a14b17bc852416182c20742884c323221145a62a4916503220ada8b3c2fb0419459636c86e30a913ee61288fb8a2c705640e85161864205948afc1dd040d457631e86410a9140be0d6902e8ef31c8c3bc514989f2457271ec33f1c790a7e1d2829ea2770f6c779511b8afe446a876c30b21d943c618990f09dbb0ec476e51098d6a4422843c33b210d44e62a7913aa217157489c50d58b26) (ReplayFast.packedGroup 6 0x2ed45a68d53099a13cc23d842501b202cc98d415784be152c6e88dd91b4e17bc2f8803702ad4f4e9e987449eeb01947ba53d390b238ee3c09232976f17042dd85c309ae4f245908e3b176d47b68f6908aa7931c3c2b285c11ba2163c82bc3a3077a33a47ca8dd297b713b423d44d78e1e17042b285c30e16158426b93c9278a2a6226bd0570aca16ec2e0870f0e164f4c26b93c717b612ac09b8ac089af118c23d84ed158212d454a44cd89ae133423d53d789da11ec2688520a7ab2a542228aa2a7a7170c2e08084a0af15843878dd90e1e17042b385610aca170c82b539f8a0a4e7a9e8c4f308f5415e0429057278e17c451353cf88ba37529e6c44b15194f2e372883ca79302149e3cce9077a374282bc31b20ad4f1618f873aa78713b470b5167864205648b34f7ba1de186c3958f7a9e0b093478253c18a0a0c2c19a93bf8a364ef68bf8810a777183497053958486279a9c7c4b713f938e618f873e895313949ca938f095212dc4fe86ad1c72279c4fd9347048627ba9dcc35126d138362c88394895313949ca938f0c1a4b844fe84e510ca21a49ca938f096612a44f88e0d13ed4ede30986b70e814ed61828352a7670c3c08e52cb858e4b2a8ecc2d123b10a7e02a829ea7270c249c946ab86521aaa830c33b20c1442e019910aa1ab158c86a50e3861e438a3cac05f0f293f862bf8fe08da71c0c369483b80be20ea73dc4e31cf54eae18493aaa7631b9424e4b77866a0ccc1988b76a75f0c5439853ad8626047a9c9c31327254eae920811ea753393425f53a78b3e15229d2c47f08fa1af40228382a74712d42558a908bcf0acc24e41e783ce179a9d0c4d7099a11fa9cfceaf0a354e76282908aa73708fc51b5399834206b466d5383828a4e0a9cbc3350ef14e5627184e513fd4e4e18b8b528d970c8c3655391896a4e427cdc4671f354e4625b8a96a71f139427089f2a6f309549bc5159862645629c6c897088a223a9c5cbfb036631ba9c4c3690a8a14ec37a849ca70f2cdc2598b26a70b0c2408f53838292081a9c0d36514f94dfe3c3908aa46b0c94353874099cb48d467281a919b1339691a8ce4883b13ec20e419d833a12729b8c14526e14df61c1800b0a914dee439823510d93e6e1298f9a8ea714d42a18622850b3a6c14242db9efe1d4c16d4b0189c613942708b00a6f31aa477d537789c61384553428588fa0a1423d4fb3896e3eca9baca0d14f608e451f51a38642468a9b9cbbd16a2182457b5371828e07229b7c7810c111d4e1a48752a0b70c8482d46e986921ba4989518f86160d4a7f6c0671fd909de13b918e9f4b1c9c1288fa4a6db04a406e53698a3204ea9b2ca41046a28a258bd365162d4d8e27184e1177d2c5e51e936326d22c5a6dbc1751b6d4dae42484bea0d70cdc83553698466282a9b2d365143e08fc5025367860e0c2c51a51a1801e46829b2c2350472280a9b1c23314494a76350929ca5c313d49705359a6b204c29b0c4f51d7a1cf288bc3170f0221248909117263b027498e4e47a10e391c85253318d224cc2150c3010542089a96dc31d25b54d7e2b886bea6bb0b1c166825c9d130b2c0c28e8920794d6e18e9316a6b3036c180520382b6480a9abc4f708f949b61a78727065649b2158c34f22ea42fc08340db8562036a7f8cff102de15b439d535580723bf296fc00725bd1a26717868909b91aae30a86ab0e754d4e8e0912281b7036c9a8c68b04b94d3e27a847aa3770c9c8dd515789ee0c9c0569156a4f30ce493c5049a092427c78d8f15207e4a1a9a6d049213e1cea9a5c31f26930cf497c5347863e43e29a2c30504cd4cce12b9332a6870c2c39953418d821c4a99fd0fb03994ce636b9338a67b1a44389533b8dae1b8484653398dc217f276ac59b1da94cde3208ebc8eab07541868754a66b18448bd4f358a723cd2999c2cb22a94cc606f8266a2830ca48a0531982b64c6234fc3290d3d4cbe1948300a65b0b2c15b532b82ba0822912c5bf24494ca610285dd0ada186a993c09707e14c861a787271c864c847385325802e004406853238dba3caa990c60323e5103627984dd081a120a98fc14d263b17a41044261866e0982731ce6320bd4a9e18780e5254e417a98dc04101e94c660588204a62f0d0c973468d8d1a11ac12e5315866a4bfa989c259056d4c460c283451ca949f619a927ca61f33ec6af81091b154c36394825b06014c2e29e85430c914c2600b8009016d4c1e30784f51ce14b4618292f2a4f3142493c4e219c421f1c06f92d0a60b0c4485253038a2a3caa74ac5cd1d294c0618b91eca5ff490482f52fd828a051c0e552fb86820b641ac52f985920d6287cc4f521f14bde30792d2a5eb056c05882089e0b03e478252f3866a0d4a978c60d0e714bbe3df8e1520e541c61b18367251a41c2205c40b08f54b9627c92e4a5db11442e5867ca5d71a1437a52e9867e4b9e1698358a5cb184c3558738a3ef0d248fb52e38b221522970c6ad0e714b7e00280d0a4a70d1c92952d98f061eb496c52dd86824b6e1638358a5b34b5c3488266a5af13d439e52d58bd24b4e27a90aca59f4b3c81e52d18d22385a967c2fb22a90886233846504b902561108094a59b00f486152bba5764ad2965c1851d1242ec094903c9e0b0ce43688f0520a54b260f682ea9c7b0a643a481730c4e38f2963c0e504cd)) (q (ReplayFast.packedGroup 6 0x153c63f408188a619bc05d8d3703a2114c05d8081197d05460d4805f0899020622980bb0cda115432a8f47010205440308f73080617046988d1f1a5615f40d485510aad170605d84030a9a34cc690857d0352155e2d48819035201847ad800700fd100e0308f7308050a7e0f98ece82a3020422a8f4708a602ec336829f02a1100e1d783bb1a4d0a7e7a3829e82a3114c05d8455086e19542ab81af0aa617042bf84030b52343440d81f31d3205422e0c553035e347c68e81f30afa3fa40a8455788a6115432a85571a3e343468c84031d36154469545578caa15342ab8d1d1a16100e02b84028aaf153422a86550afa155c6848d07035200f42d488191da23b3478e8d048aaf153432a80591a42100e0d482130899020622a8f4708a602ec336865501020a7c6998d1b0afa02ec21b81af0aa616a440d8e9902a207cc69c415196ae2b645ac81511d9e44cc1f484e9061e00cc82683fe853f0ebc699408180ca00f40db808083a30744229866f0cda115421b84030762155c0d980750176289c5478a8d13e228341f48313039a3a6c14f84e907fe34ac3f388210f12009c090455788a619bc05d8d368807114c05d866f08aa100c2ab85971dd20e5400780050a1a3acc1e38c21077a34a41c184710ab715bc9e14557878e34ba201c4530cda115421b888b111e289c5478a8d13e20fa420185f7153213c4859873914f608d451f863d266d100e27484030fce1e2430441d188a602ec22a8e8b1a661154229866d0cde02ec2ab8d37076619544138a0d144e2a340e881b51a3220842fb802b004e2a6468b8d0f09e211e439c41d180ea074474d8d39104200ac6964557836634da294c2cf2425149e22485ef1cf514962928acb0bee2a8a292c5f30be22a9a138c2712059126e2bf85aa893328c450b823f150911362bf8f8a885f18ac3bc442b862a17c473d4415864a13c484843cb86861d3a0dcc27f2535032e06581b919e90e2e1f98458838b126483141bf837e0ec41e18df2837f33ec1d48cf4805f00bc6f983b51bc506e61de8de281970e8c1d88cec805f0e141d484d680030dc4387858f000200bc1cf81b90ba607140df8ce91f92374c1d48dd521f644ec3378dd91b76376c8ef80cb1a7d06fe1cf81be838b001401f8ce907860ec46ea8e971ba506e6017839f00021c3c0dc8049007e354c67483b11ba63ac40848d7c83730e7c0dc8ce9037f0ec46e98eb1071506e60cf839f1f9207140df8dd31b4e36ec1d4858b1baa43ec7fb8dd91a4a054c3c5865103710db614986511e8106e63db8f911a7d00be3878001005e33a47e48dd307b200fc7798dbb00be162c0dc8d7d1e3a1f7c3ce808500fe067c0308181042634fa0dcc0010e1e00bc674803f1fc500be387838b00021c3c0178dd307963ac2017c70f00aa06e40178dba83730004387870b1bba0acc2e685c90372369c2ae8029205e34947fb8e271baa37643328a94805f0004387802f0ece19442c5870f06d900be02a84150fbe00bc6ea8ff71a4a0e660128398882b162c3ce836d8252203469f405180524472000c70f1ba21c2c6ee800119d23d143ea876d005617041fa8dbb06da01540288dd31afa3ac42e682b286db01e40cf836c87eb014c1ccc1a700f10e2e0868d7c86db04341598d7c8193043c6a9402f871604a469f40018b821c3c3858ddd1ba2156c2c784151baa10bc69283f706da1f2c3e787d51da21fbc3ae849b000200bc0648dd300ce0e62064c03107ee11346ed83d31b760acc0328199108635f41088d3f00ba10ac06443d38b163bc2017c487107e374c2468d7d0566018c6dd81a11f8e369a000c70f0e1637746e8855b085e34942e084151baa0fdc1b687d50eba126c3e787710f9619440188c770b1e00bc6d3803d206a3f5c1fa81eb1b76376405283d3000216146ed449b833e07140178da6885f1c3c20a8dd50b821c2c6ee8dd10ab60dc42c786ff00720fd46ec842f1b4e00dc79687cb0fa2194441b849b033e17342e481bf1ebe36ec0f585251bb63f042c28dd300b63ac46be45258ca2177472c8ef70e5a374c34d90230a4e1edc69f449b9bba10bc6d380371e5a1f543ae855b0a52126c2928154893737742178da7006e3cb43e586510b1e053c7e78dbb07a6376c7e085851ba6016c41f849b1af90f4e2ee866b22263bdc1e945299ebe14960d08fcf1b7510be0e2912487eb1c3c20a8dd50b821c2c6ee8dd10ab61bfc33283f506da1f3c3e88823106e10bc2fc85290d3a097c2928da7038a4b12292c70b0e1e37746e8855b0b8210546ea83f506da1f3c4118665085e17e429287cb1da2163c7af819f034236ec159920d1afa1b947ec8bb4885f07ac0f990351b4d10562e0870f0e1637746e8855b06e2163c1ed84150ba619c43378dd91bb6155c2178d248aaf0fec01888250aad10be01c903123be374c69f8f710fba10ba20ac5c10e161c3c6e8819f038a17246d38f5f03d607cc0f88dd91a4a105431090c5017517063878dd10b1e0e7c82b44d79bca0e8c6f9415782ae159438793c686e34f240abc4d70ac217040ab837125c22eea1b8c1570b8615842e0837125c22c921b8c245176d055e38785670ac215945db81571ba237646d385ef0be20dc20abcbb70e161c3c2e085670ac2159426b8157048a2d325dac83f1ba52d365cf8ddd1bb2369c2f785f104c6) (ReplayFast.packedGroup 6 0x14c775476f9d16222a1cccf2d1cbe0e62032c06500f9045e03081168ebb011c60c45a78eba23d42d38b348ebb171c2d988f90a91198e7e08ca88cbb171c8d346398916319a08bc03d011201f208ac7290e4e167415686f48007045408b8002808f011c8004621899e136423d8089202a49222fcc2151631169e2db854888270e7c2fc84131d36198a209c5f90b4e1f3c32e86210112400c80a85f90b4e0e7c2ab858f0eba104c31c87170bad1d763b78bff0786321232ec6210ace0e7c044865d0bae17542c68639224a1d747fb86788edf0ec41d48c008ebb17e4331c5a70f9d18e604484db099e18e47e6841f0ce2109232ec5f90b4e022432e8fd30f9d197626784d9229d18e617f82f32285188631085f90b4e300c1d88c868c43169c2fc83c7075e2ffa2fcc39f0b83022404245a7873e169c2e080891fd9080e2bc81450ae6157c63080891f9a069c10145a7878e169a2e0c5c117fa0e7c2bc8c03078230040448fcd0ae60bfc179912b102a082a2e0c3bb0b4f329c2bcc1450ace20322afc72b0e520d949d341d189c64f02044c089036a31da051c7290e4e1674379408983a231a2025c3c50aae165c63284d506c605142b984cf0e56136c76a8c6700961c142bc881b0ede04340878c45186e0354038827d01ea3a7c78a8119024602240f58c17004a028a20dc7290e4e494220bc72b0e4a195433386631802157c60241d18bf2074460643998e0e3b1a0e8c82703a21e5c73785c118ee209c0e8879b05ea194440c85a707661884029819f07322d5c4078c270836105c65545a783a2194440c87971cde209c2bf8c77033e169c2e0854d0c4311e40878c428a9b155c2b983630e56136c26a84cf028a16a42a7854d191a0f143338ed50a461c1465a45a78b4e170664185510c41169e21b87290e4a169c2a6827f26be1bfc2e083c70a45169e2bf87290e4a18e413f935f0dfe17042d346398afe18e48959129191a0e7c89a46398c720e7c1e48b57191118e62b982ff05e6133c26c881508fe082c56c45a98c720f1433385a88c731cac26d84d5099e321464c8ed50b2e326c64b87010cba169a310c3bf1e95074641383c703a1170632a875d0fba32422a6c54d0a9e32ac64c912b191907464138c77033e2d340e88c8300562daa0e8c827169a2ed40e88053033e209c5a6881f05ea0e6440c85850c723f0c1088c7d185a306c04785c10ed6311c03486211eb631e22e0cc7d0e561c9c2e08c8083a3209c5a68bb5103639bc0e88f4a976b07440cf80530b0a15fc7c282931f8608442d485ab0caa1bfc5da9139183a00ac1fa87691cde3d2a60ec7290e4e32047248c7c976b1c9c3278cae96d71544394872504fe4d7c37f8f871cbe126a5a6c053104e15fc63b81c3033e16145a68b6b192e199c5da827f04fa32bc61f854f004e303e2d48f7907e92ed602985850c7230c42b983630afe3e14149872b09b613542678727028a303c6588ed51916304c1cc8c25082e32a488d88191da20f4c07c8c4b00d22ed2609c76705ea3b4440f83d30a46121c37f86f6981f014c2c286391862155c39487250d821dac2d08c4b00da2ed4612839905ea207c89c8523195e1bfc9af4bb580a6105c0478ca91d3e446c06a881f187e0bd4013807896d72d3441386390aae3f0c108819f0afe014c7c28c770e521c942ca8bb5176e0e6460e8b6b16ae44e420d8c13082e307c6078c2698271ca43928c951956303e333902b26bd106e2b9872b0e4a09fc0ac8cab184e106c3114b6b904e067c63b857f00a63e1431c8b4d0aae16545da8fc304222edc60e876b07321c9c40c8ed107a61b1c368864f181e0b440ac82cd16d608d45e54c0f98ee070c60981291866303a609cc131867105c33e4c1d80a60e646198c9b1852199c03c8027188209f420b8e0b2236206476883d301f204a46264bb78afe1ca439287270ece0bd4768881f07a6193c32a85230b521bfc363854f176e32d25dac5570b2a165c31c87290e4a30bc6478c850ed6199c6248bb505ea207c89c8523191a1bfc5dbc27f26bd2ed60348053073201e460e8027011e40cc61d4b4d833e014c2c288270c72155c2bf8b4d1032207c17a8399176a165c2ca8bb7185e323c3b58c11825231225dbc557033e209c2bf863900a616145a68819103e0bd41cc8bb50b2a3b442bf8f1d1eaa1a6c6264bb59da215cc6188c25200e023c6458f5b1e3a01a46254b4d833e014c2c285570ae60d8c4138c77038617e439584db0e5213542678725028a2d5c5a685951daa32a464584110c46203c8d68caf0e1a4d7a5a6cb5700a616142ab8bb50b2e2d325dac5570b4244ac6544b578cc6446a5a6c5571f86084439385a10c9e1954336911b19592b6613e8f1491171cac17f82f90e4e165c81182270ca5209e63b81c3194d080e0f5855700a6165c65188271842080c65088458cb63dda413c5570b2e328c0f5805305fe0bcc04e820b1eee44ac32f8c9290431ca439386f30dea121c1498820904b1b0c65c48219d1a0f4a406c72b0e520d9497147ef804a009c60847dd8e561c9c89e47d58a9a195c2d347d18c5232ca3e7c7cf17fa0ec463c47cf87460ef45ff47718e0a31d23aec65d1965188639587270c411a6e0948c328c43165c32945f9838231da2e0c5950ca5155e3958729028a0d8c2b985488807085442241d18aa2)))) (q (q (ReplayFast.packedGroup 6 0x146c2808505134244444d645a78cca105c21484eb06c6169c2e08809115a1b1c28d46f789e64a622d3c4c906c60da42d392988d8f0d941b485010a0614144d8911113791a6e73491188ccf12dc4d446659172105c21484b7115910a6332851f085119961b18de48a47113c2914417882e223a331c1f5121d105e20b85771159148e27785228cc343cc1b281052711197e25b84ab138518e618b878110920fe48904417886e0d8c1b283dd082e197c2e384b70c71197e32f899f089226d232fc43b0886269231cc9a9087626e2310c8090b831e04424917d246516a672691188aef0d8c1b484ed0aee169e23e85798d22037c8e9457786c60da45ed45578d22120a2a6c5e9250d148e1b3836321ae107c2f4842d813a4792214c36319061474717441786ce0d8c1b484f308f6495420f86910bd2027439a4413807246c2153c2a71f250f6629685370c3d0db602a80291dcd0bd60a385491cce00347ea408b862a17c42718732811311f483c847e804f009c0458c6d011218847e98573099e136420b42038dc212720dcc8091c1d022e04486211fa6022c13f9015187206e4044862107ae02120dcc10f17f5022e044862118ee15cc023804b899e136423f4027809618842ab80270116167410186210aae022c2ce85950b36009c2098c5d18d63f04639408b804e012c2d186210aae02247e9841309aa136438c808b03721dc45988b2304930e3c24e41b9811602243108fd30096168c01387190aae135426c87710406167c24e8aba822f0c5c71a91188117009c02586210aae06e417a808b0372009c02586210ae60514124408b890e045c04542498492157c10142f58b32080a0dcc04b004e1dc404486211fa6168c38c8437082613542678b2306ee2cac2908b2d08762cca013c0270c4215cc04484cf09b206e208bc0270c420f34770408b8c4e012c2d18027022e18842ab80891fa6104c2d082f506da44940458c8f0e0a123c62481290c4e0bfc17c822d185e467410b82ab0e322e42045c48d09163134614808b0d350db6644848b1c150bd6214842d191e30bc2478c108493322c2458cb0840706a462e404b804e18840448573099e136402581b9810e222a025c0270c42012c1ec8c6e80971704013c6210ae602240dc836d008e148c02582030c42155c2bb8413190e30ec2c68593004e322c40a8c5e8097148c04486210ae60db40238fd304fe06e421b85570aee3f340f5836308261cac39481450096323461d854f004e06cc33388270b52317c40e8eed0f4e322c12490f7021208446178c49055642aa025c1450c4215cc2af852306da06cc02586210aae02247e9852303660db413f81b9022e10dc2bb841300a6199403c82f5103e1532291c0890c423f4c1b6827f03723f340f585570ae6104c0a28bff181215e42af859718062fe43338c070e0e06a43e78ee286db2fec0dc86210aae0db42cf8c9086db06e408b808918e2449463586210aae15dc20985970cc231cc40a8c5c83730e1421b86210aae02247e9857306c61cac39484cf09b206e42c98eed181a0f941b6938b082f09fc445436d811218847e684371d363efc209836d0cce2c821b6c1170112328465191251dbe30820dcc6210aae15cc0dc836d082e197c601858d180d0db60dc8655022e18842ab84130112199c32f836d194632a463286390b1e44943638cb1004a3b721b6c6210aae15dc20980890e4e16346508c61224a30840128f230f3506e620986210aae06e41b68385022e10dc2bb80891f9a1c9c291858d1942318489286610f360844327861107ca3a6a291c52318c23174801810f186d148e08b86210aae15cc0448fcd08261cac3948145034e3f046548ca3224a163c3638cb1004a20ec2d38e9b0c222c821b6c2ff05f22fe4601858d0452301c2148215170216cc5c741b9882606e41b68bf9180e06a47e0436d8b460e1431085570b42045c04484130e4e01540d9852306da01e401286c7224a198a1b6c76706da304a363cfc11849148e08b808918c631948928edf182d06e608b86210aae02242ca81b90366148c6318c67224a198476e45238366045c33284130a460fd2332c6210ae602240138661224a30f40238c708a4718842ab859508261d9c17a86511da2207c7a08fdf07a6148c10886c7176e31d2330c6210ae60224012875d0fdd06e631085570b2a02247e9825f08262fe460581a917f609fc604867f0e0244e42a7881b10661a7208bc1b9181a02243108fcd0bd20bfc179820b09aa0be408b8f988847127c37b41b98bd206e421b86210aae108c2bc85970ced108e04486210aae104c211858d0b2616cc5478a0d0c7210a40d38c5e8c73069c6324423811218847e682ff05e6082c04e8075086e155c20987250e4e0f9433b8e9b0b2a19048bd842303662b5458e8b19164a2c9c2758317023e4934830442389aa136424e8075086e0f946438ca509162a420dcc0750bd210dc04486211f9a07ac2ab86610406199421183e50371108e2c6858f0b26108c42284d509b2127462f84290c722fb2422c053034e2112211c4d509b212746458cb118ca069c2458b2e837318842b984130112136c26784d91d362c84211938b0372011c41546618cc202240d98a169117011c23f4827835615fc3338c0e902b08543cd47dd8cb23d823e7c211042a3fd45fc479b834e) (q (ReplayFast.packedGroup 6 0x28469c855983e6346a2abc8b91b662352291c9a912ee105c4ef441f9b6a06a46cf401587be19b400a92e106a20f7c3368437083a223c3138533001a22e44c9830b272e2edc4d6855706a6169c199893b137a140c1f4851b100e20243f488490866148c060832703ba40f420f45578f8221248fc86911385105e2709396802b10742ab88b907be19bc21b888f0c4e15642558417002a20ca29dc97d0266238a00ac41d11720f7c3378437111e189c2a0853b002a003445f897d13364404329807d25d20c745db48bf8a0a1de428d82df100e202470a88490e861cc4360933c906725ec09988de882f007c006836306d2046420b80f5176e1de44e4847d0672132438c89628fdf0ce43bc455787be153633692e0884b0f7c44785410a76194a20fc16f040d10762a683f307be223c32a85410a760d941b3836313a6269427d8425083a107c6f28df31bfe2fec2be85510fde36c4892819f1fe600ac67d81b70ca637241088150884b274c27d83df106615341b383630cda109409983df0cda36cc44788bf118a242c271836306d2141428d880910921cc4091855693a70f7c59a89ba923f33b448f8cf48fdf154401b81af1fe515361ef836706c610dc3f7854d083a26ee4dd88be8a9b10dc1ef87ef0bd218442a688690266274c45f84e312161cca4e9c3df0a9a21a4099888f108e385446286270a0a1d1c19a888692170c2c18a890a8a9b0f7c21b87ef0a32153445f491f874a33fa3e7c7cf13a6247c2f989aa98033bdc3c58620903b450440e4bffa3220d625fec027040d05fe24d8edb02fd2fee1b283631bca37cc1d28dfe97f343348654bed9cd61822596c31303ea047a1efc3df165a48e2330c429115a141428087710cc10f7e214845b07bd2ede4f1802f11c5264e4bd939713c5174601382ff05e6081a1efc429115a14ec299836506c648e446b899307be0f742e881c7170237524c9d239019610a445688d7096e264a4e1c4f72531235e4e19347069e270c85f8133103a12ac46b4bb5861642925c8c2cb21752e3e18c8b24970322cc221889e96d74f5422493cc934b0d9c1b1866f0cd61072405c7e31015223e4d2888e96af4dbc4044b4d86524c1a59ad14120e12cce1948e70965f10ec28d488fa772223a4edc8db005e276a56cc34f217d270e28c813b134b13dc56c48b989c613844d5488f8e4e150400f85450036221c1a1888f117e0c7c45c92e724960b349ae8301229607a44d289c29173223c45f853b002a22e45978f532172190c097822a965f0d0c18f81330036003471c80b70e4e20042a08533003e00342a2801b02de097418081e90c1e082245cc343063e4be4760865e911f223c25b88b8937700bc434488f913e2cb444b888f0cce4d6c438883b10d1223e00a800d00fa032c4dd888e965b13cc56c4b2b89e6120a592c2cf06b12c7658e88969643053c12692a6963b10ec44f48d589ca138446a4b19887a0fa48224ad98e4e491a56ac60d1b65270e194860f0e751fbe27c87ee9377171c880483386ce0d8c308883293731a5c18587c9136b395c42982e522fd26c621e9092934b14cc2a292f70d7d2686307915e922f0cd448b499f86c60da49ab49978656049a4c6c2c11f6d0a2e18c828a930b13e4937498186c60da435d84f50905245e18292ef25e5243e39284fd1c5d24368a38fdc91f338cc08e48f59bca0fec69a428b84a20b0414548d9861647f2468c25105820cf415a488b85a20564146484591a22604050890c907717dc878483389f602cc21245a7a3fa0d4c19a8966885320542d38428904f087c16e47ef86ce0d8c85e47d1861e4c52214c429104e10a43aec4f11f4d15de278850f0a4110a621485770a1e3e022bbc7270eb9148e4d684bf124510a6291842901961f442a0853b0c9215dc4d589bb13c610f475b45778aee04d4434452381962112214c0cb0fa210a429985410c3a0d8c2778367083e02cc3f788690a4622fa3e8c5410a76192429987d10c36113c4c68985133618a4659875c8fa31d742a0853b0c9220cc227898d130a1f444cd48339076267c4da8833137520ee2a0853b0c9220ec422c9d30aee04d446c483b8fa2278c4d688338bde32b2413c7250eb9207601788be902b032c44747ef932e00bc46847cf8f9e26942fb89168f9f17bc2f8890e8f4b0cfc76c42478f4a091a2acc3630ab20e8c1d78de68ab30d941b18de3077637da14fc559053d18860f991328197188406547a787620f1c1de8de08f37144c26e47718d5a0d8c1b4934e81970d8c1b280ca8ebb0d9c1b486f68e330d941b493b0885313bc86b402f8aee1534017842906ca0e8c648402f86ca0d9c1b18369005e1bde28f851d09b910a61b28363085210dc017454d8aee0d941b1854d005d1b1e1d38cfa8b5316a49194621873e1882332d3a90c1115362a686648ccf0c6c98b46658aee0e7c22b4621802a003403f446188c24632294c3190a511706275907d2231169e1b28015001a0d8c22a83df07ba172c03e45778aee105c456454d86c60da473f85790ded105e20b84eb0c42169c2e0836310121e04424923322421f1c88c80df013a1a442a645a78b4e19944048781109244841fd91188ccb105c27586218a36140c31084b71371198633089cc8c4313fc36345c1882e13ac31086670a3613fc2e0462186c618822e0c36506d2) (ReplayFast.packedGroup 6 0x314a034c00d01aa015c653804b192231dc0138c5b0e561ca426a84d90b1a01a44768f250a9232dc2a5856519063f9c62181810fb20f4c6348eab1eea129c0ab811480d3009c0348c5a81ab015c653804b192231dc0138c5b163e01a60de81c718d230341e980290fbe1db41fa4057809632441ae8c77004e316c09f84d50e4e13642a983af030632cc0348cb9093a122c3828bdf17ba015c58f8389059618a431785a5175d01a663b802718b601a40d281b118d21f5c6064069830632cc0258c9118ee01a408a8c69009632440c18cb3075e009c62d85530fb501a61d7857d004e316c2a986ff0e1a16ac65b881b10323a64768910b1e3a3dc46218c53186a035415780690f2a041c63484870fae44146064183809632441d7857d18ee009c62d872909aa1c9c26c818318d216641cd8839055a1f5c38686fd181a32dc24381b1220a3cc4407439b801a1cac0258c91030631a42cc8147075e168c26a84d919721274245870517ba4a743894183875e009c62d8553034a017c0c18cb921fa3cc479e418380be009c62d81a5075e15f42a9859510421bfc24d818310320a4c768855680af009c0d78c5a8097009c62d80570096329c0d2865e8097015c2a2819f18ee1644792804a830339bc7e240578cc232e426a82f905fa136402b8c830302314c250848f108231a415f8295175e0eec1de8ca7107e30320c0c0570cc232e40c08fff194d06060138c5b190615ec38283bb1d8e406c40d40578cc2015c2cf8591194e0e6c0c083c7181a083e01f8ecc8303198402b859f0b220e6c634820f030230321cdccb9194e1c1463484d505f20bf426c8c5309420afc24782951766042c32e871280af198465c802718b6135426c8663194e154c02b90fd103219441cd8c5309421dac4208c688737198465c8663194e009c62d855300ae43f440d8e99030230340148803041e31a40a3855f0ad60f82107c02718b632e4653855321fa206c74c802902aa097c40c86510af631dc029810f1f0a310c149847900921894389813305ad06060388f7280af198465c8663194e1c142bd8c7709aa13641e383c1181a327c0338ee921f60a441cd8cb3195a30d425087d5041e206463486510432015c0c046638e561ca42b28e671d2519862cd86611f2a3032330ceb1021a314a32fce8b18d1197623c8c428c471ca4393921e8ba700340a3872b0e520ebc1d18ca71906164c2b2854882a7009c62d83a9075e0e8c64f8ca719063fdc87d8c2b02a632b22abc5950e521c9c72486fd090e0e341d78001194d15160cf802718b606b40d08c0d1eea31a2299c46308f513fe006820b040e023c70c43698bae163c0ab85d286cb36a46d84151801a1ba48c240cb861247f2006c1510aae21a400689c2817b0cd428293be801b0034078899e801b02f43b880bd0d22003205ec5330a8a197c35f8515121d003646b800d06ca0da425580bd129e278c4e483050a0a0cd41a987bf1c2a422c3608f06817b235c00684e3061647e442888530fda1d9446c80cb09fe141405e871912cd032e006851b086e235c06592f3133619745c0400d801a221a2d3c4050029155e28c800d1d09140619a918e8627143c3a5401586124bca006c015001a1504462400d826e22b42ab889709c2140418988b3001a0054282851b100e38543f4908710ea3a04060889f0c5241a22abc00d0266207443445418a2e3ae2280c313026e2e0445644d785823a8a217c505210d10a619d842e884b0cfc72a441da3fe05c40d98db4862710745a6800d826621a409b88ad083a139400688090f02438c43d88710626047406f8980801b04dc456841d001a10dc00a851b09fe3ae4330441d826626ea20bc2d321290f7e27193ae86cf36840d781a11b7105b62e3871a817b141428089cc80370c7c973400d902a00341b383df1d85003609b88ad02da4e340b681330196003400d80bd108a34d20b6c5410a6605b430f841d25a61504299861f0f9e38020b6c4170266003420e85330b9605b46d8800d003602f487a8d34883b04dc58e88ac882f005433d43e183e632b21efc13325190d8e17f8bfc83374e646d84171835a06840d78cdc802b00540a8c429115900c66cc81a719a1007e19a93aa802b107400a862702e2155c44b8417110d0056212855706ca00546f983631bca327c0b88505083a0f7c32a8627001a006c108813311aa02dc3bc851b1a6a0b7c19c8807101238544248743003e00c418f921309ae38043358bfb1bfe21142a8815107c2066c6e444d79a6a0d8c47a866280630d946f9858706c6379400d800d016e34d401888d50a8214cc3118e0109ae12ac36988f50e6226aa00fc33f0a66007c0068545063607749098205060209dc9ae816e8aaf107458e453b85a6482a291cde50d8e37ca0b8c3df111e231200ac3df111e23142828723002a10741ef866d0aae10dc31393970ef2146c4b582e70672201c40489531c2a1fa43a1896f07d210cc21887b9018212449298970802b005420e83df0cda155c21b888f0c4e00bc462877906722202017c3191319005620e83df0cda223c2918351002a05c44f1802f0a7500562918015083a0f7c3368557086e141428d88090f0212dc4d4813311b6276c3048b4d1235148e00a841d07be10dc4478627096e148a0b8c9ad0a66003400d8db3169a02f447181711246))) (q (q (ReplayFast.packedGroup 6 0x20a422c147028a21122acc5591c85020e00580130105156618e8923127605140fa85589277002c00c80b4915b248c721835726e20c6449d88e5115a240249dd37110d6051c0a281f3006124be0f98d4a9247248c72141f19b4607c469148ad86ae0c7418c8147028a00c400e800b01ea051c0a781a1035a22b46604923863a0c6443288bb10ee13ac950911891c305240a5831b0601237630c83292705233e16991ee919b0c6c0058149028a006477a93829197051c009801d029649940834411a22e4ac2158c8490f020c449594267826e0ac4133893f0822252c18584ed026a23d4465893d0662200c808426785621044005801d119e0c1409a88f501ea2b642768e170d22099c47089e1254a2592133c4ed1c2e1a44182850d119a23744af80e5049a099c3d588d38f820052466c33508c60c1429e80130fb223341a9824d0f8221248fc84bd09ce235c469908f1d25233e158846309da10444bc83110016007409a88f501ea233c4a8847f01ca093434892a32465246e84781231d850ac609a82b0921f1b4440942b188220ac445d48f980fe0732158c86510ee007400580f511061f6446084eb20be1e043e08013003a45d415888f911b2256a485c0130032452c06848f981ca14f40098e7d107123d60a3814b068e041437282be91db23b447a8d590772355247ac3a7075a355a476ccc519860e846634411826a007400580f50821237e227852088231044278853500161ab423f88df090213441c188e388aa1482208c4f10a22148497086ad0822120246fc5430a6a43e497083290c3d236e18792fe91af127424f86c101ee3c0a46ac513264523160a581450d6a0a220bfc57f02fd22fe392832b1c8522e648c88b392021a5c48e48ad92020394464489f8dda1d2a44bc43d20d1112e2258a9508862a3a225c44b087e2aba447c1851d45221e5618ac70d8a29c2292c525145228c42f78a349103138c3bc487b9af635440848ce290eb20f42124871958210ec5574869845a49ec2fc484583960d9c4724841801e001405b483f8c3245ea21ac387086920e66a3848d1ab920ce1c4874e904b11ac07e84a090431bb43738362903b0cd483987870029205619584fd01de433a405c30911f20052401c781109238823efc0df1c751f6e23f910708f50ff61f4851b10160ff23a5c5130e951f6619a87d5860a13ac97f47cf89e2143429092e10d5a4f0c299906f009243fa3cec50f09e21d3c1c487508f2f1cf4264874f1c8616922c2c1a70b091a7e194869f0d5639c430183628713165473885dd07111e5636f91528ee317742cb83628edb171c389476b9c3a236238cc50d1cd91be637c8fa50de50036006937c8dd300348d146d3801a48d2363c00d26a51ae600693608d4f00348e74663801a4a72330c00d24e9197e00693388cbb003499d4623801a46122fec00d256d17e600691c08bab00348df45d3801a3ec22d7c00d238516ae0068f4c8b4b00347ab4583801a16ba2afc00d2119155e00691688a9300348ae4545801a4592267c00d21c112b600686b8894b00342fe449b801a1a9a211c00d1d05100e006907687eb003425243e1801a3be21e9c00d1dd90e6e0068ebc8713003475a4363801a1522010c00d00410af60e485d4855f3a4c29b83f0855b3a5c0028f2e8307144c36e874a8303019c7cb4173858a3a8a0abc4d50e4e136420d842280a3014c0284153804e06bc0d48c54827f00a47674115a6d61f0206ac4eb2755028e0d781a118c1015e01380a300ae3162051c1f303e2308a034c02705fe0bcc1028e2706c5015e0fa8c148097015c6538c77009601a42a2819f004e316c26784d9034231a42c98f250905012e006804b1922015c6538069033e31dc2b28f3319721514621802718b61cac39484d509b2127424580a3130e15242c98c690346303401f82bd0216314a051c069009632440138c5b0ba60684634406980ae329c0258c9118ee135426c806901461c3c0c0849d027e0ec41d18c0d1906071c01f82bc814701a402b8ca70096324463b84d50e4e136405180d507620ea46068c9f038e3cec7a885d7166e4e1c229849d095a2fca06ac3a31905028e02b8ca7009631dc26a84d901aa188c05182af093d035602584d509b2127465c80d500d2015c653804b192231dc08a813f98a632e417c82fd0762174c6068c69057e071c14a8b1a822b03540348057194e012c6488c771d5631a408a8b310d8a3d043cb8e990762054c606411580ae329c0258c9118ee071c1d88c0c81ab015c653804b1922121c0b980a38e521c9c2c786f280d3015c653804b192231dc3938069090e060406a8c69037a028c5938825164503560068c770096324402b8ca700d2060439587290e4e0354659858d022a04fc2a48157133106063878173891632e20abc4870e521c9c3798825131d04fe2c6802718b61cac2b285610b7e320c6008cac822b003402b8ca701aa32cc2c68069090e012c648802718b61cac394872711da2c9c2a4854b0aca320c0c087971e820a4c36886fd1971035606a862702e60bfc17c82290bf10356006862702e6015c653804b19221cac17f872905f21c9c1148215080624bc5c28629244a2e0a034c057194e012c6488c7701aa01a46598583022a1f7c3ce813f1fca31a209fc4d509b23aac24f411587a60e34634805d1d56) (ReplayFast.packedGroup 6 0x3409d40a38422150c29e8535028e05242a3814b028a0854432832727060814059861b0caa0d2c11482270ba619ac0258c5b0146329c634839f0aa604a4226805b18a5085610a88648ea70d34180470d86121042366c4e927551b260d081af1b9900c601881a1035a33622dec24d26890d262828e6a865b0ca44d042bb867e238213dc377233d099e39f832b027508561a588be82a713c4290413d85020b5a00cc335066624e2005c00b003204f410a88dd016d04f60a48145027a08541948204827b05240a2831f040a015a00ec30909d20472009c87710ca23d400987d90956272a009c8f5068e21dc4328351028e052c36f855906920afc19680f7002616f43e0401389ca0c240a2835305ca445c3bd80e509564a9c08881ad11e100360098865001a22ec00e813d028e052c0a282bb0d9a054c17682b70dde1b220a9c1450576054c48189650cca090c4ab88a912b9054e184833123fa1f7c05c413d82a6099c009401d82a6004c29a800b003a151c13d88bb001a04f443242678a6a002c00e854704f5054e45d886504ce0034462832105da004c0a290bf02a60aec490415390ca004c0068267118a0bb4190866506a2143485f823f02a6020c8a888ee84f30414981400d90ca004c45d8279065e0034286846309421d3c1988335020a259213cc30906a602e43e086910f021d4c91941ed8d221d4a006c01310ca07b413382d10dba1c3413c88fb001a09144e8400d8026143400642798a1a09e4006d151001909e613c89d5048a23f213cc86304f24f0a0f6c8bb0026219429a800b003a151c0f6827b8d7e03d49e141ed84f607b42ac427b9182218c0f6c27904f64f0a006c5430a7a14d42a384ed0a66211422a800c827b0c843664013827a219445d855900264aec0f6832110ed07b6432813d1176004c95d81ed11364dec2ac84eb028a0c84492833327564c7408b4013916a04f4447850f213a004c00e890b020e3b2a447c13d069e151c1a882670e4e14d429e814b0dd2085243ec2c3111d054e0a3814902a64c2c11447df8d221f043ef828c8d9b052c0a281f7851215e4143413d827a099c29e854703ee1bf416286cd04ce231419086c88d9b0514432826711760aee19a830909d61b320fbc13d04ce07dc168801d00260aec0838865028e051443e83211146257c4e289e111f61b4407c8d6b034235da451c2671182218e19a886290fb04f413382bb10ca228c364833506120d4c3df8e1520a621f2431c3090296051427580b9236e202a0fbc13d04ce0aec4328309028a231419081f7138a256c4e584eb06621b3605c9067101507de0fb86c9924208fc04188fc83ef0cd4184814506a61efc3e08e150f02414c4af8903022e44840fb8da68577051c16282ba827b2194184813d11820cd4464886313ae270428487d9002a045c05c87bf0aaa38543a3908b0bb61b3436491888577232c15d48c99182207445148b98eca0052454c50f22a1226e28790b890730c8410647378a223e0238fc30b23021cc22dec78121c50d260a3814b06924cb2158c4e323f102e692b83528107020c1588057110621b438f82c310fa02e443288e90d7622ea05cc2b10e3e0b0c43e886d00ae220c0418691017222ec46c87c110924ebc27188e48173015c158871f010609ec140800b003213f409385bd01711c7e436805701060ac429a85470e3e1cdc43b88830d220b2c133887d11520cc49da87c110920f7c35688ba8e6f1afc16b8347117d1c7e04182b110ca002c43b886d00ae14d40a4801d0a8e052c0a280f50276039413386bf05ae1c941a383010e6e24bc6b140838562015c29e800b0292004c00e80830e3e22e447288eb10ca21dc07282d701ea0d1c44d83350666230443988c9207a228c73e81291071226e02b800b029200749bd821510d2226c313864311823e8400a48eb9172239438f82b1058621b4432887d11d2200445d48e98662045c27581f52755239609a88a891930d1c0a3814b020a449a45cc4b7010622d2459c4f925e122b642490b0908b1434290475381be4f0a38fc05711051876282874681070ac416882670596015c441886d10fa04ec4548331218a22ec87682430bd217dc457889309ee051c0058013028a17240e6807f01060ddc26645bd8e7e08522acc727069e390a18ec50b24f90ac69b892fd00ae002c009807f0b96085210bc4fd132d085644181ed90da090c457415382a623fc49582431265054e0a98909047a24520a9c235046e25ca02bc34100ad02d610b82151a79020e228919680af020c0a9804b026614d439284db0a86002c00c80b500ae18742de875282a7054c29a854701061c940f686bf117232da0f6c083063a0b4c0f682b111c907b6041815304ce0c7416982c905621c7c3928727028a23a447d88fd11e623ac18884e3049a0ce45fb8c5b03da07cc3da9268863b020c179835882a7020c1798b2501060bcc915808305e60d64041815301060ac60a3814518d2068462d4153858223dc47585470e4e14f437a88fd0d8a32e2051c147028a054c0518c56810705240a58083063e0c02041c0830292052c1ab8300810722b472185590106245448e831d119213ac18c8901028a211448c826712260ac44048e0f1221211618c85350a8e1bfc45986bf1bb9020e42283190a6a151c04186bf11723772041c5c90b8e)) (q (ReplayFast.packedGroup 6 0xafa216c3770b5a1a448de84cd0bd210b476148df866a0c2c40581ed0171237609b888491931a4439987eb8bd246f2364c6bb2785170622a88b0889b0d741af889d110a22c422685afa52a18a43f544d589de237a226c89d112a10f4458441fa0aa41d2209c5ef22310ad62f785c083f71454837419386323bba0c0c59b030103b60fd827681230d1c128832309ee03c4365813301da104c46488e5162e3e6c8f180ad014e008415a806b032604c426a8090856b0d1c1288b1723c60ad415f841f14161134048d17101221af43548362883f2c5c50582510b1e113436485af083d2326076832304a203c436584f7068e3b94471844d22e2024446486bd0d5209fc1b1819111ba00e447582bf025208ac2c6841c91d7163c20e48dd864613dc07886cb01da09441a38ee511c611348b880910d521af41b1819111ba3e6c15f85f92521238e209813301da282a209c41311c6138c884813301da0c8c36580f109ee0d1c12888eb162e478c8dd88ef047211345218a4122e2140c597809110121a4442482b091d7238c076910911d623be25b8a1891d70c8c1a382511dca238c88480f1047e113410f88e9896e28ca226c729004e113414781a1035e1af46348ca70b260d8a471c0ed026a1b2c1a38a15047e08e45178a47015a087c46e84d51f3623862fc813091bb238c33048cb896e2f0a464c6cb01e20c8c93581fb050d0246048834704a20a3c02181fb1f9a198446284831f3614bc268802103d2033c09844138646094407886cb01da232c4648a1b082608e452648cd954e10ec55944138646094407886cb01da232c4648a1b026a2b142098f9b11ba17e405688cc91bb0d1c09884d5043e233611f8a3488270d1c09488dd05561b2c471866104a203c41918043051e1af435488e51dca2334470843706c608ac2a4858d08262daa472c6cb11c6198405680ed02662c5a471c8dd055604a407686cb02660d1c47148e191ba0aac36588cd02522324191825101e203b44658133068e2a9c27088e10cc2238e0538091044e2c5a470c32301e21b2c4658043015a0a3c58b86bd0d5208ac3138623272e4e6c59c48dd81da1b2c128832324d64a5c0538660919b475446648c98646094407886cb01da232c0998a8881db1b2c078825106460b0c0768287004e45c404888c90cc23e6a466c0a90cc1232e94586bb2371232612882c301da420c01048c584a2421414782c3204123060ee82ef04ae081c7208043004122fe18d92e69177417c90d88128f730d7c1b087b8916b0c140729241023522be18b8e7a8b5b13cc8e987c701be214490c85ac9147171c22883e69127138c82e904e911f18dc3bc478f8c223992096c343063e13e4096426384c61e3a381c67f0e063eba3c7c78f02a9218e2b485df06c5002e00588629067002c419470d80161c32096c00b025905160058144828f002c0a3477180161dc2410c00b10410e2600583888d3f002c34f479d80161e7227fc00b09fd05460058150901b002c40646d380161b4a363c00b0d8d1a2600586888d73002c35c46a780161a9a331c00b0cc5198600586608cbf002c32f465d80161972118c00b0461188e00586228bfb002c2fe45f9801617e22d5c00b0b55169600585a48abf002c2af42bb80160aea2a4c00b0a9115160058544899f002c26744ad801612b2252c00b0949126e005849a8847002c21144038016100a1fac00b07e9201600588048737002c1cd436380160d8a010c00b0041220e02d8f42810706b46704057834e335a005c00b111e015a005c083001608fc441486b8a1a39f2041c86b0106223e0f5800a90ef367443b8dcb034633f243bc1b1034a337a1dfd0cb17f237fc1df8cfa90e713b4471421586960852436c15d22bd21962318f2b2796127a431c4f70846385a2f3c83d0bcd211633d85dd0cf920ce06780cd0042198499948258b921f7e0e7803d03950bae12b90ae83ab075417547c9836a011a3bdc20914051c3627a86ad25c2181c2fd873d0e260bbc2d88efb06c5192e27383e9098d186e23190e8820f002400281068b5f3aa40fd82a88ab315648f9458589da21122abc0530b09154e28a88248a8f0c6c90944d7867a135a299c4ed0a65150e27c93b682930bdc0a4453d8c0a460a29ac3d11e8d11360138c5a82f70c5c7104141828205ea150c345054108c62ce823085770d142ab41a983523f820fec02703f909de013827684270cf496d414b86524c820a4c2ff0b5d051e28988210e9d051618f8343025b20cc75c4019868642fa009c4e3143500360ee9334801721b42a1853d028e05240a5800b001a0c6c9c180190026183c10a864b10e604b405ac0b51a86084c6e740138266004a00cc14902961c9c1a18300802722ec0a481450636081404e93830bd24794432400d801621b40a4814500324e0c1048e1306520c9c4418877013a0034199886501aa22ea006c00d10ca051449b89310e1a13ac89089270f12004c42987c912690066005886d11060064197844d0bd2183c30888bb0576224a00cc019089b21cc11e88ae842b1c9499740198bd2183c30888930292052c00c8301064e085200cc727003222ec15dc30b09ce43aa051c0b50ef1002e43685430a7a051c005842505761c9c32481331199002e441886d06a205140518119089a0ca44d0800a889b028c08c8351042b) (ReplayFast.packedGroup 6 0x1e044248658910b110c215486f93ee12a487187811012146c21b842d274520fe25489f7067618dc3bc8361886e10fc1b047b988762aaa3c3c4bf1cd22cba3b8c2cd24251ce61858737a0a21e1c8fe46b78f7e4b4234dc4eb0efe211c32ccb2d223116b60ee883e898f03a484744b396ae456a249d0651c962af220fc89b15710e5e09a89f6872b13ac282851b096610dc1b0c42d15210d7e09b8ab6823f2adc2738aab0a061a6c59741198b36239a040c081023e046439b411f86be047c461435f883e22f439080810926139408983970a061ee44048b2f083e22f4040831709261394089835f06c21c841cb85030fe2214439985e9098e1e24890809d072a037c3e3869127421ee4404851b086e3a9444a4397892612dc1cb441f823e124c9a383f9096e27721fcc51702890e261c4877109390b7e28982ed0ea2439c0a3416d8a26118c27a87250e7239c435b82ed028e43943a8411f910a124c282808109ca0d841af90df1012146c21b84b7096a047c4c889b7165e383c4d389cf085a38e44ec411f8926020427284b511d61e2482f84ab02da0ce420f808109261394475878905be047c04e811d01be2214282836106be437c404851b086e1c8c08987f110a24d1c95e85ad11de25341fc89428b5b020424984e511d61e2416f811f067214141b0835f21be202428d81130e461fc4428896107f2256220fc9890c3625520b6c493010213941b0835f0e46044c28284b5110a437c404851b0fe2214442c87470b5a05b44c593470cb244644ca416d8b5a05b41b0835f0926020486f88590a0a1d1c2728723022623ac3c4905f101212ac442851b0fe2214447986592232107c9a389c6883f020424984e5022612ac475878920be05b42d688f3083e12d443786b5128923ce4df8947134621e635a92768b5b05b41b0835f0926020486f88590a0a1d1c31387450d8213943918113096a22141a888090a3610dc3f888510caa23cc34887c7235616b20b6c36106be124c04090df10b214143a286c109ca1c8c08984b511d61e2482f88850fe2214447a88f30d221f1c0b69347132905b6442836106be124c04090df10b214143a286c102da0b3c43c48f58926141404084e506c20d7c86f88090a3610ec8ad89b291e7124c04084e5096a23ac3c4905f110a1c5c38982cf0b8e2502442c885092602041b0835f21be234a478c4f507361ce2477c6b5051523ae040849309ca044c1b0835f0e46141426348e79cfa0e740368eca916f4b8438686070bf622c637086d706c522ae0f18660872b0204089836106be0e52171d359204d020604082e311552296284927c913b1454267813090cf0bfc0f081df208d197e2e3871b0cbe3afa171c2e310cd223605480af00410b8e44682e3219222f2446c4b7116d1fde76581fb00da025c2fc80d085c70b8c25584b7116e1fdc461476d8616138c4da82b08cdb1a5c38f4397936e12ac00c89ae85c70b8c25588a485c712d425b82e285cf0e440fd42e38a0a138c390836106be0e5c28d8807101220443f988490eca0b9c17187310d2213dc231847f01e219b493b888d0a0a138c28d880706be0d8439087f301021db422d8c9c911b252409993b512e91db628284e30a36201c70a835f06c21c843f982e70e8a1b04171880910921cc4348876c8cdb250409993b512d10e5e336843708c6227421d88b7111a22c444a927706ee246c35086b121a20e5a46fc4f71c2d23761f588c7904222e6267930290ff13f423186bb01e211fa15cc34f0dde0ae2437c99d24ee260a3fbcad911491f4623580fd01ce3bfa3e7c72508c61ab42058eba8c7f18fc0c14737810204ea336c4431139051627a8144825b145c09645af8c864c422d6c969131625fc71c899489270204455444d82ea0a72200c0e511d9020604088dc872f0fac1b14395a46613ac7cf40818802020444641ed90921e0491981ed0f8d020625c808086b71434795408181020d6a1aec7cf0d5a1f6a040c0810a22454444a435b9162100444688b7113a11041ad88c30f2a21fc288836106ba0d7c1a78ad90ea2409445286270d82141c07c84310fee124a1adc50b06ba0d7c2d7428589d6237a040c35b010222c20b0c395072e14b40028382810316b42268585204e1bb405f863b0dce0d8c1a7850f21723b0440b81350e4e0fcc20084ed08c613747598007002e02648cc808108fa20149e1408189da19bc33683f3080203d413682851c2605841b38081118e028447346c9870614ca2d6c401114a12bc44644d189da148426886ad25c24f5c72d847e889b16b409a880110ce13a4226464b89d2236a2e0c59b052116b609a8361118622f443387230226227428588b90c950d6e1ad813510cd0ffe21e843086b710041ff835a883f1c8c1b0835f083d0d6e1ad85ad117a13a42e088b71186113440e880b114a037c364441f8a16107a2e0c415089b230c3e8887886b70d6c20083ff888e22321adc34f0b5a13a41ad835f117a1e7422683290b821f9c1ff80a110dd170618487650f1218248fe89048b5b0d6c1af82b4889b100c121886e88031cdc2e0873708aa113c21b88dd06a20d6c1af8895089a230c20088bd0616139c2d6440186b613c40a5813510de219c05085f309d210043f387892709113644e850b089923961bd90dc91c709448c345ad8bde41f48524225844a))))) (q (q (q (ReplayFast.packedGroup 6 0x3952235c01708d6411a3adc327240519de05386768eaf0774102474d82ea0a5a3a1c3e10601020e0418d9e853327f44f489e513da2804362904f02ea0a6239fc2a704e2152411446fd86aa0b3480c46f98212354a35bc32921f119de05680208c7302fc81392e50c1918ce05f90270c1b1b5431144c788ce131a2eacecb0b4f4a14330459d8c2a180c1b141898312190c1a685c922e61d3436a855e8b27167437e45879ca2097214cd21510b505060a082988a57138c28d8e69097d149e2aa84c38d3a20dc26142718e523a9a040c327016646ec18082710419000e0408002828302040a044c5810214aa261c0810ff5124e0408756888b077c33044338ac20c6c2a381dd1d0210942ff81bd0b2646bc1b18729054d107e18d934887bf0d2c308832103ba45847f591a90ba202c42a491d710d10e5e1ee859b233d0d861bb88a284a70cdc409422d8c661d0c2c3843081cf0774193834b22c246a491d8549045a21a407391d704a613649b6435f8666236a17ad1a90df10a861a08b8e84f7232439841f784a241b20dcc6111d7d050e2af88c0818b0ca43ce40c3818612f40dc8a8103ee03140a184f1026a052c4fb8a2d05420ccc5228243083d050e0fb81b9150203141a787270186131426184bd157a0c2c17a89f704f6050c516427b83ee06e4540827b01890bd609a80c48543236c4008a5a83ef2afc061850b15550746190815904a207da0dcc137018b030c55b85031555030e0618ab7018a13c409b8a8103722afc0a58a2d0e7e030c55b80c5026e2a040dc8abf09e2052c0e88a2c8373030c55b839701862adc09b8a81061206e455c927d0c522aaa0dcc0c501862adc8328a2d026e2a0419a851122b2454454f40c581862adc1cb8abd0e42030c55b811309d60c5c0628a81037228b41508abf0e4e0d3c0a1c2f5157208f4522835f15764aec52d821f1c4629bc12580cb06621efc3e0811727561ed43c085ef0bd602340a192330ee600b4052435f85ea2ae411e8a4503ba0d3c27585110f2a29bc3a7875106621b5446d81172756188c52d85e9013a059441c42f58a220bd455d887309722a4217ac4eb1136291419988db14b60c5c3ca85ab14de059420842a1866a0a8455c8aab260241d2150c1b9145a030c55b8aab0fb20a8400a8a5b148a1f04190849285430c5c31b927c84f71cfc0e8c89b046a29120dcc0c3156e090c55c8665153e14448a840c586be030e06180c521923eca062c0c3157a2aac0628a81061606e455c88850886149c516823d1cf62a7c1938a450bd245da0dccabd09c603145408aab04f62a7c597880910924d0c2f482b10d2206e452283330472284c408876503a228b406193b522de296a13dc1b9148a07445168aab018602cc308827b086e10fc2108377152109ee0e88a2d018a2a041998abd09c6146c40882390eca082450993b502b2296a0dcc1b922962afa0e8c0c5112906e655e84e301862aac0dc8a2d018a2a0418583350d1e2ae40e88a45001a2a7c0edd3bd165d07463478ab9066a18dc1ca8779153e10fc0598611239a2a420dcc1d103722a7a0e8c4e30f0d06e67d981b9148a221455c80c5150208fc50981db0bd217240e88437087e2a4433b864104f5076e19a90ec83730c54271833b20c218dc42c8779109210dc21d843f07be1ccc54f8a910d221faa062c13301870d840618abd018a2afc08fc4f5029503161b080c3157a450454f83290e4a12a40628ab91556456c4038e15210e29140ee87e90c521a3c9558897150229bc06082a10a8d03160618abd169a0d82061c361095227dc08f8abf017e030c52281dd22962aac55c8e0f0886202445787810bd2448404e80c514b60c848e885d4818b27dc55c83170a4e21bc54f40c381862a0406281b90f722a7a0dcc0c3150206e411e8ab883730d840618a81018a10dc3088aab087e2a4411c88bd0cf9031619989f7062e12a49df40c3823e2afc1b084a913ee0c6c0618a452296392c55581b91571030e040811f157e02fc31389f70e42044c25488a10d6e2a7c555843b07d22cbc40388090fd21fcc3c08849086648cc3e380c3018a038c07086810eb6076a08fc9f70952047c54082f50b4e146a17ac11f150227dc17a8a9f0c72234a1cac43b0c6e4e5a08fc9f705ea2a7c1b084a90636047c5228e4b15562024597411f8a3227dc18b82f5153e149c55c811f0bd20e5421b84450cfa2a442e38fb2872b0cec25487790c6e2aaa17ac4a905ea2ae41ca8a450c1a2a04555868f888618a49cb460d86c218342a34395907e2aaa17ac9f70d6e2a0417a8abb072a101428042f586c218444fb8aab107e29142e8834b03ba1adc54084a91d7e2a4421f93970a36189c404853d0cea08a44248e4b222e17242d880010b761f1c177832103fe3f4c17a869123d61a3a35bc36106360d041ac860d90de296c1678fb286c327dc51688c315021adc55f8361153e08d42598a4522962ae21b0c6b7157e230c5408a2d06c22af439f80bf204e1654306863b11e11ade4618a81145a27dc19a86b722b22a7a35bc8c3150228b435b873f84862ae235bc8c315020cd45168361157a12a439f860d064a296c35b8e150e8e189c47384370cf1239e28d88110eca4b42461ca2d06c22af49a38fb2912b08d45404361955627dc3328a9f095222541b0851a917b172c50948959012) (q (ReplayFast.packedGroup 6 0x59e281906881bb15b4104816701b9249e2e8831b17fd08be18d864f0e4e0d0c1ac822f05b2078491649138686051a29ac3430c76244c0a343d38a6a165c1e9492583c24722489c81703711c4e01c8712845f193c891822e8287063c0a183008bcf077418d85e691fb1e948518392828709640c88142854b0a94489479b8e4e1e6a264c56125810bee2648f3681bb0bec06e83e081b73d2406d428d9eda3f1c14648f38a2647da458c097218d228e8f593d090eb494c900889c908b118c43a884500fd21d601f803b08f9036e06d864c908b018c033906e8ff71bac1b142eb8cee048c07fc0ff05d51fde0e788a303911c4e0e08f00837305740e6416f82521282008c31b03ba4d24294833f09b21454974800902de04a400884a1037219742f3ce650ff6081a0b7c515067e1e942f38130802304a443a849e80130c6c0ee8529067e136428a8019002204a4250849f0dc246d4727913f1162081c004816e8a770c6c29d467d91fa115a329c4630b8e0c6c9a480190a2a0d0400b88f30e26194a00bc01700124c9444e467588c619ec33e85970405077e0ef83f08ca7174433a86530fee14bc458420b87a6115c30886750ca614bc0f0820b040e02c40b747138bfe1c4a33ec67d108a1c4e32e86630e25248e39488130ba114f693b853d0cc503260648ce880d73ffc24e4011a4a60042030c06b00c2073a490cfc70409247e2968fac90eb408c43a491d82524c0a48dc0611f19161e19d80a287a719ec422865280230cfc18d8e810f4a00447288e4f1dca0f4a008c33f03ba49cc74080110b0d246691f8f668adb082c2b682048d1b37240d38cfa89b313643468300922b138c2708b8a9227478c1b148b191624d448f1491182660202485c24d258d1d2e331874a9213118c7d54905896e2f2a224c4490851240e8308a8a92030f7401f83e491ff144c85c48fd8c2214f433a85b106c5132e265916c8d671acc2dd871c91f7238421d84b7156123de554843b156920de35e883691eb118c24e80711e5509562cd83210dea4bac29f8255051e120432981631e5e0f2433d474b8dba1c4c2e3874a91e70e3c1014579a4ee15e493f48d593e210fc4fa474b88c6144c36e88d50e9638ac24e48e3a60620e637088389147159c2e7421583ba08523fdc0431df9183e30792e08ea70c2c18489fe810302049b443938ff602ac01042e785ce110c21d8aa285cf2abc2248a9c81b7078410540d18e4e07743a940818a320b9c1c980db0102491406840818a320e4c04082e7a2d60b9a040c46309ee455c04047b98dce1c9c3dc825d23c620823dcc52d0a6214bc12e8ec881b7235436e851308c61274038872709ee137493191570f72108c04b80da8f730c9c3dc81268fef1fdc4518f208fef14e429f8f208d8f178499340d18a261c9c23184f709ba455c06d8097025222e40fd87f70dda01b474984c701a1036e76580db204d02062898727010202fc81390e701b611ac3638eca90e3448c3a843fd82b2384a040d0270dda1b9c760834f0e4e0ff40ee8813010110161a785ff0c16051a1fec34f0e4e02fc8138ec10dce1bb4891881303c202021c9c3270726101427e88711552138423188e3248a1ab475d8acd08f62ad42f4844906d6140c1fe48e390e2230e25b8ad090e30e4c20288711185238625b8aa490e321fc282924510e2138452b8a9d15460c14314927c90e3141428c88e311c21f143f6851b22b621c2477c25d0a723d4a470c33511de1a3c47048efa76a297a471ca9d0d1e2a8a461c39314fa14142029245150a456c4038e150fd2230c5339253018229fc314889691874aac53f4687896a2a6a336c2c511c51016336839326ee1a1c5458aa915a6118c8748ab514f2140c46c8405165d1a1e336926308c60e4c87488c30d821a1a461d37711de0cd49ce88610eca230c46c93b514a123be2828a7d14ce29fc19c8eaf165d23ae193830123c6077432948c3a76a298a449c503156919b6461839326ee146492982e7112623ac5328ad315a219b453c48eba6ee141425b8acf154a29d446c87c50fda2cbc55842e789ee1f448e386cb0f720b9c33b48e788762ac246fc4cb1fdd230e461839301a31454036812922ae13dc0688f2b019a21bc21187d121ba3c4446f48e1a76a296241fc251057d204e30b860506c51fee3fd8020872723848dd80b30a2a239c8b5915701d2204c09882f71b56108c1c98391107e4e42473d1bb0166455c074881303f523868a0916b11c21454094883f0dc23caa41fc51509f6118c343883f10712386461916b00da04a44708e930b364c0a470c51500da46ec193915701d249dc981886f1e261a1430b935f1e11224e5458a89150e299c4498a5291930fb421148c3825207ea45ec02724391ee605387b885cf118c17393a490df0d2c47044cf9afa0434674446988d2128206dc32701fa040c0958129099e036c1f080a724451a1e23190e922ae14541938f2b0aa61274081812b0252133c1f0886f014e026c34390a8914709748f148a19b16043467d4895855e13723d3c7a7123d21be38b87131d2a0b5241fd0e70a7920e62318663116220de1bf93d09027040c09484cf0ff70f846d547eb8c562f92068c4f708c60c9c03680d1012e1374394802700963c241c7855f1ef51ee605684ce8eb707743ad47878212357a3b9ce8b2046) (ReplayFast.packedGroup 6 0x1b04844419d830e002453f8a7d096e2bdc5e4883b16a1058e28a91f724a6189c0b14187830e22dc0ab4187810244320b7c33b111d059e2fa84c482c703040b34157896e2a1a092caaf148618ac55a406d96fa2dec59e806d16f102c652180ab846a28aa051ca7d087629fa036c5030a55004e1f781e680231a9c10b400d83963f6c0e740098102004c18d833f06b20774036914100123b0496e9349005e18141388935084a04a428a83df1c9e118c1528124801301b48a0808100260cfc0ee831b001200343c78611016202ac2e88927040e227400880a2801301b404080130012055c37e85471269055e040801306360cfc1ac806d00120b6447e81290bb2077498c84d9228214542fc930d07ea049635f84a724ee1dca036c08100260c6c19f835903ba0494036841f25ba09c430b8133020a179c305855f0e7e0a940c882fd057d01b6009812501020c6c19f835903ba055c03691610dfa46a41fa86170a9204a4212883d094501b6040801306360cfc1ac812511fe055c036812905b245340ee84d90a2a04cc06685fe80db0b6419f831b1d021e943138187036a0cb4036415780260494040831b067e077429484d902ae1454099816f0cba179a0abc01301020c6c974833f03ba48dc93941258102004c28c831b067e0d640ee821106a207ac09292dd1232116c1738c9f06020a9c15482a31b921a347028d8b048e220a092c0810026146418d833f06b2077422d82e7024a04a40ab86fd04ee2464495820482af020400981250252002418d833f06b20b64040831b0026077419f84d905ce146422d83590a2a04cc64f830112421282092c08100260c6c19f835903ba3a043d281570dfa09dc49391a924e608142c1800f10823d640928e1682af1e94740859900120c6c19f835903ba136416c81b50eae249432487270a261d3c06890991241002618d92e90011050e0ee814281bb1b144f640a388c614542fc830104b61e4c9af840c80db4ddc1aa850511f6146c3f7880914ee392c4f640138102004c18d834102660d64036802f059e005c05180dd02c604a496f891d03f624cc0ab825507220f8413641638a2a02041a0813101ee01b437e801306360d64167802f0266028c06e829925ee066c25488c30a0a058c30881fd11f606720b1c08100260c6c1a0835900da0b3c05180dd1186141428a813101ee1bf401781330532040c97b8017033612a4493839307c223ec0b1819d8a36161c40491171499037628a8eb9080a15d448940a381020d04036831b06b20b3c9c8406d8102004c18d834106b214540998463002e080c036810524a612840fd92df0dd61bc4152839101ea24cc77e855f01b901b604082030026194c28a813309520c6c1a0835925ee118c03682d9026206e4498819d06aa0a3447d85050a36028c40488490765080e04080130a324e4418d834106b21454231801905a6080c105841b0e1e23d2101c4630a7214b42d882030cea165c33e441b84163a4c387849c8767292c52690b1147101b600b812925be01b21aacad115a6299495d8a00851b0ce420d41dfa4220a320dcc5131d72244c305815d041216fc37e8ec10636492c09985350e2624c40dc401383be004c1aa812924424c0a1aac01324a60d52155cff51efe0aac251435583be065a117cdf319f60ecc6ff419ba1560652009c51903be020418d844306aa450422d82e7045e004c400819b24a64bea0cdcf8f25be3fc40cd422f868608ba1aac0810636482c22181df01020d54117864f0026112429d8f8f016a14f625b8a4a8a77118c29d908f24ee0a0480a92c3083908be2898ec1045e1d42221c081268e020400c864f06364d240ef853d1f1e02d45248a3b1486293c5268339088618a4440453d8102006432781df00261124214853d0a77146422d82e70d19112628c80850896117434640138026450450b8a05141e28742708448832b494c0ca887488530e3c2db85a08027285c5028a1d00263b5c214441b867628ea0efc08106364b740ef92df264a0d0437e81290a7601b60fd930300da106c9a8874283bf020448887b90c9e0c6c90586fd0dc24b7428a83410262005c231819d124645040ef419d9cee06723dcc6fd06364b7428983430e9e1d4400b87b8924702d44f48a4b14724aec52646fd863648f20efc31b25ba1c9427a84dd215a1cf42ef81df0df91b8629d80808b431b842d043df8c2217443c780ab067e077418d83df019e0c0446092fa91bf06cc0d38dcc8c2f3a04320833f03ba0c6c30b92530abe0b6433bc5d12321185e13891a905b1061e8a681dd036a061c3ab915f0cee4c342af45ff8bce17fc2af83f10e520c0426e892111bd18160ee819112460a9a2a3c1292282151c19f81dd06360b6449381fd0c0a185c10291311f3617e249ac547067e3a043d28599202e496a1fac3f5084a48c492748fd859a0c6c0ee93190bb20cfc74087a511fa16640da930d124a0d8a48cc1dd247e2462490c2cd03ba0c6c345935126121d5c2b681b507ea109248cc1dd12322482489c63b12250e4e18d85150682494c098801725f6040c1c980b1232524ce93b927f050203d237cc6f91af924c630892ec83730c6c1a080170a2a4b743a786e70dda205c9a887b91026478c97a8913233216fc0dc492f896e2c522e0c1fb0b822472152c6eb0de20a92495cf27261d))) (q (q (ReplayFast.packedGroup 6 0x4cc0ab4011802222dc008800909c202641a440118012004427080d30102079410b88090156146a10bc7811092182425f89fe83cb01b40698009146e14a400484e10a0a146c4048781031f279c82f8a2081a700241c940ab8a061414055401180da14649298105019e034c0998405062a004419584fd095a1b945c8864103223ef42148457114100460368009002213f43929253019a041428a834b031e061474e86c703ca0fc20c7c32b09fa04cc03680cf019a002428c8fbd05ba108c10b887b0df60b6422b40118656494c06780cd020a14541a587d104a2063c00886a7107e21bc77280430de2126c14744058a0614145e3431582660672069c0d30a3204ec04cc7250a2a13d404c90ad0bf611aa069c5190276059c46184e10a0a146c404878101a614ac30489fe82cf0b249a482ef230d034e00489e70f020024270905f005e2882055c40516cd02062708487010202ac18a850507d2095429588071012241c5a58ad71c2a1fa43c0884921be1fbc19c93930e8a08b491987330d0618bc0698166869312dc482834926e51016584866517e10fd6211821687df2894518929514550f7e1a28eee86ab19041aa41e583ca08a21cac0270285063e392832b068a094418081e31dca13f40c8818f0da6126c00886a70c0e231218acb4f15ea22dc3328bc4857f2da42598bf483f30c542fb87210c1202843bf87850e6a1ed43d081f881330c7c39285150682118c40084f51ce21cf426e85fb07e2025c04c9253203101b615f8a4100da0afc1ef839487c322dc58043df89ca04cc4f9439580da0afc1ef83e10a2a0b9c1ca83ee87c30afc1ef8a9d04060a9c551439586760e543bc43df857e01b41ef83e100322aa21f7caa7028a2aa21f0c2bf11c10f7e15f83df11c222dc55343df857e080c0368133153a27cc8308e150d350e5631b87ea857f0f7c1ca843b057e01b45598665026627d21efc395079b10ec0048a2a82c713840b14399896e2b6a1cac009057e0e545268a1f0a56140c5214395857e0e54036801900120e641d9cad3146e224c295439980121384282833b0ef218dc515852b15650e561ca813300d90e5600482bf072712dc5198acf0cca27f21c8c6f919d10d562d9867a865b27ec3048a30857f01b49a388fb00da4d1c036813300120afc03684e11186141428d88090f021f841c8832d06aa4b54869439189c2141428d88090f02201c70a800920c227d43048a2a86ab403c4f4433d9402028451b432d95c6182459f42d989ea239215fc06d0a260512155c30706162d7a12ac4e1165d017602e8254832f0aac0cb42a9861e242a141c28311790a9e281888483270cf40c942478672091a152c00901850a8e1e68f288533077481e428d868a21f2139c33911ad096e18b880281730c2405c42558b163e0a0d4c3bb0351091e07c890e841b0d2c434420b87760e62101c009145101b60368009270102c6184927c80db01b421d8203001202c20fec1fd0305080e051806c83fb18fc31d874a83b7418453f419d8012067453e41638a5612fc2fb84c1208902ae5aa8afb0cca2f02040d363177e2f3457c8b530a0a2fb2036c0ab00da058c0ed8081171a2e2c48a83350a0a146c25b881117121d949da88d916da19b45b94081866602045f58be90a0a138c11c82350a3612dc5948b5b101220445f388490eca4d0c8fc93b50bd21a4482c8bac8103140c04081fd0a36138c10141db82c602ac03681db171624545c385030a3620443b288d91d822dca0edc16300da020425b81da840708d45af41db846a2b645ae4163815601b4040816303b6080c59f8b9517261414295420389c2140c59788110eca080c185852b25e62d0a101cb9d04aa0cd49da8b6f096e19b45cc41db89c2080c10682470a36141455a4163810201b405581db148613842818b2f100e20443f4876502c60954295820a84ab2d045ba830723f9076e040806d0156076c25b8ad91561091e4048849097e28aa106c23516c9076e9b381da82cf1e7c0b3420b91b22cea102cb6317de199458241db8666138428181da830f236453940ab80da02049b280ab148601b40c380ab149e13842818b2f10221d9419a8205060e0d4a102c081143d02ae040818700da02ac101c4e1072a08d451b41fd900e08d470a906116c1079e18392f283972b9494a8aea830f49b49b4416f84e60832036ca7f030e4d8c03681cb02de2de20e5c0810a06061c0ceca890a562892036cad9119606740c393630a0601b45bc8bbf177a146c40388091c2a212483090b11782072c5d0406d8a06061c9b181e7165e201c70a8009120601b20f3c19d030e4d8c0408a890396140c597852b10122d444568b4483971c9c28a846309ee137436581b5a02602fa0cec18726c6067437f81b516f625b457a8bc515b22f1c282833b0ef24e7c28d86310c6a20243c0884920be1f1c88c8555037319fc26141b5833a061c9b181cb010206d456c816f82de2f020dac5030dfe14542438ad908c606e41f48af9179a2d4c304877f1c2a1fa40da41cb8a064d8c2438b7912522df456f83e90e42044c56c8b7f165e201c4048e150fd21fcc3c08849045a48cc3e3911901c21a042aa85ed0f3e13120dcc72107d2140c5978807101238543c0884920c22bec08991190f8e48cc82f87f30bea1a040708460836b0cec31b87490862) (ReplayFast.packedGroup 6 0x1f40188a06812b02ac05484490102409c28b82630e4e02fc04a8193224617848059280812b409c05f851704c60c641a787270c7600bc04a8821241613cc80584630d7a0dfc8d9826d090502562ca834f0129064e12985e3032502a605584ab0a3204ec061800b23aa145c39386cb06fa402c05486bd11b910be830842e815702ac12d849313de11840ab4493854204cc9c7442f885e2c0a045c9fb13fe022c4f340ab84b6124c40080810942418442c84e5096e12ac15280c3096a145425380ab10f229ea055c34106320b3c97380ab146a08cc50d40ab90921e0418b873124661a4408780aa894f2b3c2bc9390894312dc56884ab018612d443c8a9a8927124c040449b8af22a3a249c4ab096e12d40618a8f10f22ac223ac38106fe231a15cc27b15c103ee07d8f9a84cf0d3c92988f305721bbc082883f0586210a12dc26704b614f2133c26704b611ae25b8a6084cf096c9dc8267096e08d4519437d88c6471c365927f00961032133d16b0101096e12d823d0486112450f425b84b6099c565837d14bd099e1338a4d09560a9422bc23514690df64c2808084cf02041a8851904cd096e12d845706fa28e222bc25b06fa08d4510844989560a921bec66d02c5096e12d8351056312ac152910c84b7096c22482b1017e28ec11c823514120df451142b181020fcc5bb825b08920c2c37f90ed06a61efc3e087c51c2a21243f682b10956030c53c8457096a21e45b8425b888a096c198830b09c61bfc46c90ed0e3e1efc3e285e90aaa38543f68a4f0a0a49f49ce851b096a189c2c085db0cfe10dc339869d0b8e20c4496849284b7112419884e30dfe020446c83f321da1c7c3df87c51c2a1fb422b88d90956030c3e0808108c22804279825a88c312ac93180c288af155427185050e8e4e7428d867f0d3a20d441182350fb911265288445061647f43df8e1509560a9451c8235169241845a3444595b2058a213c24d066e1d5421344438f024ad221fc2ef1e7d10ee0248382886b16541b1442b8d820afa214d2af0e8910961d98362883714543e74405888210d21f7c113060e039427480a1275a1e0c3d68763049a4b2413243e1887a41ea04cc46301310f7e194816d0c061ae21e6c3250f390ece1a2818505961514989439389da11fa1bec5c905a247647dd916286ab11547d34349829e346a1a1c4e90be60284304904b13610cf619486150ac61d0218ac5b9037648ba17ace3300390b7634b80b885b30c9c06841df8642077a131c343171d095e2ae826283cb034412b81e4814f095c05342c58d6a06720fbc2c503ed0a26126821685071a441544143868e0c9c0a1419d86420d1c1628251210a4a4c14491e323c20a0c2a2819c857f03e445d40ad8ada188a053c0ad014e198443742ab847a2b2a12ac2c3244d07a619993b48313190c0c484752205025617a809503d246847654253a24619342cc84d6843b03e41294217866e1d32102c3210e4e1abc8a286ab0c061e5a101c59505e9079e0f183de83cb1d6c2fc829883bf05643ab419d888a3ee20c7c2cb030a2094419903d11564b3a0b3c75b10660a620a1c1dd028609c4305855f0a92483a0a1c1dd068e0c9c72085d1014e050c1808227019e23020b1c4ab018502f69a389fc810312ac036c00b01850046970870d0c0e17ec2a2400b80da02f486080bd02c64324008808102ce002c19a83311761002e0088aa9010200440b1800905560d4c3e088490f7e38540368505273a1d1c360862700161a441588aa682cf186c05e400b8a2a0d2c27b8e170aa623d4077800b0bf24362040c081002229f20b1d369010302f400c8011155202f4040801102ce0b9c28282030856058a0b3c08100222a8a040c133031e01b447f88f700da02f40b385290102063a0b1d347154d020628283e1086e0044036819d087e058c5358a8d0efe0ce42e383551c2a020433d419d80222a720c7c133017a01b400888ff155214a41f085050a3620243c0816393e6417c52b40bd8022238204cc4f521de05b2040c6270c7a1d24331934080230044040809905cd0206008806d218202f40408163096e090c5644163801223a2069c37d00f617141f140818102002405e85190022145409d814502c612dc069416393ce28ac28182551012212451a84131461034e10285030a560afc58940bd8022026647f806c80230264173801101320f3425b80bd11ce0c1c21d8a6d23fa1f0442484bf116e233205ec4b70876041455880a38dca4c0a04cc0110132028c05e8243159902f60048a368147026400884e101460c1c05e40a389c2141428d88071c2a0d4400483ee81330264008800909c2028c06984b7116e2b42069c5050a3620443b292d103ce23a48fa8a20814700249b384e1017a0eca04cd3b90023004417380110132028c27e8725001214548628db30ad2187c2ef8e9c8157077c67440a381320044270806d014602ac4f78a85080a12ca055d34709c2230c282851b10121e04304938e81471c940048a31144a28dc282851b100e202470a8781031e028c51192ab1455028e92981050326087446840998156004400485250132028c282833d02c62b4a051c52b159612cc4ff409993ce28d451b8505115d004600888fb014604cc45b83cd0876233433289f48023004404c88b7015704cc54581330a0a067204cc0110103)) (q (ReplayFast.packedGroup 6 0x28e051808b13d100360069347011614f2051c133001b0204045800d036e028c28280bd060a4b443e087c50f0221243f690e301522ba4271851b096a10dc15c40a98116003405180bd25a21f043c090e3036e00c43df8e15032a02049dd80a8814706dc045800d006212ac5bf8b9715d6139446d8b77096e04140518b9a836f0ac4040808b096e292c25a8067147d02f60458a3c815b423c9568360811709b4006808b015a01f405e80810a0a12a40db84ab0a36030c25a843704f6418442c87811092438c46a81bf13fd09ee4fa849b156506de40388091c2a1e0483090e313e902f609980ad815a09b400684a9017a216443087810eca438c96889ee817b0cec83081b711b627d2056c08b010209b4282800d015a12ac15280bd04f6146c25b84b5086e0b64830885910c221243b292d1151206fc53d42d99562019c547427b89c6115c54440bd85b2022a056c807102238543b2906125a229fa045c325015a09b419d800d006212ac13d84b7054a187442c87811092438c05e808a864b04cc056c0ad04da0cec0068031064a09ec871924d0c3902b6018808104da0cec006827b0c3a217c43087ed0eca4b4454280ad096e138c2558a871512030c19580ea864b27bc11e89fa84f718dc092426d84f609b4018808114020c4625580c30af21a1a136c13304f60034188803101022a2c199826d062b2b4425a806715350c4613d872d095608c60188231054a28da16ccad5010109ee13d82d9006200345698a01095201f48718acd0f0220247078ab485b304cc13dc00d05b212a413d42d980620204569832b0956030c07588c284f700c4500835f151506fe188827a806306fc018914b001900c6005803083ab29dc5da8a6a815b383c53f4031837e297c0ea8031062a0c9c16c80810166077481380bf0d1602b2018c031037e090c5104031806206fc5294315837e00320c1c34f0a2e1c9c36e818320160fac7b485971e410926124844a837f11140df42e7819e0fd20dfc0310a3204ec93682e7096e058c18a851701021c9c231900b07da06fa18ac031150d0b9e25b8ace837f144c393900b037e133473f80df0d221db20ead3690063145c0a2844903aa00c425b8a33159e2b241538ab0843b1b0410e429193f64aec56441d5826600c403e938f22960034089830f0956030c1528ec121c61d8c25b8a75049a292c5678a33066e1c840ea4275a0161c5c1f5883880cf171c228836106ee131c1ee8067111a3b0c46492bc84df452c8ba85ab0b7602fc31d90270b2a0b4c930871b0e3a15c42d241198232409a136d3b51c3a42c2131c5070809079619381e484bf4eec268425b8a620eca12bc66b0865050619b814084a70e24738422d8a1608b2019c03304ad092621b842d05cd08c655a8acd054e2b4a111c2ef024d08662fe80be832728940c98a8883b72bc49a38aec8397049431b8629149106de0ed8a3c832f425c4234195885e072c5714193950a0a9c53f4149894a05247fe418d8bde26c20b5c32521f103ae27a841a80db237c914404d8d7a09bc2e9400b8956030c0c9825f001a01b418c800b24260654017804d02523e6c0c685f8809b13cc28a834b24b605ac081808524e60bfc0f1900b113a03cc1c08e730d7a1aa413f8549009a08ac2048eab0cf501b603680c30326097c0068197036e033406780eb08960654042825f001a33ec0948f9b1b1617e40798786837f118c279879b07d611d20dbc51503260c6412f800d069605ac025900b07da063444e419784be003428c8197019a033c22e80eba4fe0634075419783260c6412f800d0a3211740b5c4630696496c07e81030a2a05ac93b818d106e3b94354836304620922075c0eb0041065618c87708327097c00685190186002c0b9813a831b118c944417386961f448ea85f9250a22720b5d27f04ea49da04dc319013502d61218a2a815712dc585409b859a492a006c00d013628e4150853c815312dc573409b801a096c51e4095831a05ca030c5152015003604a846b001a025412d8a53006300640b1400d801a0254235400d8892025412d8a5300c2025400680310136096c529920b05de02a438d9207230e058a054cf1501521c7496680aa8153193c05481b70a32112c22e8dc91c06086448d8d4081571c6c38e83e321b60e741c840a98a3211741df8a548137003428c85cd08964f3a018c09500610036224800c80fb38e4040400d801a058a030c2d30063281c1198a20801b096c04a8a5306821454005801700c2001c96f800d0262494c1698357032a281c05a8f3504ba01f401880850b8e11441e9890080fb009c806816a80c3096c04a8a5300fa04a403082d3032e497c0b48a07083a171c38785b10522128a03ec51504b602545298341026201f41698223032a05a450380b5006310742e38fff0cde06fc52a400da5be494c002825b012a294c01885c9013601ec01e800d062a498204dc5c9000a105c0e78f151e1639dc3d38e6114a900c612d809514a60d040ca8a0700623f2c04285c706cd00c6018903b19c90186005851504b60254529834101364b9c2e4806105de461c054865f00fd026e92f8169140e2194018407d8016096c04a8a53068222741f685150262040c929807d25ce0bc404d80a90cbe3d8a054c5c9082e073c86192431d0d01f628a81310206494c04a819b02d2) (ReplayFast.packedGroup 6 0x65417981850046017403d85f908b6036437b407b830a4c440188043004601740ca805b064e0c6c17982990d8e03342fc8661087e01ec067815d011603640978775027501ee9888031008606540c2802300ba0a640668661087e16541779155038e07041048ea11d1e15ac055839680bb056c03d80ce80b70a640c282cb0b9a1f7c419402380624c4402182990046016c2c684c91066173a02dc03100864c440ca80230532061402d8201031623e202dc03104123a6c0ae8043262206540118327063607747188299068a016c91f807e80b706140e782cb027603342fc8661087e3c4c04580d917b5008e0478299262200c402181eb02b608240c28ea10ac2073401d856b0a9615a42ee891f0046408c0cf8211052604a402e80d5023636b4767878b0ca2370c0be8fdf00b635fa08dcf5f1f0e1f2c328811b1dee367a08dc0ff1b363c7c6b440ff9ab637d47f38dae81ab0d94767878b0f2219443e980d507420edc1ba83f71a5d035606a8de11afe3c7c6de40d587563d046e0405d9b623b3c3c5865100ba03fc7a080d51b7d03fe6c38ded1e3e371206acf41074a371a02ecf5f1b0236fc02e8dde819f06dc104408f80861162045c59508da03fc31186f2808700c40ee9311053206141a285af229a18f4021854902c6096413888eb06361b1c0b18129027604bc21f84ed0d11010e305932a8063010c0f2816700861d6c14c808f0cc206141a282550086084c04580c3026a00240058ac700622972045c0430532033c175404385324c44021831b064207fc0c29355039a0724045811b0596168c181809d037e0354890878910a6076c2098a5725762a920edc29114bd035606a87810f8200545698acf09623b0406141bf93fe27f400489eb05e61b1c34b81bf03b62c3428884ed09ba12c423180c283b717bc4f941bf86061cbc426875f0e1212c436080c3020a10fa08dc9ef0596002c77e8041008a0bcc363811b037e120472886be837f143c31184ed251d046e77e8041008a0b2c9aa809d0c4e03042e290231c9e11640df8ec1018644843bf87e9023623b40728ba304c62e9208dc4b11771022e02181ff030a0a649aa81cd0b7e4c4431e8345229a16bc02181ff06420c6c1818299011e02740c284251dfa447c0228041039a19bc2e590230116046c0df8a8703b64aec5cf41db91da148c0728ba308722e820dfcba708022eea08dc11b15e5022e04589f10237148c4f9843913e9022e0458a6501ca06fc726811a837f03944768be11c6e2f8a045c08b01aa1e0446940d5a57e298a045c33501a9010e14c808f03ba06fc0458207008602da045c60b011506fe9888299030a0774047884126123bf488f84ff02b606de7508561039906560ee93291c81064e2b08ea082c71ca4395836282af00048134149847608e454240eb81d603be1a6902481d7183485b40af85da3f42056c1f103e607d468a40ab869a23cc3778224815300245418a2f046a291a03ec00900fa2b12040c2ab149901f638f8a708063245c561400d80122b12005ca830013002c0048031001a020425580c30af212d452a4031801a298c0549347001a11aa004c00d001227aa006c0ad00fa02ac0188081015e13942828009001a12ac06180eb21c603943c0878923a6202442986910a36446421b85e909e6118c3ed86790c7a238a075c4e521c61e0440482490a3502be25584b521c6030c54c878308c649dc3d68691055243a453b40ad80fa02ac0188081015e002400684ab096a0a9406189f108c6279c1bb92770d621a844fa82a713f611441b080ad0a92434494f84a523d102be004800d095612d415280c315fe2b741bb927f24ee037c34886b10d422c1c0578b1108a2152486881490cc502be1868463048643a40ed824d10aa4aaa018c07d010203ac0ab8031062102ae03e80ab010212dc25584a7018502ae004938e80fb02a49a380a902c601f405584ab0102030c87184b70f061eb49c88a75050649da055c009032612ac152808101560e6418684b7096a2bf4577824d01de1ea40574193806224ba0b1c0a9063e1c94255808109f2030c2a18463020a145426e8f2b07d61bc43fd415780622b4a077c3390a0a38548278747161e18a458240eb801200c450040a9a6d20026004800b010202a425b84b514c2019c52a40a98012002c05480eb144102a6004800b14be090c05440eb8012002c52f80eb0152020400685ad14c62964271868e81d70024005803114c90026040800d015202d4077850525a21efc3e08e151092422c360800909c647e4255869101864c0c2318103084620aa004c081001203ac25b8acf00ce12d454c40ef801200c404084b7062903ae0408ad5001302a40b180ef01d6002496887c50fda1f044248505066a020456584e321da47e428d85e90d2210dc8de844a801302a496887bf1c2a4a5400440b5819a4a12004c009016903be0b18487046203ae0b18081001a1c9440a834b0a2a402c1f68db3113a103c17340bd848628da054c133015102be93f933124ed02a605484b7010212d4543806714f502a6054872d09560a940c940a3868a13ec0c280a3265a02bc0778222815312ac0408a8901860cac075815681470b2c41985a72175022e0ee834504e215240ee834504e239540c883950abe081a006c0a3096a12ac0068081011629340618579147d)))) (q (q (q (ReplayFast.packedGroup 6 0x20c06980cf015604b40a8917500ba07fc4259086832f4a54045412d819e020c06980ad0156068402e808b0ffe211c70a92951c8a002c36082412596023a056c0830156033c0ad80ad01aa063c069808b025a01740cb8199a68e0032096c0d301160d0c08d8019025a030c05f800d09d6066419b81510bfa2c84257808f119e010a0ccc0d301160d0c08d812d001a13ac28b83cb0d82006415f80c2831f020c0c780ce829b0cbc198814c831f034c121800a831b414c061414d971e002a056c2a10275020e09d80ab01061b0405682c9029a06342e4871a831b035416480cf011e06349a5800c831b039495a87830f5a429c3488716829b0b241a0852906323a8c7fd92e700de066435a9242815b0d045c780cf0106056c055865503e213ac36080d5015a2c8404740ad85a617240fb87148107033c112805d03fe1954055818d02a214a406a808303e2056c2758339049a2c8404782d308860532041c52901aa039406781130592063c9a5808f001a053c04184eb254e35246d282e905ca20bc37186d903f202b4252811a831b0d04067822500ba07fc055833b0446006c5c7800d01aa4ad43bf8e15031a1d22111c223019d08968a5813b02a209bc111c233011d081e830808a831b18dc045417d89ce06343de8bb4825f13ac09741718a2e1c9c20684dd0d7a1aa41f584b106c6030c37688b8829b21643d88e3c8063077419f831b029a081c3ab817d04ae4c24420927326aa00c418088ef02e1084e0f8800d042604ea100c00b00ba00241004213801649b40ad8331042643240044213a4da01740ff8223211601ec43091f50eca084a111d08b10c212c43b280c310fe084e9da80d48403061c0ffc50b011507de34881f483e3003440081f083eb398c15441f181a638e418f815b023604cc06a80ab049a039418784e925b24eca09fc265027e04420d7c345058e06bc1778358835f04a4163915483433b048ba80c302d312c403d4083833e07ac84f903b207e3c6c0b481af03ea344202bc0830342015a0d7cdd7035e06cc6d1803d19cd079608d80a10155076e36480498a6601249e141cfa576186c03d4115860e04541a941c98016054411c808e838713ac050812e837f08bc1e183c1075233c20bdc43d1b6d05b6278833c825f17bc58c841281d71054278846306b900d6278846302da026401a879a81b7143c17b81dd03c221c481240d98d86061a069c12f01b62b2c09b8a8501b20ca487c8ac901d6034c566833506a61efc70a9073018605ec53986c5030e142c55740eb825e04dc542830901d503660698acd025e036c5658137150a0cd406c813513f605ec0618509103a2b2435692e121f20bbc0df81c30e921b0438b82cb0931070e0698acd0c4e072c09780db1596036409a89fb026e2a140698acd02f6030c40e8ac921f20bc41a3909b093106fe09780db159604d451888590f020cb411f82351546285c52492e50c02096c16582ba830f0cd48f6417b825e04d44fd8137150a034c566810506b61b0455780150a164dfa06cca31025e036c5658137150a0c1c0698acd0a2229cc06c817b01862abc28581870e6e2b220c3c4630d5a054c8a4853282f704bc06d8acb01b214440dd84af152903665398a31025e04dc5428aa3026a27ec0698acd06721c8c06d8acb10020fbc52f40d3825e036c56584f10e4a14440a28577069e1d3c3a8814b079a04d42ca910d09321914478839b1e9e14cc240847b099a046406c868901ea184c069845881b704bc07581870f82036c2218a5e81b7061c3e088490f02036c51881c913f613ac32c40db830e1f040e18ac9025e0c8406d8a73026a07dc4fd40db825e036c075c13513f5036e0df8a8506620c840c387c110921e043df8e1503862b240978511022e44842f4809d04120594276817b0186414c566834f01d61d3c3a886db01b5072609a812e830f070c56481bf150a04bc0e48acd0f2a061a0e4c1bf0a022a120e1c1bf150a04bc37f813513f6076c0e18a730962030c13381ed11a62b320e1c12f037e2a1409a89fb01961f040f681c18962030a0dfc137025d01c67fc8ecb1d6201c4774918a812b0b0c1288347064206748f191e10d46151404a86e8832f065c3ff41bb889e054a0dbc13513cd064e17e8027050d062e0ad80d51e0a01720bfc12f001a17bc08d417d863647c20b3c00d0b5202aa0aac5ef0b5101461d88029034601442ae8edd06da1da43b38e990ca205547ef84271e8101960dd806480130024443415d8012229a0adc00914e105460048a46825f0024560411b80122a8207fc009097503560048a5c819f002451740ab801227e2047c0091429022e0048aac80f70024561405d80122b1a02dc00917a1010e0048a92806b0b7c2ef8558806306bc0d68c02804707ac0cf818505324c440188043032a008c1cf805d00f6023c067805b041207341eb83d101aa3a842a5891f1d1e15a42ee82ef04220a4c05580c3006a022c07f84b102fd03fe2468d711ebe359a045c4b102fe35340858d72806b022c01a80ff1bc100d677b87cb091a351424680351b05022e6a7810b1ae9016e011808f05324c440c28031008601740ca805b02ba035421f808b0bf103560668660819f4c440c280310086008c0ca805b05de0d1426481930412070c78782b702a20414714408f85324c4436380310086) (ReplayFast.packedGroup 6 0x2a640898721003e295410f920514d2092c19888d90f7e1f043da8781109244849198bb5223200b404685eb2572029200fc0151536010c3ea92bb06622a5c3ca8a68802b005400f8335008603045138a8f0a161d1470a869b015903060218a8f026a007c5138015046a28fc28588890d8227c406c87d914d22954146823f1419005600a8a98812b07b4061405b8586074200fc01500862a6400f87d90159007e00f80151532010c071828513e1007e52a801515320c2c02180c30a1201b454b80ad002a2a64025888901b229a410f8095147e08e45064015808604d419a89f1019a03048878015003e1efc366805a8183010c0609065152903368a089f10086387c0088453152e161440e80c2818309145068335019a038c4f880150f7e385483a80c113e2450419a80150f7e385483a87c110921e045ec9121246644643e3809d01be17a434891670fb22eaa066c043015a033454c8335151a17bc08b40cd8086033454b80e114d2038c4f8830925062a3a071c1350085038602180cd1cba02b454b8185068a0cd440e801501861efc0828e1504aa41d45d5864b179d036619a830b0faa045c05c8739030e04b493e405b80b638544f884bd09d62f5406c8bd7019a422c5e986c10d861b14061827914d103664f884eb17aa137c4008ba90296443c45a40cda102004470f40c184862d62056c13513e102ae168937480231cb432a8011042604dc06080ad0e5a1954008821320ca105427880ab05aa172435688b31f461cf478c80cd01d6097c386904108ca119c2c980d9090240a407a803b0399036678a933e819b1cb432a8011042613c41aa40c18e5a19540088135042502b605686ad25c219c438e40ad8e5a1954008875d042502ae39686550156084c9a590c9027502ae2a6875c813736cc9e28fa30275020e4548f1680df18e422c406d8a120362026c55b070500c6037927105663ab4850402f8ade201423783eb0705006e09980168033081c02e401782760d0401780171cea033a00bc0ab0036006403d80172576035200bc1eb005e005c0068e3903ca02ec692402f8036035400b8655003201ec0558357257600341098e39058e023c97b80cf01764d340f283488037005c1a0801900f6006c017851722963ae404d81510c76023c11980cf0062051c0e0403d9f1201b2018c60b02ca1af482d402f80360c641a0802f00620944160828b1f6a04049338ee50326079c07d86a900420d8c0af803d0322023c672858f1d4500c6017925d0156005c32a821300ba006403d81ff02b6414442c8849223217a418b84eb0e621a444308339005e1c8c00d8319022600c4147905b0496033c0f787ba80630b3405591190bd20c5c27587310d22006c1a0802704ee02b40f180cf1f9a12fc08d912f250d00be02e83410032054419d820710b621743d987a3005e0b04166815b0012023c0ba844d20d647ec07b82e90186496c060808b0c6e086a017c151003201ec02e820710b61ecc42c88490f02218419d8723063202ac089803109d60c5c919906d0e62038c070824b04a21a5434987bb02b600240eb81d90281006e18c80ab01be006c02e802f2426054410388590f0248cc018c801001900be00d805d03fe037c00b8655003202ac160815b0012084c19c93d28037005c8a5809b204e023c92c827d1efe015c079919a802f005c28b8145003602ac00b80d306820034041802f0bd2479404e872724b20b347168031011d00be06680ab002e006c006802f01be020c18c872701a60d0405f864724b20b34047804d20b600c2026c6a90099033605580170036003401780df01060c6439380d3015a033c2f8866523ca046c04e920b059a09fc05f8fcd0eb24a1a056d20504d64972041c0d302a2020c05681590476023a056c31923ce0c641a091e32329020e0a88237019d00be00680ab003201ec0b3817f0962030c2bc84b90085006e055801900f6035400d92bb0019006e1fc80178036056c069801900f602ac01780d5002e054425880c30a2a494c0e78463035e0334006808f0e4a0c7c27a84dd1ce2177c1f886190063090406740178156006400d815b005e0354069807b00ba18ac10880e50682193c6b284b10186494c00b92df01e9006e02e81ff01a6006403d80ab0d8a0ce43a2885910ba1e043d588490ec205a406184b90086006c34882a90f8e035435d800c8037118c04586290a2a07fc93b811b09d2104c1f4843d001a10c427a838508fe09cc06f82e10239006609d8031015a020c055818f01aa006402e81ff0a520544167834101a6056c0cc80c30a2a022c0d0800d2282006c08d845b011e066c0bd41a18a520544167831b09d60c5c8438e4710b2046c424906d0e620bf43488274833314a40a8862b059e49e442c934723ba003200cc52902a20b3c1a0815b0a2e081400c8667102e0f2c00680c3011e1b0407c8175089a35bc3d88f890f02485c0879232831f020c01880ad02b602ac069819901ca093427592b5254e1dfc70a87af031e030c07c90430342091c14e805d0346199c04741a18d821b44813805c831f006404592ab00b900c6056815b010602ac32a821309d604ec1a08b8f117e0354047824d256a4a9c3bf80310f5e054483582890d8203dc07c9303018504b633f85db0d9e149a056c13b083e020e0568083001a4d2c0c74083815a)) (q (ReplayFast.packedGroup 6 0x4a67fc866f0455049e67680ad19e9049667f80eb19d9048e65d80ad1979046e67f80cf19e9045609a8002807f00fc1c1852d1f2900b6091802c8223220c14a848482071f040f681b6820304dc00140ff810a33d207ec685086903ee1018750811313b4044402f8a1a00bc83740f79416052451e4079873e01e207ac39f1f0d03ce1cf80fe81db0e7c1c64015877a0052075c3bb002903a6220801481cf12e400a40e387720052070c3c300290356257801481a30ec400a40cf875e0052066c3ad002903061d48014816b0e9c00a40b3874a0052056c3a3002902ae1d0801481530f1c00a40a7878a0052051c3c10029006e748801a812743240754071879e01c2048c53f04b5023e0b186e8811b159421d402f89da14341ad84632786166c23e8e93000a00ba045c3b5002901ae795846300d501f636b846880cf019c069407b942218a450e4077800613b4290859f00e621aa033c1cb024a18b4527405d84fa40a2021c3bf07ce0052013c447002900860138e9b080e402a00dce791efa089a00cc3870029005e03b801480170f940df801480131e9c00a4003802e000c04880090016030a004c01915b20022005c00923b6002a006c76b1769002e00b8133002e000c00c86b501e21b2c0ad80f9029a0024010800d0646002c1858353069e1efc3d7829b04963c3414782d101da472a00cc07b0382006c010800d0006006402180170bd2002c0ad833106160d4c3e0884909ee1b2c03d800908c61e6c049805d02360fc425f85e5019e0ff407381c880bb1b2c27b84630f36024c07891d502e1006600d800b02b60cc4010800d0616005c00183530f82212403d934309ce046c8b580cf046a0544001801709620062021c0d3001a000c00b85f102fe45ac067400980360024067805d00420034005830b03fe056c19c8003002e02a40c381150da2046c00cc1730185002602e800901a60084006800b02b62364001801701ce05443df8e150031002600580090042003400588d902b50086400800280131efc70a81968007005c00480e9000601740ff802122ae006c00580d5060a022c93e86270c6e05440ee820c8013006c005800300ba0cd4004802101aa0c141a987bf1c2a010c006860f00cd010e00d800b01aa005c182800300ba0cd427b802106a61f0442481ff24fa46ec08d84e7260a47e406986911c2e030c0c58143011618dc0a840038012005c01083270036002c06a90f90a2e0034021815103d21efc3e087af1092000c8dd811b260a034c0fe909d0186409c10e815a8007006c00580d5002e0084193834f0a2e010c0a881e90f861df43e088490f561efc00490f9001a1c9c03e811b260a034c0fe909d0b56030c298800280fb054400b8327069e43e400681830186409c39386d50dbe000e06f87af0036002c1998721002e0c9c0f580d5060a05740ad902d049a16f407c8301042e099434c82970222074c09f817900520984001878a8087005c01083270a2e002487c800d0e4e455c27b801b001603440c482190116034c021918b00fa03a409185f9011a1754110840b22f1023600b8327032901f600b83272376049c08d809d02f9010e19380d10a2e1c9c27b86d50dbe088481684dd237606d40934009802e00848ab83270012003402184e7023646ec074807d0e4e0d3c28b808d02a207742fc82e2811b008403d8009001a005c02184e7023646ec06f801b001602cc06a8697060a07a43e087ab109209a498f8ed280fb005c0108009001a010c273811b237603a400d800b097a01ec8ab80d5060a0174100806d24fa030c0458515020a18dc4378150808701ec004801709ee003406a86970036002c8fc88530eca005c010832725a226e403e81e900ba037c0a88517024e029c06840098036005c00580d5060a022c047815b00860174862800903fe1a44046408f80f6023c06981c10036002c06a83051d8238fc02e408f802e49140104067832e034a010c01b0016035418280ad00ba0cd41a987c1109200840618509030e1b04036807b031602ac06780670146046c25f800d0022034c09482411d12023a051c017019e006c00580a3047e023a033c01b0016035400b8305015a017401080c30a12061c360806d00f6062c19a80ab019e2e440478243029e034c008800d022a046c8248067002a021403b8cd68043006c00580ad00ba033c06a830500421cb40ff8515030e1b041218213020a3caa010c00d0036002c056805d066a02ac067801708c6030408a811b020603f405a802108460e0473f40c18036002c056805d066a035418283530f7e3854045850b21161b0498140ad8156033c00d800b0486452c06940ab803602a2021d26d002d005600a804314f50296802840c811b0ce42144083820a17049294043826e010a016d3092635007e2318f7a802b005400f8e5c802b010c0568015152e007c1a88309147e0ccc0418a9905ba08d452a8a27005a4dd2041c01f147e010c0699065046a289a00ac015152a007c1a885ab010602ac3594083808600543ca8a690106038c54a801f15b2030c07c90270d8200444f88e1b15322a3452a84e71175020e0218015003e02340418b82811b22a40214015802a2a6a016c05b02b21044534401f802a2a6c021889b003e07ac70f401f84220054021834b144e2a6c09a87271136034c06289f11c4a) (ReplayFast.packedGroup 6 0x3a2c66f8179090e04cc01084dd10ee125c0748ccc82f3030c81c848f199900ce3838c050b463a6c66a8e8b10ee00cc664816102660512074c70101d105de0b8817581aa030a028cd6d1b1235e46678c51189e01446ca40c1818203840688df2818333d40608cfa81d319fc0744173847a28120a1c161009602262318133025e13740a18383087600140444171826604bc422416d81d637da0b4c0cf1bcd059e1148b168027439c0094089825e0224003889482cb0064069843d14fd007e099801e82bf118c0ad415d83f60604981401f825e007a04ac13308dd000e04a800280a7014c00140898112000a0adcf9d000500be017800282b30e4c001415389aa000a024c04900050136026800282a3076c001414f9f02000a049c093000500d601a8002829b06ec00140db81b6000a0a5c153000503be0778002829307b40014147a16e000a0a0c719000504e62998002826f4f0c00141359e32000a099c50d000504be2768002824f143c00141258a22000a08bc4530005041e227800281ff148400140c78a3e000a062c51d000502e62788002816713bc00140a58b0a000a050c0a11996333a050c10f021a351a004c3e30011027e2eb80270b9d0256194907f1ce216743428468811708f44f44015824a02a400a8de680db175c0138e5280b30c5c852884f105a1f8c42387e91c2a17bc39084e902260fa421e86290a1604bc722822d20c2225c83d87f30cd210c404f80b309220164063877701d900660018137026a29f44f9801914d601b455480a101a6041c5538403014901b6001813700da29f419a801914d604d44f98309012a295c46d88b5097a061c36082790186245c552808b0d6e02940694095900201b6001813714fa04d44f98aa709d61f6419a83091122000c08b880b0172155406f86912786030c28488a500da061c2ed858103710066001813513e604dc53e889100322aa40628aa711b203643e08509012903160628a57000604dc53e8019155204d44f9830902d62a949418a9c818b000c09b8a7d00322aa409a89f3018a2a9c198830900063c1446d80c3097a061c04986c51549031600c8aa900061f6407f4019869e000c09381331452031455380cb0f8207b400c80c282670284081412781fe000a052c2431451028600180a1026e29f2050c003024e29ac09a89f306120294061803501422a9a093cec1014a030a00cc01914d60cc407c84eb0e5a22443ea80cb0e3e045c9d58a570f7e1f0434885e90aaa027481387af0f021b0414d829d2466093c06f80a501a6149425885eb22ce130c0bb8a0e814b000c287887301a9006624380030a1e1e5455292bb14ae041c4398a9d023200646e980a50586283a083c0030f2a2a9495d8a570e4e034c1218a29043e08f452041038486034a07fc13513e502960cf801701fd02860f692b08123040451280910186000c0508a3526ce029451b833502060d4a052c0031d82288c08191fc8143040404880c3022a28944008a21000616140a089e701ca00d451b83350c96202c51484bd08a649f40698629145502462588a3281174194008911480c72a9c4ff80a11469014e031805280ff0244011407981ee0914069405389da01fc42281068083069c029901f0aad00e601481ad00f1009e01c808b004e375201cc041011613242df80d3014a196c6ed8e4f00723daa020c1270b7e034c052852d0b8a3e542e185650082215c32d8dfb015a37aa020c003026e15842b185c50b7e11642b2910d114600e609385c500723b342df800300823e440018563011615942e192cf0a664692093c5c5024e3a2c2b28110824f16fc296808b0b8617143fb4111824e034400a8de2814b022c2b08dd88117022c05281c70ac2171405a40e98b12044205ac0151a05022e05a80a50116071c2b3854b033e335c01b86210f221f4c0748374816b02942e28014814b15942b08de90b8616fc2b085650ace022c0528ff90b8a36b40f981bd01a6196c6f580e71ed602d451940a5814a071c2b28ced1bc6171406840a58b8a00540e385670ac2152c0cf813319a633cc01b80a48267171405640e98b7e17141c540a5853e1e443e98375014a000a045c1c70aca171404540cd9eba418a05ac13310d902ae5438a4b047a034a052c3f3037a071c01385670ac216fc2e285c3033e11646d880a503d61324899878b0ca205b405a80ab1ed621b4011831b06420b5a05ac52d1d263ffc0078f59261d02ae0558cef19b63f9467c40ab816a03342ab8dc4814b0fcc22c85650ac2158c0528fa307e61492052c0a50a663832052cdef016a33da020c31301de3daa013c5bf01a617140748027153a17140a380e9086e15942b085630b86132c21080a514fe03a4558830b000603a42998b2b1c1a030c020806d0156466455a40a58b8a170c07485610aca10dc0018ab106de0fb421084cb05f6051c0258563027227d495d8a59059a243405241478006171407485610ac63e8c559404f809e01e20a2c43b08e2050e2968143001e3a4a071c36900d5033605a80e31be102ae0a280ab019a33b20a2ccf501c6378a0a1c52f06fe0fc207dc0fb0e9d0506184830713cd022e0458de501c233b2045c08b002a33ea09dc11b01a204ea09fc40708e104ee67a80a91bed024616582990122061441992f50fbe16e4409413385da3d92096c4550005))) (q (q (ReplayFast.packedGroup 6 0x1e003802880433dbc0148007016a05d401385b902c63dbc3888139026600a40108136805b005407d800480570fa41ff400582ee0014014c0c1005a00a46ff80e119fd00a605480a319f5001600280150096009406a810d0186046c099804d1e550016002838503f605d2002c025005600a40028e968053001c0148111005e042409984cf0e1e3caa014c025005200ae0868cf480533ce4203804b00c23832012cc5300e6362c0038025020e00a46c7802b1b1216440178e0d026601f4805402b80e6362c012810700560344667402b8052363c0398d8b004a010c035402980e6362c012810701d6033c0548d851b120a8c667402580e6362c0158d8f0066009466783d707a236146c485510afa00a46b6803700763654383820b01d206942458d7d1af21f5c6cb403b80e6362c0198025199e0f5c6c280291ada00dc0158d8f07a236242be85510076351c1b98e6f1afa206c01f8ec701d20694243848b1af211dc6cb403f804a333c0158d8f00e6362c01983d71b0a35f41b987cb1da20f446c4857d09621c140768d9700be1f5c6bc403b804a333c01d80291ada00cc0398d8b07a236241eb8d850056363c6be80651af2017c0d44029804a333c0148d95010e35f2014c025199e00cc0398d8b07ae1a4424080731b160094667803307ae1a44097847b1afa045402e402580ea02840158d8f00e6362c03a80251b120154004803308f2365401f8d6d005206c4407901d103d00fe0158d8f00e6362c03a8025001211e46ca8d890ae600fc407819f008e35f201fc02b1b1e01cc6c58075004a00242b98d8918a620643288d7d0f9235e40628557225a11c46c986c71a7500ce0158d8f01d6033c0548d851b1200fc667402b80e6362c003802b07b61162015c0731b16001c22c80331b26012466780731b160f546c2802b099e06f40208d78809301cc6c5800708b200cc6c98ccf07aa361401580a1099e400c6b680c5035a034c020807b1af2150485a815705b500ce66780731b160f546c2802b079e362402a80a1099e400c6b681ad1dba00cc0278d971b2206f40248050809f333c0398d8b099e02848018d6d035a013c1e78d8900aa015c7d48050809f01cc6c583d51b0a00ac00390d51086365469d8f450f9a013a039c43701c5010e0e38d7c805b02947064025999e043c6a38ccf015202246cb859b07923614083802d1a26009462984cf018a031c0d980431af215fc1058d950d0a01cc23984dc80e7218c6c883fb0031010e0448d9707923614083802518a639e40398ec51eba35b40428097206e34ec3c6804e805b010c0468d791cf2333c0548107079202246cb8495005a031c23d40438b46010c6678d8b014e06cc03b8d7906ee15fc66780a71e4e11e469d8d950e0e153c90488190ca21eda046cccf0152333c0d5857f020e0f246c2802b04163654016c4cf050200b2044c3cf1b1e0f246c2855107a2333c015857b0e0a06cc904881b1cde03d2042c0071d66431c6c98d910cae034a024c5dd009101e6233815a80e3041c059809480d7041c0424069833e01e2024c56901f900be2c8809e802f001c0714011824a054a007c459000f04b408b800f00ea005c00c80490ce2001c01780110b9201a450d8e9b1fee17dc3bd402f80e2045c0968049105202fc00780170096049407380d51432030c2da802700d60544057802e80e3045c0968049105202fc0078017024a023403480e701aa286406185b500d604e404192ea80d3045c0968049105202fc08080c7022a003c00b80750022172450d8a0b13ca28743ec8a071212042a024c12d001e01d400a812d022e003c0258075011204ea007c115025a003c034813b025a03540618069001e01c40888125022e04b474d8f390aca050483780490566163c799870b057901c608b812d105202fc06a80c301ce01a400781250b9216d403880bb222a048c79c814120de02bc0244071825a01c47fb8110815f04149754071822e04b433882091d360442034c12d02ed003e096800f02e23b82007c12d1d16040408b800f1d360ab404481cd05f20bfc034876f02cd003e0638101024a045c09681290ce201c40938e971ffe3fe47068591001e21040989253015e0be40358f5d07e214fc37a85c9162d04a60968014824f04b474581288017010c0a1800a82170054084ce0d022103ee7ff811080af015c6c88ccf006635b2079c30b063903a607987f901e902b6056816d1bc502b6056816881c704940a740cd822a27aa05ac13301c5025609980fe8073049c07d403380520a7c3c68038800f001c68180d11bf1008609f808c800f02d40668007012a00847458de901d2372c0d38e8b1b9602cc0708dfd080e00cc70581092072030c2478d8c8213162409984dd092e363414a88830f321ff408487031ac211e470340e99bd2033400380951c1a018420380a480fb04cc03e83eb09a60dc41b140cd800e02546f480898112058204acca118f615944064021800e33ac67e85650b22008489b8382804302cc6028e0d0266018420380fe800f02a46758c05014633dc0108d0108f2332400380b3080e00cc70581790266137424b810b1999001e2b78383000e00140b082af012900860518cf7180a0084705804d838a00cc2cd9063028a3a4c002804c806702cc20380cc8043028c67b8c050b4619fc01980b3080e) (ReplayFast.packedGroup 6 0x454004400b823e002a004c017020200040048a3d13de002c56c80c322ea0034529834f017e409c2ca80db1e92055c33b91c4801b00045338337000a0064274842b204d002600b8125000a04040008a8913de002c56c834d028e03bc31981dd06e2003404e819500360c84097814f0432003c1bc802f0011003600b8ad9018604040008a7f0a0e001400c83e902ca0c5c06985ef0e4213a408989b10fea1f9c22f87890242086406f8158801704040008a25022a27bc003c0170002001400c80d300070d0c53f4001824a005c00280d306a2000405c8003029605ac97090c90d5a024c35b83d9000e0914121910d140628dc03785cd004200bc08c8008800f005c00280030002432400386b70032034c19a864b2729001e00b800100061adc0b580050032034c4f58a2106862962001c0170006002c530800106a21c9406982430122001c53a821f0155001e001800b14c204544fe8005003213a400086bb000e2b44065880b0f7e037c70a81370319002e001800715a20cd40028019022a192c4fe4007802e0004069811f009d000600b80d3000a00640008bb510a61d9442787e309ce17bc001800b000e090c06591e50b52091411e809d01be0034708804d1431003600b80050032034c35a848106d60f84515819d0021002e00580cd002e034c002801900022ed442987650486032c122823d1442294450380231471002e00b80d3000a00640008bb510a21d8c95a80068003012400b8003159e000453b917515a60cd4002801901a6192c1218a63058a28d2000c003159e001400c8293066204543a989ff09d21b3432580cb00c6298c3df87c10d6a38543c0811d01be04dc44580c31436414c07c8ad3204e009400080310079001e08a801701a6001400c89ff176a214c3b2800313fa1d4c8fe8245047a27b44f289e900fe4e52001c1c1024a0014231800300161274378800d024a000c23180050016127437880068017005c1c7859102e2002a001c0030026001e00b800701a6001453b81d5109e1f8c00c84e70bde007c37f835114da0f841b5815f027204f46ec4013824a005c0028003003e118c0978ec1002a004c26e872b195a19240138cb28027005c37f835101a6136c009801d00ce013c9888826804f005c32d80d2803b005c00280d3003238242f78ab315a60c7408a87528027005c0094015824a005c002801901a631dc6ec84dd0bde2acc56986291bb6004e2f08648800704bc0068105002e049406986ff0006013a006c017000e034c08a803513da29e41848e3f14d9001e00286ff00320a4c19884b10186004c003800d002a045400e80290dea1674705928b0d8a009c3258a648053049437f82930962030c003800d002a001423180e7003a00a405c88670e4a13741948537071e4c9c24e81250e4a04ac4009358805304942318f2b24a2127a00ec00d000e0ca429c853f0d710056092832908c602e41ef80990a72094c44f400d8dfe01140484007802e00140698019022a003400b84b10186004c198800501a600644ff84e911b6032c53187c1002a1f840af836b000d004e00b80050032034c2f785e90026007494581150ea64a0c559401d802e001400c80d30bde0cc400e8017000a1bfc00c80d30be602442f483290e760a4c37f835105ae12c406180290d4a085412e92a901ae01e40ae83908053005c06980050662006408a80290c96022a014c01701a608f451c4013802e1bfc002801901a617cc04885e9002600dc00b80050032034c2f78331003b298c32580488027005c37f80050032034c2f980910bd200dc0094015800a007400c4013802e005437f80050032034c2f980910bde17a425880c315a6004c00ec0df01e227fc17a80ca8027049437386ed0e4e118c0978321026e057c35e880503c204541a78013011e00fc0b74015802e001400c80d30bde17a425880c325162b4c9bc811513fe032c3e08781003a037c09b86bd0102188c75640119412077c51d400787c22aca002c007204e0012003c0170022001400a800700da45d401640158022418c1ce8040800f0044014813a800b005c0698005000e010c8a080bc800f00145698007022a00ec5004007800a001c0738ad0800f00b40418174800b045400b804306a20044025800501a6001c44c8ab313ea090c51587d914b20144536805b043e0052028c0cb01b21f0428481490185001e00b804301a618a4079801701a6142c31480b113fd0016092814d002e034c02182430e4a014497086ad25ca001c30087170a8a0012028d1410121013e1218090809b005c06991e50b5202740728a61047a077c5254049822a27fa022c0170205010e092804302a605d2021c071010604040218045005b001c0258005824a02cc07f800500a6032409f802c808f04544f74045824a05345448115007627ba021c125020202cc021810701fd010e0738a86808301c4002403f824a011420c80b680571f94015403b820e10b201bc0b91665005600b8014806704dc09c837b079218940fd402b822613a41f4802b09121fc2017c47b0902119c956402781ba2802010c0b90d3e026c96b8f4f0269001e0108007004e00a6056820f0009009e00380210275001e003903900090056069806902e603da003c1710042001c0058133016603fc0258005002a125c804400b88b2002a010c02102e9)) (q (ReplayFast.packedGroup 3 0xcc458869124a607d45334009820200040238017000e030c28480010202000c54386c30e46001400c80d314fe18a4722802b10bd000e00b8101000e0004002801901a6000c5448a7f00b2011a001c01702020004002801901a6432435b89ef00062892003c101002e04940048001000a00640698a8b150e29fc1f4800715121c84273800b0186141c006834f022a27bc08981c30fe6289422f812f10ce4aec52983210071003600b80050032000454480d3108e104c023400b802e001400c8001000e2a2453f83e902ca034c08a89ef056a05541b580df02bd001e936800113de047c0038a24801300040808a8b0016) (ReplayFast.packedGroup 1 0x5c092800500320404000811513de13a400480a508c604bc0018a87000e034c0738a7f00b20d0c5448a250e4a200401b84dd14a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26943 : (runProg 6 (evenMask 217) (s26943,get4 s26943 0) p26943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h44 h64 h72 h76 h79 h80 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26943 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1139,(R (R Z4767 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1947,Z6000,Z1947,Z1947⟩,⟨Z2768,(R (R Z7811 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4004 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1349,(R (R Z4853 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R u106 Z2186 106) u108 108),Z6564,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u49 Z2901 49)⟩,⟨⟨(R u79 Z555 79),Z4318,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5163,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),Z6875,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3054⟩,⟨⟨Z959,Z4556,Z959,Z959⟩,⟨(R u106 Z1756 106),(R Z5543 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2586 49),Z7354,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,(R (R Z4800 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,Z2784⟩,⟨⟨Z267,(R (R Z4025 u8 8) u72 72),Z267,Z267⟩,⟨Z1388,(R (R Z4871 u8 8) u72 72),Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6656,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u106 Z2975 106)⟩,⟨⟨Z696,Z4366,Z696,Z696⟩,⟨(R u93 Z1531 93),Z5378,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u24 Z990 24),Z4600,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨Z2626,(R Z7516 u28 28),Z2626,Z2626⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1214 24),(R (R Z4817 u8 8) u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2036,Z6228,Z2036,Z2036⟩,Z2820⟩,⟨⟨Z300,(R (R Z4046 u8 8) u72 72),Z300,Z300⟩,⟨Z1440,(R (R Z4894 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6751,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2999⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5429,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2516 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3209⟩,⟨⟨Z1029,Z4682,Z1029,Z1029⟩,⟨(R u44 Z1835 44),Z5724,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2668,Z7591,Z2668,Z2668⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R (R Z4835 u8 8) u72 72),Z1316,Z1316⟩,⟨(R Z2107 u42 42),Z6428,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2852⟩,⟨⟨(R u12 Z460 12),Z4186,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),Z5105,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3033⟩,⟨⟨Z924,Z4507,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5480,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z7278,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3335⟩,⟨⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,Z5787,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z7735,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),(R (R Z4787 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,Z6020,Z1954,Z1954⟩,⟨Z2772,(R (R Z7845 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z194,(R (R Z4009 u8 8) u72 72),Z194,Z194⟩,⟨Z1355,(R (R Z4857 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u44 Z2191 44),Z6584,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z567 12),Z4326,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),(R Z5171 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6888,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z969,Z4567,Z969,Z969⟩,⟨Z1786,Z5556,Z1786,Z1786⟩,⟨(R u49 Z2590 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),(R (R Z4804 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,Z6096,Z1983,Z1983⟩,Z2795⟩,⟨⟨Z282,(R (R Z4030 u8 8) u72 72),Z282,Z282⟩,⟨Z1393,(R (R Z4875 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u44 Z2248 44),Z6676,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4377,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1535 93),(R Z5382 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),Z6995,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z996 24),Z4612,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1823 44),Z5608,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2651,Z7522,Z2651,Z2651⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4822 u8 8) u72 72),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,(R Z2834 u103 103)⟩,⟨⟨(R Z323 u8 8),Z4130,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1446,(R (R Z4898 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u109 Z2313 109),Z6759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3011⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4459,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5442,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z7204 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3237⟩,⟨⟨(R Z1036 u88 88),Z4688,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1845,Z5750,Z1845,Z1845⟩,⟨Z2672,(R (R Z7611 u64 64) u128 128),Z2672,Z2672⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u28 28),(R (R Z4839 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2121 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4262,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1477 29),Z5113,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3038⟩,⟨⟨Z930,Z4515,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5506,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z7311,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3352⟩,⟨⟨Z1091,(R (R Z4754 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R Z5794 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R (R Z7762 u64 64) u128 128),Z2734,Z2734⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1148,Z1148⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,Z2776⟩,⟨⟨(R u65 Z226 65),(R (R Z4013 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z4862 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2203,(R (R Z6600 u64 64) u128 128),Z2203,Z2203⟩,Z2946⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4338 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),Z5188,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6906 u28 28),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3093⟩,⟨⟨Z980,Z4579,Z980,Z980⟩,⟨Z1800,(R Z5563 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,(R (R Z4809 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1998,Z6156,Z1998,Z1998⟩,Z2802⟩,⟨⟨Z292,(R (R Z4035 u8 8) u72 72),Z292,Z292⟩,⟨Z1402,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6696,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4402,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1554 29),Z5405,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z7004,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1005,(R Z4628 u103 103),Z1005,Z1005⟩,⟨(R u44 Z1827 44),Z5679,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2659,(R (R Z7545 u64 64) u128 128),Z2659,Z2659⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,(R (R Z6291 u64 64) u128 128),Z2068,Z2068⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4152,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1454,(R (R Z4902 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u109 Z2318 109),(R Z6795 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3018⟩,⟨⟨Z905,Z4470,Z905,Z905⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z7240 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1041 u88 88),Z4714,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1851,Z5756,Z1851,Z1851⟩,⟨Z2676,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2676,Z2676⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3992 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R (R Z4844 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u106 Z2171 106),(R Z6516 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2878⟩,⟨⟨(R u106 Z504 106),Z4290,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1486 93),Z5136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6850,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3045⟩,⟨⟨Z934,Z4532,Z934,Z934⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7322,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3375⟩,⟨⟨(R u24 Z1107 24),(R (R Z4758 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1920 u103 103),(R Z5837 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z7772,Z2749,Z2749⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4796 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1968,(R Z6060 u28 28),Z1968,Z1968⟩,Z2780⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1382 u28 28),(R (R Z4866 u8 8) u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,Z2964⟩,⟨⟨Z671,Z4358,Z671,Z671⟩,⟨(R u93 Z1527 93),Z5330,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6954,Z2435,Z2435⟩,(R Z3102 u108 108)⟩,⟨⟨Z985,Z4586,Z985,Z985⟩,⟨(R Z1814 u103 103),Z5584,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7490 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1206 24),(R (R Z4813 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2031,(R Z6192 u28 28),Z2031,Z2031⟩,Z2810⟩,⟨⟨(R Z296 u72 72),(R (R Z4040 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,(R (R Z4890 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z6712 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z2990⟩,⟨⟨(R u80 Z819 80),Z4418,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1566 29),Z5417,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1019,(R Z4640 u103 103),Z1019,Z1019⟩,⟨Z1831,Z5714,Z1831,Z1831⟩,⟨Z2663,(R Z7582 u28 28),Z2663,Z2663⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6384,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2843⟩,⟨⟨(R u65 Z441 65),Z4176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1463 u76 76),Z5092,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2323 109),(R Z6807 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3029⟩,⟨⟨Z920,Z4479,Z920,Z920⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5465 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),Z7257,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3325⟩,⟨⟨(R u29 Z1057 29),Z4723,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5766 u103 103),Z1860,Z1860⟩,⟨Z2680,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2680,Z2680⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3999 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1345,(R (R Z4848 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u106 Z2182 106),Z6536,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4304,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z5146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6859,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3049⟩,⟨⟨Z953,Z4546,Z953,Z953⟩,⟨(R u106 Z1752 106),Z5533,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3390⟩,⟨⟨Z1120,(R (R Z4763 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1940,Z5980,Z1940,Z1940⟩,⟨Z2757,(R (R Z7790 u64 64) u128 128),Z2757,Z2757⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R (R Z4784 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1948,Z6008,Z1948,Z1948⟩,⟨Z2769,(R (R Z7814 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4006 u8 8) u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1350,(R (R Z4854 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u106 Z2187 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u79 Z556 79),Z4322,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5168 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2384 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u44 Z3055 44)⟩,⟨⟨Z960,(R Z4559 u103 103),Z960,Z960⟩,⟨Z1761,Z5547,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z7356,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1192,(R (R Z4801 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,Z2785⟩,⟨⟨(R Z268 u8 8),(R (R Z4026 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1389,(R (R Z4872 u8 8) u72 72),Z1389,Z1389⟩,⟨(R Z2239 u108 108),Z6660,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2976⟩,⟨⟨(R u80 Z708 80),Z4368,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5379,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R Z6987 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z992,Z4607,Z992,Z992⟩,⟨(R u44 Z1820 44),(R Z5600 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,(R Z7517 u28 28),Z2628,Z2628⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1216 24),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2038,(R (R Z6232 u64 64) u128 128),Z2038,Z2038⟩,Z2822⟩,⟨⟨Z316,(R (R Z4047 u8 8) u72 72),Z316,Z316⟩,⟨Z1441,(R (R Z4895 u8 8) u72 72),Z1441,Z1441⟩,⟨(R u45 Z2304 45),Z6754,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3005⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4435,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),Z5430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1030,Z4684,Z1030,Z1030⟩,⟨(R u44 Z1836 44),(R Z5729 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2669,(R (R Z7596 u64 64) u128 128),Z2669,Z2669⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R (R Z4836 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6432,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u12 Z470 12),Z4188,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1471 29),(R Z5107 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R Z6831 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3034⟩,⟨⟨Z926,Z4508,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5485 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩,⟨⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z5788,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R (R Z4788 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z6024,Z1956,Z1956⟩,⟨Z2773,(R (R Z7848 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4010 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z4858 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u44 Z2197 44),Z6588,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4328,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1504 29),Z5180,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2396 45),Z6892,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3080⟩,⟨⟨Z970,Z4575,Z970,Z970⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,(R (R Z6100 u64 64) u128 128),Z1984,Z1984⟩,Z2796⟩,⟨⟨Z283,(R (R Z4031 u8 8) u72 72),Z283,Z283⟩,⟨Z1394,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6680,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z2983⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4378,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1536 93),Z5387,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),Z6996,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z999,Z4616,Z999,Z999⟩,⟨Z1824,(R Z5609 u103 103),Z1824,Z1824⟩,⟨Z2652,Z7525,Z2652,Z2652⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R (R Z4823 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2047,Z6280,Z2047,Z2047⟩,Z2835⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4138,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1448,(R (R Z4899 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u109 Z2314 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3012⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5443,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2522,(R (R Z7214 u64 64) u128 128),Z2522,Z2522⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1037 u88 88),Z4690,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨Z2673,Z7618,Z2673,Z2673⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3986 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z4840 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R Z6500 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2867⟩,⟨⟨(R u106 Z495 106),Z4266,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1483 29),Z5114,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6843,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3041⟩,⟨⟨Z931,Z4520,Z931,Z931⟩,⟨Z1712,Z5507,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z7318,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3357⟩,⟨⟨Z1095,(R (R Z4755 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z5795 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R (R Z7765 u64 64) u128 128),Z2736,Z2736⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),(R (R Z4793 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1963,Z6040,Z1963,Z1963⟩,Z2777⟩,⟨⟨(R u65 Z227 65),(R (R Z4014 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z4863 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2215,Z6608,Z2215,Z2215⟩,Z2947⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4350,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5190,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z982,Z4580,Z982,Z982⟩,⟨Z1811,(R Z5564 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2605 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1202 24),(R (R Z4810 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2001,Z6164,Z2001,Z2001⟩,Z2804⟩,⟨⟨Z293,(R (R Z4036 u8 8) u72 72),Z293,Z293⟩,⟨Z1406,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨(R u44 Z2259 44),(R (R Z6700 u64 64) u128 128),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z2987⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4406,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1555 29),Z5409,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u24 Z1008 24),(R Z4635 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,Z5695,Z1828,Z1828⟩,⟨Z2660,Z7552,Z2660,Z2660⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,(R (R Z6292 u64 64) u128 128),Z2070,Z2070⟩,(R Z2839 u103 103)⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1457,(R (R Z4903 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u109 Z2319 109),Z6797,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3023⟩,⟨⟨Z906,Z4472,Z906,Z906⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5462,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3263⟩,⟨⟨Z1042,Z4716,Z1042,Z1042⟩,⟨Z1854,Z5758,Z1854,Z1854⟩,⟨Z2677,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3994 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,(R (R Z4845 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u106 Z2172 106),(R Z6520 u28 28),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u106 Z505 106),Z4294,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1488 93),Z5138,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6851,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3046⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5523,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),Z7323,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3378⟩,⟨⟨(R u24 Z1108 24),(R (R Z4759 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨Z2750,(R (R Z7775 u64 64) u128 128),Z2750,Z2750⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,(R (R Z4797 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1969,Z6064,Z1969,Z1969⟩,Z2781⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1383 u28 28),(R (R Z4867 u8 8) u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,(R Z2967 u42 42)⟩,⟨⟨(R Z692 u16 16),Z4360,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5357,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6958 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z986,Z4588,Z986,Z986⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z7492,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1208 24),(R (R Z4814 u8 8) u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2032,Z6200,Z2032,Z2032⟩,Z2815⟩,⟨⟨(R Z297 u72 72),(R (R Z4042 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1410,(R (R Z4891 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6721,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4420,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1568 29),Z5419,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1023,(R Z4644 u103 103),Z1023,Z1023⟩,⟨(R u44 Z1832 44),Z5715,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2665,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2665,Z2665⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6400 u64 64) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u24 Z2844 24)⟩,⟨⟨(R u65 Z446 65),Z4180,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1464 u76 76),Z5099,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2325 109),Z6810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3030⟩,⟨⟨Z921,Z4490,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z7259,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3327⟩,⟨⟨Z1065,Z4724,Z1065,Z1065⟩,⟨Z1863,Z5775,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩⟩,⟨⟨⟨Z183,(R (R Z4000 u8 8) u72 72),Z183,Z183⟩,⟨Z1346,(R (R Z4849 u8 8) u72 72),Z1346,Z1346⟩,⟨(R (R u106 Z2183 106) u108 108),Z6552,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u79 Z550 79),Z4306,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1493 93),Z5147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3050⟩,⟨⟨Z954,Z4548,Z954,Z954⟩,⟨(R u106 Z1753 106),(R Z5534 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2577 49),(R Z7345 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3433⟩,⟨⟨Z1127,(R (R Z4764 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1943,(R Z5988 u28 28),Z1943,Z1943⟩,⟨Z2762,(R (R Z7793 u64 64) u128 128),Z2762,Z2762⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),(R (R Z4785 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨Z2770,(R (R Z7817 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4007 u8 8) u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1353,(R (R Z4855 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R u106 Z2188 106) u108 108),Z6572,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u79 Z557 79),Z4323,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),(R Z5169 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6885,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u44 Z3060 44)⟩,⟨⟨Z967,(R Z4560 u103 103),Z967,Z967⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R (R Z4802 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,Z2786⟩,⟨⟨(R Z270 u8 8),(R (R Z4027 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1390,(R (R Z4873 u8 8) u72 72),Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6668,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u80 Z712 80),Z4370,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1533 93),Z5380,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z993,Z4608,Z993,Z993⟩,⟨Z1821,Z5604,Z1821,Z1821⟩,⟨Z2649,(R Z7520 u28 28),Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1219 24),(R (R Z4820 u8 8) u72 72),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2041,Z6244,Z2041,Z2041⟩,Z2828⟩,⟨⟨Z319,(R (R Z4048 u8 8) u72 72),Z319,Z319⟩,⟨Z1443,(R (R Z4896 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u45 Z2305 45),Z6755,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3006⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4439 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z7182,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1031,Z4686,Z1031,Z1031⟩,⟨Z1837,(R Z5730 u103 103),Z1837,Z1837⟩,⟨Z2670,Z7597,Z2670,Z2670⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3978 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),(R (R Z4837 u8 8) u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6436,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u24 Z2856 24)⟩,⟨⟨(R u12 Z471 12),Z4254,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5111,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6833 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3035⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3339⟩,⟨⟨(R u93 Z1083 93),(R (R Z4752 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),(R Z5792 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R (R Z4789 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1957,(R (R Z6028 u64 64) u128 128),Z1957,Z1957⟩,Z2774⟩,⟨⟨(R u1 Z200 1),(R (R Z4011 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1357,(R (R Z4859 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u44 Z2198 44),Z6592,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4332,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1505 29),Z5183,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6896,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3082⟩,⟨⟨Z971,Z4576,Z971,Z971⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z7383,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R (R Z4807 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1987,Z6132,Z1987,Z1987⟩,Z2797⟩,⟨⟨Z290,(R (R Z4032 u8 8) u72 72),Z290,Z290⟩,⟨Z1395,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨(R u44 Z2250 44),(R (R Z6688 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4381,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1552,(R Z5394 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3158⟩,⟨⟨(R u24 Z1001 24),Z4620,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,(R Z5617 u103 103),Z1825,Z1825⟩,⟨Z2653,(R (R Z7530 u64 64) u128 128),Z2653,Z2653⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,⟨(R u29 Z1255 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u8 8),Z6288,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1450,(R (R Z4900 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z6774,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3016⟩,⟨⟨Z883,Z4463,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5454,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z7218,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z1038 u88 88),Z4692,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1848,Z5752,Z1848,Z1848⟩,⟨Z2674,(R (R Z7622 u64 64) u128 128),Z2674,Z2674⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3990 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R Z6504 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2869⟩,⟨⟨Z502,Z4274,Z502,Z502⟩,⟨(R u93 Z1484 93),Z5127,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3042⟩,⟨⟨Z932,(R Z4521 u103 103),Z932,Z932⟩,⟨(R Z1733 u42 42),Z5512,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3359⟩,⟨⟨(R u24 Z1096 24),(R (R Z4756 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1906 109),(R Z5824 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z7770,Z2742,Z2742⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1155 24),(R (R Z4794 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,Z2778⟩,⟨⟨(R u65 Z232 65),(R (R Z4015 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R (R Z4864 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2229,Z6612,Z2229,Z2229⟩,Z2957⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4354,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5191,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6948 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z983,Z4583,Z983,Z983⟩,⟨(R Z1812 u103 103),(R Z5565 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1203 24),(R (R Z4811 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2002,(R (R Z6168 u64 64) u128 128),Z2002,Z2002⟩,Z2805⟩,⟨⟨(R Z294 u72 72),(R (R Z4038 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1407,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6704,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4410,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1557 29),Z5412,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3183⟩,⟨⟨Z1017,(R Z4636 u103 103),Z1017,Z1017⟩,⟨(R u44 Z1829 44),Z5708,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2661,(R (R Z7556 u64 64) u128 128),Z2661,Z2661⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,Z6352,Z2073,Z2073⟩,Z2840⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u76 76),Z5078,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2320 109),Z6801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3026⟩,⟨⟨Z907,Z4475,Z907,Z907⟩,⟨(R u80 Z1638 80),Z5463,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2527 49),Z7248,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3317⟩,⟨⟨(R u29 Z1044 29),Z4718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5759,Z1856,Z1856⟩,⟨Z2678,(R (R (R Z7711 u28 28) u64 64) u128 128),Z2678,Z2678⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z3996 u8 8) u72 72),Z141,Z141⟩,⟨Z1343,(R (R Z4846 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u106 Z2179 106),(R Z6528 u28 28),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R Z506 u76 76),Z4300,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5140 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6855 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3047⟩,⟨⟨Z941,Z4543,Z941,Z941⟩,⟨(R Z1737 u42 42),Z5530,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2574,Z7326,Z2574,Z2574⟩,Z3382⟩,⟨⟨(R u24 Z1111 24),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,Z5869,Z1936,Z1936⟩,⟨Z2751,Z7784,Z2751,Z2751⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,(R (R Z4798 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,Z2782⟩,⟨⟨Z247,(R (R (R Z4019 u8 8) u72 72) u103 103),Z247,Z247⟩,⟨(R Z1384 u28 28),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2236 u108 108),(R (R Z6625 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z2970 u42 42)⟩,⟨⟨(R Z694 u16 16),Z4362,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5374 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2470 80),Z6962,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z988,(R Z4591 u103 103),Z988,Z988⟩,⟨(R Z1817 u103 103),Z5586,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z7496,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1210 24),(R (R Z4815 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2033,Z6216,Z2033,Z2033⟩,Z2817⟩,⟨⟨Z298,(R (R Z4043 u8 8) u72 72),Z298,Z298⟩,⟨Z1411,(R (R Z4892 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6722,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u106 Z2992 106)⟩,⟨⟨Z830,Z4422,Z830,Z830⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1024,(R Z4648 u103 103),Z1024,Z1024⟩,⟨(R u44 Z1833 44),Z5722,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2666,Z7588,Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R (R Z4833 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6408 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z455 u77 77),Z4182,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1465 u76 76),Z5100,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6812,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3031⟩,⟨⟨Z922,Z4498,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5478,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3328⟩,⟨⟨(R u93 Z1070 93),Z4727,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z5776,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4002 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1347,(R (R Z4850 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R u106 Z2184 106) u108 108),Z6556,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4310,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1495 93),Z5154,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z6869,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3051⟩,⟨⟨Z957,Z4552,Z957,Z957⟩,⟨Z1754,Z5540,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3434⟩,⟨⟨Z1128,(R (R Z4765 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1945,Z5992,Z1945,Z1945⟩,⟨Z2763,Z7803,Z2763,Z2763⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),(R (R Z4786 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨Z2771,Z7834,Z2771,Z2771⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4008 u8 8) u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1354,(R (R Z4856 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z562 u76 76),Z4325,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5170 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6887,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z968,Z4566,Z968,Z968⟩,⟨Z1770,(R Z5551 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z7362,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),(R (R Z4803 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,Z2787⟩,⟨⟨Z281,(R (R Z4029 u8 8) u72 72),Z281,Z281⟩,⟨Z1391,(R (R Z4874 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2241,(R (R Z6672 u64 64) u128 128),Z2241,Z2241⟩,Z2979⟩,⟨⟨(R Z722 u77 77),Z4374,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1534 93),Z5381,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6992,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u24 Z995 24),Z4611,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨Z2650,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2650,Z2650⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4821 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2042,Z6256,Z2042,Z2042⟩,Z2831⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4127,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1444,(R (R Z4897 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z6756,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4455,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5435 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2519 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1035,Z4687,Z1035,Z1035⟩,⟨(R u44 Z1838 44),(R Z5731 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2671,Z7606,Z2671,Z2671⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3979 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),(R (R Z4838 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6444,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u24 Z2859 24)⟩,⟨⟨Z491,Z4255,Z491,Z491⟩,⟨(R u29 Z1475 29),Z5112,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z6834 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3037⟩,⟨⟨Z928,Z4512,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5487 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z7307,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3351⟩,⟨⟨(R u93 Z1088 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),(R Z5793 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,(R (R Z7758 u64 64) u128 128),Z2731,Z2731⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R Z4790 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z6032,Z1960,Z1960⟩,Z2775⟩,⟨⟨(R u65 Z221 65),(R (R Z4012 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨(R u44 Z2199 44),Z6596,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2942⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4336,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1506 29),Z5187,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6903,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3087⟩,⟨⟨Z979,Z4578,Z979,Z979⟩,⟨Z1799,(R Z5562 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6136,Z1996,Z1996⟩,Z2801⟩,⟨⟨Z291,(R (R Z4034 u8 8) u72 72),Z291,Z291⟩,⟨Z1396,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6692,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z2985⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4382,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7003,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u24 Z1002 24),(R Z4627 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1826 44),Z5666,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2654,Z7533,Z2654,Z2654⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,(R (R Z6289 u64 64) u128 128),Z2067,Z2067⟩,(R Z2837 u103 103)⟩,⟨⟨(R u79 Z343 79),Z4146,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R (R Z4901 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u109 Z2316 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3017⟩,⟨⟨Z894,Z4464,Z894,Z894⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5456 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2524 49),Z7221,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z1040 u88 88),Z4711,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1850,(R Z5753 u103 103),Z1850,Z1850⟩,⟨Z2675,(R (R Z7629 u64 64) u128 128),Z2675,Z2675⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3991 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1337,(R (R Z4843 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u106 Z2170 106),(R Z6512 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2872⟩,⟨⟨(R u106 Z503 106),Z4278,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1485 93),Z5135,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3044⟩,⟨⟨Z933,(R Z4524 u103 103),Z933,Z933⟩,⟨(R Z1734 u42 42),Z5519,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),(R Z7321 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3373⟩,⟨⟨(R u24 Z1099 24),(R (R Z4757 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1917 109),(R Z5835 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z7771,Z2748,Z2748⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1158 24),(R (R Z4795 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,Z2779⟩,⟨⟨(R u65 Z233 65),(R (R Z4016 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1381 u28 28),(R (R Z4865 u8 8) u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,Z2959⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4356,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),Z5316,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6949,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z984,Z4584,Z984,Z984⟩,⟨(R Z1813 u103 103),Z5576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1205 24),(R (R Z4812 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,Z2807⟩,⟨⟨(R Z295 u72 72),(R (R Z4039 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1408,(R (R Z4889 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z6708 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4414,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1564 29),Z5416,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3202⟩,⟨⟨Z1018,(R Z4639 u103 103),Z1018,Z1018⟩,⟨Z1830,Z5713,Z1830,Z1830⟩,⟨Z2662,(R Z7580 u28 28),Z2662,Z2662⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6380,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2841⟩,⟨⟨(R u65 Z440 65),Z4168,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u76 76),Z5091,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2322 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3028⟩,⟨⟨Z908,Z4478,Z908,Z908⟩,⟨(R u80 Z1644 80),Z5464,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2528 49),Z7249,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩,⟨⟨(R u29 Z1056 29),Z4722,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z5760,Z1857,Z1857⟩,⟨Z2679,(R Z7718 u28 28),Z2679,Z2679⟩,Z3642⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z3998 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1344,(R (R Z4847 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u106 Z2180 106),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z2889 u88 88)⟩,⟨⟨Z512,Z4302,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5145,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6858,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3048⟩,⟨⟨Z945,Z4544,Z945,Z945⟩,⟨(R u106 Z1749 106),Z5531,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,Z7330,Z2575,Z2575⟩,Z3385⟩,⟨⟨Z1114,(R (R Z4762 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1937,(R (R Z5950 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2754,(R (R Z7786 u64 64) u128 128),Z2754,Z2754⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,(R (R Z4799 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1972,Z6072,Z1972,Z1972⟩,Z2783⟩,⟨⟨Z256,(R (R (R Z4020 u8 8) u72 72) u103 103),Z256,Z256⟩,⟨(R Z1385 u28 28),(R (R Z4870 u8 8) u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2237 u108 108),(R (R Z6628 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2973⟩,⟨⟨(R Z695 u16 16),Z4364,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),Z5376,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),Z6966,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3105⟩,⟨⟨Z989,(R Z4592 u103 103),Z989,Z989⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1212 24),(R (R Z4816 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2035,Z6220,Z2035,Z2035⟩,Z2818⟩,⟨⟨(R Z299 u72 72),(R (R Z4044 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1412,(R (R Z4893 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2994⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5423 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1025,Z4679,Z1025,Z1025⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨Z2667,Z7589,Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z4834 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,(R u24 Z2850 24)⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨(R u29 Z1468 29),Z5104,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6813,Z2329,Z2329⟩,Z3032⟩,⟨⟨Z923,Z4506,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5479,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3333⟩,⟨⟨(R u93 Z1076 93),Z4728,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z5778,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z7733,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4003 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1348,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨(R (R u106 Z2185 106) u108 108),Z6560,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨(R u93 Z1497 93),Z5155,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,(R (R Z6873 u64 64) u128 128),Z2382,Z2382⟩,Z3052⟩,⟨⟨Z958,Z4555,Z958,Z958⟩,⟨(R u106 Z1755 106),Z5541,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2579 49),Z7353,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩,⟨⟨Z1138,(R (R Z4766 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1946,Z5996,Z1946,Z1946⟩,⟨Z2764,(R (R Z7807 u64 64) u128 128),Z2764,Z2764⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26943 ok26943)
