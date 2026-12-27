import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 3288653833) (lf 98967723868206) (lf 3288653833) (lf 3288653833)) (node (lf 141300197728441) (lf 891820488761327684) (lf 141300197728441) (lf 141300197728441)) (lf 1990851)) (node (node (lf 109960357789828) (lf 3375485) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169894) (lf 9371810767442782191646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035269) (lf 8560036922513145774088) (lf 128107132035269) (lf 128107132035269)) (lf 1957999)) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 936833944040112140) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 6493992586751244533782) (lf 15101206729) (lf 15101206729)) (lf 69826975260759)) (node (node (lf 1269907) (lf 1144014371850010678) (lf 1269907) (lf 1269907)) (node (lf 11584834534455200006170) (lf 1044925283906158628) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 9445669805729839185958) (lf 1663131) (lf 1663131)) (lf 17248821441))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 139650057355316) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (lf 15906676933)) (node (node (lf 9887797112474035109892) (lf 13087473688) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959783715651726) (lf 9371864822732938641460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 107761266884616) (lf 1925323) (lf 1925323)) (lf 17114718383)) (node (node (lf 7822230218758660702340) (lf 954870333855924252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 882790748645785614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 9445480653445977653284) (lf 1744981) (lf 1744981)) (lf 16577896681)) (node (node (lf 855771350710796430) (lf 1144037461594194016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 1130512369261789222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 108863462883376) (lf 14832803997) (lf 14832803997)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 117661166649416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7822338331541218279556) (lf 16846274670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375)) (node (node (lf 25840603750411) (lf 13087719478) (lf 25840603750411) (lf 25840603750411)) (node (lf 7717953587) (lf 792718755695558664) (lf 7717953587) (lf 7717953587)) (node (lf 130305886822541) (lf 6789140486433576091660) (lf 130305886822541) (lf 130305886822541)) (lf 15906513073)) (node (node (lf 118209782161559) (lf 1008895937332641822) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1130512368053829652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 7305793448880598712356) (lf 65426780905495) (lf 65426780905495)) (lf 2056435)) (node (node (lf 303139) (lf 94568469331996) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 1153012774474874918) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 9445777902016500924472) (lf 2089183) (lf 2089183)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 7822194189957278826520) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 6124958618387998687240) (lf 1646665) (lf 1646665)) (lf 7449976939)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 1107970729612066824) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159878) (lf 6125057704176870785044) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16577880275)) (node (node (lf 1677893641) (lf 810743601377476654) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 1044920335768289302) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 9445831934216913190948) (lf 680011) (lf 680011)) (lf 9445881521099733975230)) (node (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1107982275759226928) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 9445669823322025230406) (lf 876645) (lf 876645)) (lf 3506485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 112161863598126) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620231151800) (lf 13154607172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1876069)) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 9371954882630858309662) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249747652) (lf 9445480638052814864392) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114718443)) (node (node (lf 86321931657349) (lf 1144021517937393688) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 1130531059214909452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 9445471638550141501462) (lf 15101206733) (lf 15101206733)) (lf 16577880279)) (node (node (lf 85837127663780156267462668) (lf 1008911876090257472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 1071946881670430756) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9445777892120896274470) (lf 6510321741) (lf 6510321741)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 116560447045686) (lf 11745452171) (lf 11745452171)) (node (lf 97926090784102505085681668) (lf 1130538759688732742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15369543845)) (node (node (lf 112711552835723) (lf 10940039198) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737416622125) (lf 9371846814931498893376) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551710789) (lf 114358336749576) (lf 59928551710789) (lf 59928551710789)) (lf 16040960177)) (node (node (lf 47830836387863) (lf 1144021518205829148) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 16845488142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 8560081973902582349860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577798329)) (node (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 16845684774) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 9445669811227397324848) (lf 8523620447) (lf 8523620447)) (lf 3424531))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 117661435084876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 17180917787) (lf 1630279) (lf 1630279)) (lf 16040911047)) (node (node (lf 1215997189164187654) (lf 13423108168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308936883) (lf 882790748243132424) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7674638245168773726220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248690353)) (node (node (lf 118208171532423) (lf 810742501865848876) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 1044920335634071572) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 8560181053094384680996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1711438234930479164)) (node (node (lf 1400995) (lf 105563585773596) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 1130511270421233712) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 9445624786226239815748) (lf 6510338129) (lf 6510338129)) (lf 3375405))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 6715326497336932417564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 6124994647185017716744) (lf 57729796874311) (lf 57729796874311)) (lf 9224444023324234301610)) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 698139315498287116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065127054) (lf 90169885884436) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2007157)) (node (node (lf 101715094462613) (lf 878307492130979886) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 747687708499165220) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 8560081975002093977638) (lf 1810643) (lf 1810643)) (lf 8658083937)) (node (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 882806692436803640) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 8707908152260916215888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 3825508361) (lf 139649654702126) (lf 3825508361) (lf 3825508361)) (node (lf 565315) (lf 1062957274601717828) (lf 565315) (lf 565315)) (lf 7315693637)) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 7822338316140471222316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 8560081958509419560968) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1958119)) (node (node (lf 117108257235077) (lf 878296495806578716) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1098963530625744908) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 9445561710542689075222) (lf 5839151123) (lf 5839151123)) (lf 17114783927)) (node (node (lf 990878240020267148) (lf 918844280247222307) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 1153011674963247140) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 8560118009296671146032) (lf 761941) (lf 761941)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 109964048269376) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747322053) (lf 1044949473161969744) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 9371900864724097204300) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 127552476479496) (lf 59928551661581) (lf 59928551661581)) (lf 17248936145)) (node (node (lf 87421443301523) (lf 878297595452440606) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 1071941932995690510) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 9445525689442251440164) (lf 134704470204565) (lf 134704470204565)) (lf 17248886969)) (node (node (lf 4362330137) (lf 105563317338136) (lf 4362330137) (lf 4362330137)) (node (lf 4094009373) (lf 1130533259983028262) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 9445777897618454413360) (lf 8523603999) (lf 8523603999)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 123159530176596) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503794375) (lf 1130533264412213352) (lf 15503794375) (lf 15503794375)) (lf 15503777959)) (node (node (lf 11745222795) (lf 13690830915) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 10402988040) (lf 1482805) (lf 1482805)) (node (lf 16040730823) (lf 6125057700878335901710) (lf 16040730823) (lf 16040730823)) (lf 1153052362329948336)) (node (node (lf 7896026205551489900690) (lf 900814488306475052) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 738675561106538518) (lf 4362543159) (lf 4362543159)) (node (lf 999917328870719638) (lf 127554355527716) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 6778363941) (lf 117658213859356) (lf 6778363941) (lf 6778363941)) (node (lf 4228309023) (lf 11812429872) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 9445669822222513602628) (lf 141302345474257) (lf 141302345474257)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 7527172387765978988572) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 90169080578056) (lf 44535120437257) (lf 44535120437257)) (lf 7315497005)) (node (node (lf 29139004465171) (lf 734173610880778264) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 1130494775330652172) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791060552) (lf 6789149498030877360148) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 13724904574675183108148)) (node (node (lf 84122707067016) (lf 819754099167117364) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526425) (lf 828752495148040219) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 101166210285606) (lf 1827027) (lf 1827027)) (lf 2105599)) (node (node (lf 1035923583015338118) (lf 100067101294636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 12349300792) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 140753863966836) (lf 1876131) (lf 1876131)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 7046897713) (lf 112162266251316) (lf 7046897713) (lf 7046897713)) (node (lf 1614019) (lf 13288128539) (lf 1614019) (lf 1614019)) (lf 16443580645)) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 7822239241346715402292) (lf 131404458746023) (lf 131404458746023)) (node (lf 12175328511995280900106) (lf 8560117987306438590472) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1958063)) (node (node (lf 117110136348821) (lf 810733699330375708) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 1130494775464869902) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 91270471270436) (lf 16309215443) (lf 16309215443)) (lf 140204310323415)) (node (node (lf 1302559) (lf 1008918473160097859) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 828753601303609382) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 7674728336952530599984) (lf 15101305045) (lf 15101305045)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 123158187999296) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 15570526312) (lf 125907571875973) (lf 125907571875973)) (lf 7449927751)) (node (node (lf 918828892453707914) (lf 12080144436) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564995961004) (lf 738675560167014408) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323589) (lf 135249057988616) (lf 130306155323589) (lf 130306155323589)) (lf 15906709713)) (node (node (lf 100615985504407) (lf 864777994370547742) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 1130494775867523092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 8707691955289546227748) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135256306679992)) (node (node (lf 6509797401) (lf 117657945423896) (lf 6509797401) (lf 6509797401)) (node (lf 12953559213) (lf 1130537658029604902) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 127555697705016) (lf 15101321375) (lf 15101321375)) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 139653010145376) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503909063) (lf 1153059508886437992) (lf 15503909063) (lf 15503909063)) (lf 15638257865)) (node (node (lf 11745353871) (lf 14228676692) (lf 11745353871) (lf 11745353871)) (node (lf 29140480991253) (lf 1130533257969762312) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040681671) (lf 9445480641351349747726) (lf 16040681671) (lf 16040681671)) (lf 7986913395)) (node (node (lf 1253401) (lf 918841537910636588) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 882790749182656534) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 135250937036836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093889002892771967038)) (node (node (lf 810742502000967812) (lf 95668115193886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 1062946279485440048) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 140750642741316) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244337))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 7084360459103108497438) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 9445471630853560107016) (lf 128106595147973) (lf 128106595147973)) (lf 15906676941)) (node (node (lf 29139004465157) (lf 878300893584719896) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 882790748511567884) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060552) (lf 107762072190996) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16443547829)) (node (node (lf 237595) (lf 1144013272338382900) (lf 237595) (lf 237595)) (node (lf 516139) (lf 891802896575283236) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 107763280150566) (lf 1728715) (lf 1728715)) (lf 17249067201)) (node (node (lf 3825524773) (lf 116559775957036) (lf 3825524773) (lf 3825524773)) (node (lf 96718788228421268288241712) (lf 1130533261190987832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1892515) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 7046832167) (lf 100067235512366) (lf 7046832167) (lf 7046832167)) (node (lf 141300197695665) (lf 1130512371275055172) (lf 141300197695665) (lf 141300197695665)) (lf 1990819)) (node (node (lf 900803497552822404) (lf 3391869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 9371864810638310735902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912455598217) (lf 8707610875103090622472) (lf 114912455598217) (lf 114912455598217)) (lf 69826438324271)) (node (node (lf 99516339626131) (lf 963853888912908312) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 10403020812) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712329) (lf 6789140491931134230550) (lf 1712329) (lf 1712329)) (lf 69826975162455)) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 1130531060825522212) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 127554489745446) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 1130533262130511942) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901)) (node (node (lf 9887797121270128132100) (lf 10940022812) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 7379562420672666271798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 7674737322161552801800) (lf 1663115) (lf 1663115)) (lf 16040960233)) (node (node (lf 7822230220957683957892) (lf 1008895937198424092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1130511268139532302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 6789194542823244169252) (lf 64327135043605) (lf 64327135043605)) (lf 16577896633)) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 936839992360697894) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 114361021104176) (lf 14832738461) (lf 14832738461)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 123158724870216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412634141899923931268) (lf 16375832692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863)) (node (node (lf 25840603750407) (lf 12886237248) (lf 25840603750407) (lf 25840603750407)) (node (lf 7717969971) (lf 1130500272620437512) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132676) (lf 7305649320498383061004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248886993)) (node (node (lf 100615985488019) (lf 1144003926154002462) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 936833944576983060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 107763145932836) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056427)) (node (node (lf 319523) (lf 95667980976156) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 828759098861748272) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826975) (lf 9445795916415010439224) (lf 1826975) (lf 1826975)) (lf 3244321))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 7379562404179991855128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 6789041405042750504968) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 999913480043151502) (lf 6493992585651732906004) (lf 999913480043151502) (lf 999913480043151502)) (lf 16577880243)) (node (node (lf 3825410069) (lf 819750800632234030) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 1130531059885998102) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 6789194543922755797030) (lf 679963) (lf 679963)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1130538758212337712) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 127556637229126) (lf 876647) (lf 876647)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 3825606693) (lf 116559910174766) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151792) (lf 16845930564) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315726437)) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 7084360466799689891884) (lf 105015240155303) (lf 105015240155303)) (node (lf 936859236700815496) (lf 6789194527430081380360) (lf 936859236700815496) (lf 936859236700815496)) (lf 1958123)) (node (node (lf 99516339658901) (lf 711654507528044572) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 1062934733606715404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 7674593214670058078230) (lf 15101206729) (lf 15101206729)) (lf 16577880247)) (node (node (lf 103914386137229) (lf 1144019869408149568) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 1098968479434702884) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 9445795906519405789222) (lf 794717) (lf 794717)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 117659958689846) (lf 15772016811) (lf 15772016811)) (node (lf 97926681079912863791333380) (lf 1153059506604736582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041038983332)) (node (node (lf 95118293049477) (lf 10603749406) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 9371864829330008408128) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 8560226073697495678984) (lf 59928820162629) (lf 59928820162629)) (lf 17248936169)) (node (node (lf 47832447000599) (lf 774708756708950046) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 1044920335231418382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 8707655926492527198244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17248985321)) (node (node (lf 2080612377) (lf 95667712540696) (lf 2080612377) (lf 2080612377)) (node (lf 532541) (lf 1044926383417786406) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 127555160834096) (lf 6510338079) (lf 6510338079)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3195235) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 17181139072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911015)) (node (node (lf 1215997190170861574) (lf 13422362691) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12282388627) (lf 1130511267736879112) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 107761535320076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153052362330144976)) (node (node (lf 118209782210711) (lf 878300894926897196) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 1130531059751780372) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8707755005684329529380) (lf 118211661586583) (lf 118211661586583)) (lf 1711438234930348092)) (node (node (lf 1466531) (lf 109961632350236) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 891809493645049904) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 114362363281476) (lf 8657838161) (lf 8657838161)) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 6125057697579801018376) (lf 44535120453641) (lf 44535120453641)) (lf 1941613)) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 698140415009931276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071978770662473870) (lf 8560027921910960783380) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7852679253)) (node (node (lf 101715094462601) (lf 1008901984982138926) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 1130494776941264932) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 9002803832771928522790) (lf 1810635) (lf 1810635)) (lf 8658083905)) (node (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 1130511270958104632) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 9445777915210640457808) (lf 1892581) (lf 1892581)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 7046897701) (lf 100067638165556) (lf 7046897701) (lf 7046897701)) (node (lf 581699) (lf 1130533261996294212) (lf 581699) (lf 581699)) (lf 7852564549)) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7896125292435443646508) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 9002803816279254106120) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040911023)) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 698140415144149006) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 140747555733526) (lf 14430150867) (lf 14430150867)) (lf 16577781975)) (node (node (lf 990895282651873428) (lf 918844288233209928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056383) (lf 1153059504323035172) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 8707691961886615994416) (lf 761933) (lf 761933)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 112163071557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840344261) (lf 1062963871671484496) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567)) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 698134917183275016) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 129751499767816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248936113)) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 1130534357884059662) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 7305739405685070168100) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999134952)) (node (node (lf 6509813785) (lf 109961363914776) (lf 6509813785) (lf 6509813785)) (node (lf 499757) (lf 1071947981182058534) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 9445804919216218685488) (lf 15101321431) (lf 15101321431)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 139652204838996) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 1071984265065775208) (lf 13490512007) (lf 13490512007)) (lf 1908841)) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 16845438984) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027382927) (lf 6789140487533087719438) (lf 14027382927) (lf 14027382927)) (lf 1153052362061512880)) (node (node (lf 7896026202252887867526) (lf 900827139401121836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 747682760361295894) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 129753378816036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023792239)) (node (node (lf 88255274414894044026257412) (lf 123155772080156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 16845766704) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 127556503011396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408175))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 7084324430306089467934) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 8560027915313891016712) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676)) (node (node (lf 46731190509587) (lf 774708756306296856) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517816152213) (lf 792718755963994124) (lf 99517816152213) (lf 99517816152213)) (node (lf 184723389907016) (lf 6789194534027151147028) (lf 184723389907016) (lf 184723389907016)) (lf 16443662549)) (node (node (lf 101165338640532) (lf 864790095440904244) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495992472) (lf 828752501791981604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 8560118003799113007142) (lf 1827019) (lf 1827019)) (lf 17249067233)) (node (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 16845832248) (lf 4362543153) (lf 4362543153)) (lf 1925351) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 116560312827956) (lf 7046832137) (lf 7046832137)) (node (lf 1630403) (lf 13288824902) (lf 1630403) (lf 1630403)) (lf 15638241477)) (node (node (lf 24740957888523) (lf 3539327) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384938639) (lf 8264961099116549947444) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 8707691939896383438856) (lf 1679563) (lf 1679563)) (lf 17114718443)) (node (node (lf 117110136283269) (lf 819740898585133084) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 792718756098211854) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 8560036937906308562980) (lf 14430134419) (lf 14430134419)) (lf 140204310192311)) (node (node (lf 2080563215) (lf 1008922875703066708) (lf 2080563215) (lf 2080563215)) (node (lf 1400987) (lf 1130504672680280102) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 107763951239216) (lf 15101305037) (lf 15101305037)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 16846225512) (lf 125908377247941) (lf 125908377247941)) (lf 7986798663)) (node (node (lf 7527046286980775231620) (lf 13087703092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1130493675550572552) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 140746616209416) (lf 130306155323533) (lf 130306155323533)) (lf 15906709681)) (node (node (lf 118208171548823) (lf 918823944785068062) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 792714901499109396) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 8781478931584518651940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999036600)) (node (node (lf 6510092317) (lf 123155503644696) (lf 6510092317) (lf 6510092317)) (node (lf 12953559197) (lf 1107976778201088038) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 130854232637496) (lf 1827031) (lf 1827031)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 6641530511643681980440) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430036103) (lf 1130537662727225452) (lf 14430036103) (lf 14430036103)) (lf 15638257865)) (node (node (lf 783713206178758790) (lf 14362632278) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 1071941932593037320) (lf 64324987412517) (lf 64324987412517)) (node (lf 13624729743) (lf 9445525677347623534606) (lf 13624729743) (lf 13624729743)) (lf 13651122103080490516530)) (node (node (lf 1677910037) (lf 1008900885470511148) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 891797948437413910) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 140748495257636) (lf 761883) (lf 761883)) (lf 14093884494345342271550)) (node (node (lf 1026919682631049378) (lf 98966650126366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 1130533260654116912) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 114362497499206) (lf 140752589668560) (lf 140752589668560)) (lf 3375413))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049810447) (lf 7084369466302363254814) (lf 61026049810447) (lf 61026049810447)) (node (lf 110514274869385) (lf 6494001586253917896712) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909)) (node (node (lf 46732801187861) (lf 819744752580083736) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1130511268005314572) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 9445669795834234535956) (lf 14027432137) (lf 14027432137)) (lf 16443416757)) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 516123) (lf 1130512369127571492) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 9445615762534310641702) (lf 2056403) (lf 2056403)) (lf 2105569)) (node (node (lf 2617548809) (lf 117659287601196) (lf 2617548809) (lf 2617548809)) (node (lf 106115691389105) (lf 1071957876786708536) (lf 106115691389105) (lf 106115691389105)) (lf 1990891) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (node (lf 3825524745) (lf 105564793733166) (lf 3825524745) (lf 3825524745)) (node (lf 869299194305118384) (lf 936856485035114564) (lf 869299194305118384) (lf 869299194305118384)) (lf 1597603)) (node (node (lf 109961364447366) (lf 3416479) (lf 109961364447366) (lf 109961364447366)) (node (lf 91277957943850287122169870) (lf 8265096195010743402526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 8781397851398063046664) (lf 128106595131529) (lf 128106595131529)) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 1008895936929988632) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 16845471756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843409) (lf 7305649325995941199894) (lf 1843409) (lf 1843409)) (lf 69826975031351)) (node (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 1062939682415673380) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 140748629475366) (lf 1810525) (lf 1810525)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 55531042086981) (lf 1130534361642156102) (lf 55531042086981) (lf 55531042086981)) (lf 16443547845)) (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 108860778528776) (lf 1679437) (lf 1679437)) (lf 17248936173)) (node (node (lf 1237015) (lf 1144003926019784732) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1130512367651176462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 7305703376888051138596) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249001705)) (node (node (lf 999903581552459926) (lf 85772107743256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 1130517866820010022) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 8560226095687728234544) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 139651399532616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670170696942895236) (lf 16846323828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831)) (node (node (lf 9961448981879698046982) (lf 12885450816) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 828747552714588168) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 90169349013516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248886961)) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 10403086356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 8560172045895129923620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8658002029)) (node (node (lf 1351843) (lf 98966515908636) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1130504673351368752) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 7674737355146901635140) (lf 17114587295) (lf 17114587295)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 9371864807339775852568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 8559928836122088685576) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 1153006725885853704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071971074081079438) (lf 6789140490831622602772) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16309182643)) (node (node (lf 10330428896601853558792) (lf 878301994572759086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 1071941933532561430) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 7674638259462424887334) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 9408965512754617893054)) (node (node (lf 3691372583) (lf 116558836432926) (lf 3691372583) (lf 3691372583)) (node (lf 12819292319) (lf 1153018270220419099) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 140750776959046) (lf 942183) (lf 942183)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 117659421818926) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231119024) (lf 1044942876092203076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7852597349)) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 7822230229749414133804) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 7674638242969750470664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943791)) (node (node (lf 117108525703317) (lf 878288799225069596) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 1130533258238197772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 9445480645749396258838) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 121506572181645) (lf 1144019866924638272) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 1107975678689460260) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9445804913718660546598) (lf 6510321693) (lf 6510321693)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 123157516910646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 13959913552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455)) (node (node (lf 112710479093893) (lf 13087522846) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 9371909865326282195008) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 8707800026287440527368) (lf 44535388872717) (lf 44535388872717)) (lf 16040927441)) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 1130531059349127182) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 9002803831672416895012) (lf 117112149942421) (lf 117112149942421)) (lf 17248985273)) (node (node (lf 4362330141) (lf 98966247473176) (lf 4362330141) (lf 4362330141)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 140749300564016) (lf 8523604055) (lf 8523604055)) (lf 3326231))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292621) (lf 139651667968076) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 17181925504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959)) (node (node (lf 96217938911371) (lf 13423370312) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 1130512367248523272) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 140746884644876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153052362330144944)) (node (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 1071941933398343700) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 9076689887159191650340) (lf 135804116066455) (lf 135804116066455)) (lf 1711438234393477180)) (node (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1130512369932877872) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695248) (lf 8560226106682844512324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3457325))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 6493992579054663139336) (lf 57729259986953) (lf 57729259986953)) (lf 7315742765)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 738675560435449868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 9445471637450629873684) (lf 1712209) (lf 1712209)) (lf 7852564565)) (node (node (lf 101715094446217) (lf 1144009973803499566) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 792723704772952100) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 9445525690541763067942) (lf 2056413) (lf 2056413)) (lf 70927023611969)) (node (node (lf 819750800901554310) (lf 95669054717996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325151) (lf 1130512370469748792) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 9445795929609149972560) (lf 1990885) (lf 1990885)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 105565196386356) (lf 7046733833) (lf 7046733833)) (node (lf 614467) (lf 1071964473856475204) (lf 614467) (lf 614467)) (lf 6778560549)) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 7084369475098456277038) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 9445525674049088651272) (lf 1663051) (lf 1663051)) (lf 2089199)) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 738675560569667598) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 6494001601647080685604) (lf 16309199059) (lf 16309199059)) (lf 16577781943)) (node (node (lf 990895282651873420) (lf 1008916278633300040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 792724804284579878) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 9002839867066505691184) (lf 6241755165) (lf 6241755165)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 116561118134336) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713432342661) (lf 1098992668690514000) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535)) (node (node (lf 918820095354028164) (lf 11678277678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460911) (lf 1130480481410842632) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 130851011411976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040730801)) (node (node (lf 118207768879251) (lf 819744752982736926) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 738675560972320788) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 101166076067876) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153056760913526968)) (node (node (lf 6510092319) (lf 112160387203096) (lf 6510092319) (lf 6510092319)) (node (lf 499741) (lf 1130534359494672422) (lf 499741) (lf 499741)) (node (lf 1843423) (lf 9445615772429915291704) (lf 1843423) (lf 1843423)) (lf 3473693))) (node (node (node (lf 2617368583) (lf 3228009) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577765) (lf 123159664394326) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 1130534363923857512) (lf 127008023060679) (lf 127008023060679)) (lf 1621353597059760200)) (node (node (lf 10671480967) (lf 14228414548) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 1044920334828765192) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966988943) (lf 90169483231246) (lf 14966988943) (lf 14966988943)) (lf 1153051262549885104)) (node (node (lf 7896026205551489900678) (lf 918828887084204067) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 792718756635082774) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 130852890460196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093889002893308969022)) (node (node (lf 99517413499013) (lf 139648446742556) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 1044931880975925296) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 129755526299716) (lf 123709958095056) (lf 123709958095056)) (lf 3440943))) (node (node (node (lf 4899151881) (lf 3277173) (lf 4899151881) (lf 4899151881)) (node (lf 61026184060943) (lf 8264916051025648255006) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874249) (lf 8707601867903835865096) (lf 57729796874249) (lf 57729796874249)) (lf 15906726093)) (node (node (lf 29139004497941) (lf 783715955561054232) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 1130500272888872972) (lf 134702322573477) (lf 134702322573477)) (node (lf 184724396580940) (lf 8560081965106489327636) (lf 184724396580940) (lf 184724396580940)) (lf 16443662517)) (node (node (lf 101165338640520) (lf 864790088998453300) (lf 101165338640520) (lf 101165338640520)) (node (lf 499755) (lf 1130504672546062372) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 8707691956389057855526) (lf 2056415) (lf 2056415)) (lf 17249067201)) (node (node (lf 8486322024707295297670) (lf 109962706092076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575993) (lf 1044936279022436408) (lf 8657575993) (lf 8657575993)) (lf 1990887) (lf 3473723)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 7046897673) (lf 117659824472116) (lf 7046897673) (lf 7046897673)) (node (lf 1663171) (lf 16845946950) (lf 1663171) (lf 1663171)) (lf 15638241445)) (node (node (lf 24740957888517) (lf 10939990040) (lf 24740957888517) (lf 24740957888517)) (node (lf 7010555477762724118670) (lf 8265006135112823734324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 9445561702846107680776) (lf 15772262603) (lf 15772262603)) (lf 17114718439)) (node (node (lf 6641530511650192507012) (lf 864776894858919964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 828747553117241358) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309182611) (lf 8707610890496253411364) (lf 16309182611) (lf 16309182611)) (lf 9372058511608756486326)) (node (node (lf 86441664369572064459407374) (lf 1008923970718318659) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 882796796832153638) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 9445615768031868780592) (lf 15101304989) (lf 15101304989)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 112163608428616) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 15838961772) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663)) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 747682759421771784) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 8707908112678497615880) (lf 130306960629957) (lf 130306960629957)) (lf 17248919761)) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 792718756500865044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 9076626836764408348708) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753864818872)) (node (node (lf 6510092313) (lf 139648178307096) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 1130538757541249062) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 140749837434936) (lf 17114587351) (lf 17114587351)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 1153059509154873452) (lf 15503777927) (lf 15503777927)) (lf 1908965)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 1130534357481406472) (lf 64324987412501) (lf 64324987412501)) (node (lf 14966907023) (lf 8560117990604973473806) (lf 14966907023) (lf 14966907023)) (lf 16577896691)) (node (node (lf 13745439023113) (lf 1144008874291871788) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 10403102742) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 9445777891021384646692) (lf 778315) (lf 778315)) (lf 9445881521099734106334)) (node (node (lf 1026915284114751620) (lf 100066161770526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 1071953478740197424) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652176) (lf 8560226107782356140102) (lf 140752589652176) (lf 140752589652176)) (lf 3391797))) (node (node (node (lf 83572078723204) (lf 3187075) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049777679) (lf 8264961087021922041886) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 6789149491433807593480) (lf 114912455614601) (lf 114912455614601)) (lf 15906480301)) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 891797947766325260) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 140747421515796) (lf 15101206733) (lf 15101206733)) (lf 1103514964915290292)) (node (node (lf 1286299) (lf 864791188510081078) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 11007123492) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 108862791794726) (lf 1728667) (lf 1728667)) (lf 2105537)) (node (node (lf 7046750245) (lf 123156845821996) (lf 7046750245) (lf 7046750245)) (node (lf 141300197744825) (lf 1107986673805738040) (lf 141300197744825) (lf 141300197744825)) (lf 1925315) (lf 3375425))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 7046897703) (lf 109962840309806) (lf 7046897703) (lf 7046897703)) (node (lf 9445602264933595545776) (lf 13153894427) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8929278100447367282850)) (node (node (lf 109961364447364) (lf 3441021) (lf 109961364447364) (lf 109961364447364)) (node (lf 91277957943850287122137102) (lf 9371909846634584522782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 9002758780282980319240) (lf 128107132035209) (lf 128107132035209)) (lf 1648378493627318318)) (node (node (lf 117110136283283) (lf 1144003925751349272) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1044920335097200652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 90170020102166) (lf 14027432137) (lf 14027432137)) (lf 17114783987)) (node (node (lf 1946329101) (lf 1008911880586788928) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 1130533259848810532) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 8707908129171172032550) (lf 6510321749) (lf 6510321749)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943860034904130) (lf 1130537660177088582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16443547813)) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 9445624753240890982408) (lf 44535388921925) (lf 44535388921925)) (lf 16040960209)) (node (node (lf 30238650343447) (lf 1144000075715338268) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 10403037198) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 96768029491236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17249001657)) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 11141341222) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8707800048277673082928) (lf 6510338135) (lf 6510338135)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 116561923440716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412670172895966150788) (lf 16846340214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527)) (node (node (lf 1215988393071165446) (lf 13087801408) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12148170899) (lf 1130504670667014152) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 9445471633052583362572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15638077617)) (node (node (lf 100615985488007) (lf 878297596391964716) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 16845537300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 108862657576996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1711438234930479196)) (node (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 882802294390292528) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 6346391615862070296604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 6051198663690790535176) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1130481581190922252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065159822) (lf 7305649324896429572116) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9224480056519836713138)) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 1107970730551590934) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 96768163708966) (lf 1827037) (lf 1827037)) (lf 2105473)) (node (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 1153018272033013808) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 140751448047696) (lf 843811) (lf 843811)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 123156980039726) (lf 7046832165) (lf 7046832165)) (node (lf 1153027620096901296) (lf 1130531062973005892) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7047258181)) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044945627757707400) (lf 96766150443016) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114718439)) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 1071941932861472780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9445525681745670045718) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 846763051944411276) (lf 1144021520621748288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 1153011673150554139) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 101166881374256) (lf 6241820749) (lf 6241820749)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 16846028880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167)) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381430828) (lf 9371864833728054919240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 59928820162573) (lf 9445669789237164769288) (lf 59928820162573) (lf 59928820162573)) (lf 16040927409)) (node (node (lf 84022336846697872777953286) (lf 783715955963707422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 1130533258372415502) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 9076590807967389319204) (lf 121510330671253) (lf 121510330671253)) (lf 16443580601)) (node (node (lf 6509813789) (lf 100065759117336) (lf 6509813789) (lf 6509813789)) (node (lf 499765) (lf 1062940781927301158) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 9003056039848619868208) (lf 6376054815) (lf 6376054815)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 117661971955796) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430052551) (lf 1062977065811017832) (lf 14430052551) (lf 14430052551)) (lf 16577781927)) (node (node (lf 10671480971) (lf 13691543628) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 9127026696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 9445795892225754628108) (lf 14027415695) (lf 14027415695)) (lf 1071986469257216176)) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 1107970730417373204) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 114360215797796) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1711431637323710524)) (node (node (lf 3557138469) (lf 116558702215196) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 936845489918836784) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 8707800059272789360708) (lf 141302345490641) (lf 141302345490641)) (lf 3506477))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 7379508363183486566428) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874309) (lf 6789140484234552836104) (lf 57729796874309) (lf 57729796874309)) (lf 7315693613)) (node (node (lf 1220629) (lf 734172511369134104) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 747682759690207244) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 6494001592850987663380) (lf 53331750395977) (lf 53331750395977)) (lf 7852433461)) (node (node (lf 828746454143238280) (lf 1144021519413788718) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 1130500274499485732) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 7674674288259443916838) (lf 1810587) (lf 1810587)) (lf 8657838145)) (node (node (lf 1035927981531652258) (lf 98967589650476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9371810785588483047582) (lf 936849887965347896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 140753058660456) (lf 1876163) (lf 1876163)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 3825606665) (lf 109963242962996) (lf 3825606665) (lf 3825606665)) (node (lf 680003) (lf 1130537660042870852) (lf 680003) (lf 680003)) (lf 15906709733)) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 9371846805035894243374) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 101164197019656) (lf 7181279307) (lf 7181279307)) (lf 17114718383)) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508531) (lf 747682759824424974) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 6789149506826970382372) (lf 14295916691) (lf 14295916691)) (lf 16577650871)) (node (node (lf 8117414155484147122316) (lf 1144024269602144328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 1130500274633703462) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 9445561724836340236336) (lf 761885) (lf 761885)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377215173) (lf 1130537660848177232) (lf 125908377215173) (lf 125908377215173)) (lf 7986864231)) (node (node (lf 918828891447050372) (lf 12080930868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460909) (lf 1130484879457419272) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 134149546344456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248919785)) (node (node (lf 87421443301511) (lf 864780749256523806) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 747682760227078164) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 8560118002699601379364) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134904)) (node (node (lf 4362313753) (lf 116558433779736) (lf 4362313753) (lf 4362313753)) (node (lf 12953559221) (lf 1098969578946330662) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 9445669815625443835960) (lf 17114603743) (lf 17114603743)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 1130537662458789992) (lf 118210990497927) (lf 118210990497927)) (lf 1908967)) (node (node (lf 11745222791) (lf 14227767363) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 1130531058946473992) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040730767) (lf 8560027918612425900046) (lf 16040730767) (lf 16040730767)) (lf 1990771)) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 828747553654112278) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 134151425392676) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093889002893308837950)) (node (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1130531061630828592) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 134153572876356) (lf 140752589668572) (lf 140752589668572)) (lf 3457327))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 8264925058224903012382) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 9002749773083725561864) (lf 114912455614661) (lf 114912455614661)) (lf 15906726061)) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 828747552983023628) (lf 103916265447589) (lf 103916265447589)) (node (lf 184724396580936) (lf 9445525680646158417940) (lf 184724396580936) (lf 184724396580936)) (lf 16443547861)) (node (node (lf 101165338624136) (lf 1008905283517022260) (lf 101165338624136) (lf 101165338624136)) (node (lf 516147) (lf 882795697320525860) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 9445561719338782097446) (lf 1826971) (lf 1826971)) (lf 17249067233)) (node (node (lf 3288653861) (lf 112161729380396) (lf 3288653861) (lf 3288653861)) (node (lf 8657575985) (lf 1130531062167699512) (lf 8657575985) (lf 8657575985)) (lf 1892547) (lf 3506491)))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 1044943975603830854) (lf 1728707) (lf 1728707)) (lf 16443613413)) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 7527172400960118521908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 7674728314962298044424) (lf 13758980235) (lf 13758980235)) (lf 16040911023)) (node (node (lf 7822122132367603810436) (lf 900809546141335580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 1130504671069667342) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 9002758795676143108132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249001717)) (node (node (lf 105014031999119) (lf 1144031966183538774) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 1130511269750145062) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 7674737344151785357360) (lf 14832804045) (lf 14832804045)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 116561655005256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172896167502018) (lf 16846258284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 1130494775062216712) (lf 3557187603) (lf 3557187603)) (node (lf 121509793800333) (lf 9445777875628221857800) (lf 121509793800333) (lf 121509793800333)) (lf 17248919729)) (node (node (lf 118207768879239) (lf 963857187447791646) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 828747553519894548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9445561718239270469668) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 1297089473536032792) (lf 86871887822876) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12685058205) (lf 1153012772662198299) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8707908139066776682552) (lf 14967038111) (lf 14967038111)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 6641602569237720039448) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466154191170060422) (lf 6051171642093026263048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908937)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1130537656016338952) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 9445804900524521013262) (lf 16040648847) (lf 16040648847)) (lf 16443662515)) (node (node (lf 1677910025) (lf 1144021519279570988) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 16845553686) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 9445795905419894161444) (lf 778267) (lf 778267)) (lf 9445881521099734106302)) (node (node (lf 1026919682161262724) (lf 105563719991326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 1130534360165761072) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 8707800060372300988486) (lf 843877) (lf 843877)) (lf 3424565))) (node (node (node (lf 900803497552822404) (lf 3219847) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91276186993368266130636814) (lf 7896071241543333707806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147913) (lf 91268592222216) (lf 128106595147913) (lf 128106595147913)) (lf 1067481769849749676)) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 1130512367516958732) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712333) (lf 6125057705276382412822) (lf 1712333) (lf 1712333)) (lf 2023543)) (node (node (lf 1302683) (lf 1008906383028650038) (lf 1302683) (lf 1302683)) (node (lf 352283) (lf 16845668388) (lf 352283) (lf 352283)) (node (lf 2056395) (lf 8560226090190170095654) (lf 2056395) (lf 2056395)) (lf 17248821441)) (node (node (lf 3825606695) (lf 139649520484396) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 1153059505665212472) (lf 106115557171377) (lf 106115557171377)) (lf 1925283) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p26523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a2050c18701413ce624d84c89e6f00f472ac06101010cee0e3833b1ca93cd60e383310c9e07ba76ec5c309361382144c1c703e607c419682889ce7168c76e4827838e39ca297c885104d14b6297852c9e67148c216c411085907d603581c7067607d2798c63308953bf60e38efc9e5f03440134e3b838e0cec71d48318aca20c443d883a9dfb0cbc71d40918122160a739c64f1df91a863508e729e3705b478d454d883601b42a6845e9e5b167c29b4f2b8e2e3c7a42ec87f10b913a624d858289cb13942b984e89e53184c29186f09e4f06640a747a190fa1e82435c87910d53c9611d861109623c32791c19b01951fbe44887ef07013c861f0877908151eb63fd87ac8bbf177c2254f1f838e38ea29ec717068514e629c85690a793c761dc82609e3700e40414f198072020278bc7170aa9111620c84449e2b112c0648f138f4a2042788c5a103213bfe2bc85730a9d201e403887f00b63bfa3d5c87d0f553c1e20c80431e0d0be6136868685e30be417883a09e1f126c2734f0d8cc219ca0d2c1a51d8d3c2e2fb85f9004d3c2620d8617008611e4783c4c108853c1631c844a9e071c1c303484b90fe212c2f4480b838e07ca3c5c78b10153c0675080769dff203c43a4efd866207ca72ec1691cb93bee11583a09d433a844034ef98c8a39aa12bc3ed0b8a39ea126c257049a0e8274bc8131d2e195277bc259098202da74bc83f10ad155e20d847b1d2d15562aa85710aad3bd628985529de700f4040484988322122226c63b0a8211321a2c64d00c6117a1a1c343071a0d12778c0371d851e9643c87a4861f003c005814c86170c3c1c2830a9ddf16ec227854e9c7701bc71d4eed827616fc2a94eeb821a168429b4ee98a0a16d42ec4ee78b821a543ae4e4587d63912545c3ab07662a2a0aac03700fa005405b415182aa005c0a84e698e2239a2772c1c500820762771c49b09c53b86071811c9dbf142c3bd85da9dbb00740538e0e9db7091476cc8890f9b21c43e64ed784420a1276ac62903c114b629685829da702340594ed1819e009a767c3e306793b36071814e9d9715d42714e059c0a0a12741c17f1d060692764c0e302413b1e04680da9d8b16ec2c14ec3811a02da075c17f01d6160a75dc1051d7507d632781f48bbb159c2b584e0834b170c0d245db8bba159c2ed47f98702200c3fc4ec1864a3afe44a87e790f61f9a75ec4190c4a111c2d085311be93aee2d08df49d73098c13582250169069e1f481a6832b05f40ca4eb7811a02d275ac18302fa02d2759c5150dcd3ac60e48225004d3abe4d389a5035e26ea756c3dd08093aae00c860690eb18f4225c413089521b643688749d530b141d04ea7838e192c3034ea58c9601840f84ea380ba3a12750c87f0f2d1f6643c87d89d3f088c14e4e9d80ba138a74dc5251d33221c414c87b10513a5e01e84448dc3181c3a086e10b053a561e483f89d270eac3a4442b882210aa406c87d10193a464d381ad13613a3e02e806309c53a364dc89af025a269a745c4110c1e11bc2154e8989361312743c5b50ba93a16111809301b53a0e071811e817b17141f68762817302e400680bc9c0f0f947034e818b3e10c42624e7f8e7e16f438d87609cfb0ecc338874c9cf705fc0d24e798b0e1732207c3e10ec510360e2803b0c4e0bf40ef4087881e0e0c2064085810e002c0424e7780be02123c4c04708811e1e00487890f0d39d644788409ce70fac3b24e718c3610fa737c1c703e139ae0e38e6a9cdb071c32881f09cd70cbc0f94e6987ce1d7a733c1c70c8a07c2149c0930526036a732c2cd0741398e37d87389cc30b1419f4e5f808e048272ec0e302a51d9639f876483db071c0f64b3388322cca72dc419038a01240134e598a26160a599c44709f6111225ec621097a111a43bc59f0b05219e43e88668f171e2c43b4b3196662cc42c147c58c520124221478f907e202a072c0e507410a2e3c787c4812f060c04b428985160a241d04e5789a613441504e558c9e07ca729c1c703e937de2ce8df69ca303641504e4f8782064a726c117020a009a725c1010222009a724c2230541064e2d081929c8f167c29a41a78b8605fc06c81a69c6f05f471b4e458e7e170435087629c87071c32881f49c8320243cfc8790f3d38d60be8e3490bf21e442f4e3f8d7a1afc35b8da49c7b21fc4034e3b8ca207ca416c89110591f2e44287ca9067211c41947918f2220c271cc833108e1faa71bc5a31c6b0eec0ca4df98b4637e23afc73f0ebd38ce403887f10a538c63ef887b110d38be111829e9c5b1e4c445411b823610f429e4e2b911e22026fdc36b1bf538a61ca82a29c4f02b40ca4e258392072c1d04e238446099a706c3c71c19388670983f89c3f034c0d340eb81d606923eec8850fb9387620e841f0b05386e28785289c33143c2a34e17858a385611183bd0741384e44187fe9c230efc0858df49c1f06540c883bf0241383615e83249c17165c3a54e09822605da703c17f02720692424c6250889200644d83f90f2b1e5440047858f0a21242f44e058eb2380e44b87d790e21f5a3e8c8910fa1380607180269bff05fc0d34dfd8a2614da441c88511051eee44887ba8f83211c3e0488f9122223a6fdc3b7080937e60be80b11bef0f040ca47938f261eda0c9c17d021a064a6fac17d032537ce334839b0b05) (q (ReplayFast.packedGroup 6 0x32c7ae81e701951f0e308808b006208ec0518e41085513de299812089e30f7c42741e7833221e40f3432d9a32096402b8009068a118402d88110f4a0cb40b58d271a0e09c4791432d8012349c0ff8d3484b334641a2887d0012349c1018d50838712ac74541bf8b9613da063ce8b00ab3d84279402f9a8e11ec6a1400999aa3464004887f068a11846a7805b102220843d2880f0f3a01546ab802f018e0054005805f037e0cb2063c83b00fa331401c80a119d100be230805b102220843e187a5101e1e7440a841300aa070c03d802f1a0e0cb40cd80c7011206fe6a486c509e2172c6ad402f82b200bc0b38d3519d2028466286c51ab6172c1fa84f1037e1294255818504b2354a050c033011612b40504d57890a350a43fc345001221f623f8d468013002466a40dd87ce0e82004c009068a1224230803d1a3235446a381c310fe0154209805b1022205440687a510a220146a9887d005e341c196819b1dee0224063402f80be05ac41d8cc50116031c0cc814f1d9a0374674802f0f19201630586548013346466a81c3068a11ec0318d4f00aa21f46a88d430c1e355c41d8cc510b2002440287a10659355e230816b02da33a40198d07033601546a2836913ba079418f80cb1ab21e8c3918e3d1e66355a004c4110116216401888050f42002406380dd1e4d096612c80b89a93129425580b704b2354a42cc0311ead10b6309842c8f4f1e9c42c4d4187060d1a43fc6350c7a35221a2c345010921261dd8df48fef0f7c0d0434599aa0d1442447ad87ca0682298c2c701d90d166a7887f19aa0d14298816d1a9e389c69a84e50d5e3cdc7a54665859603b2298c3450cca00dc6a08d4f02e6389c30d84450886167c7a9872f0a6d0d1633287f7006e35040318345108a211c7ac845f0c5a1eb40b685310e711eb60ac87ac90df383c69b8d170406348a3d6cce91a0e346406f819b00a6354c6ac8d550cc20c7c13e8687025e1eb44374f658b460642332c66519a93d8e29a8579098919966a7866510fe2122147c28f1d493d86410880890ff21fc03188451a8611bc6a846658cca33527afc5b90345199633288499a822122196ccc5065a341a424cf5d1a8a2782298c53110913d760cd8d069eb7018c42246659de601840318019007a3d6c30d84450886167c20c8f5d09ca18fc35184c90af2199430386f30a6e05b47a58d349ebb3bcc0318f5b0d5e13927adcd4f1de6018c7134f4f893e025a70fcb7916f6160a6a2c5c30345177e2ef842a9a83351402f8d41108a387c01c80371eb5351602f8d41108a387c01e887f1a9d34ce7a78d329a8335146a78e1f001e00f401b8d4100723d6e70b8191139633140c38ce89a8b387c007805f1a89350602f8d411a8b211c438816b10fb34d443e8d509a8335146a4846f1a813d66324845e9eaf12b474546dd8e7a1b7439d4d4588d2118c6a24f558c42110a7a9c5710af2138a7a8c4a3004d3d3e69282191a913d3610c8d269e97349c0ff8d189e931dfc0434f118b7237fa713cd4708d2354270fc05f0101383e7078d2903fe346a707c20704323452706ce870b6a3d0a6f9c4e511230a3c442c64b1cdd21fe6a384631a8521f61038d1890f71df4043487986220542439c5c307da37fa438c14f02a60f94427c5c31bfd21363958086908f194422f48458c86117a41fc17d1c1d20f63a18df2907700dc03e483980ba01f2226c4130899046e2cf811a83a7168c71341c18382074a0c4c1790311109e208842688531044214442f882210ba41bc34b1c1906760bd819c83cf070c0f3480387d2387a3f6c8030fd91ee640187b88fe7211c3f9482b908e21123fdc84710551ebe42387ae8f1b1fec3c647a78ff61e9a3cdc7fb0f35126641f8498902720fc409481b90e2206a070c87b01c11f7e43d87de8fe322143f84783910a1e0a40cc88510311fd644887f48fc722443f1482190f220823e1c8790f851e7643f879c801321f400446db90e61b6a2f4c84f0bd1205e42685e88acb20ec2b247f5906e15923f9c83d0ac91fc641c85648933205c24c43818fe60e023d4c7f507011e0e3f8838081c31ea407040098f0600223c6c78d00113c160be8f109dcf015c782434588360d1276ac1c51da93a960e38ea49d671d0475948758e7e3b9a02dc05b10e91e2620c8788881f1cfc20744bd883212f2738c4191ce139ae0358e6a8527019c1494df782fa37da076c18101d91b9e3a086e6845b0724116475d8e7e1d723b0c73f0ec11d8e39f876283df071c0f7418f82fa063a0c8c17d0321065e0be819683c307140f041df838a077a0edc1c503b507760e281dc8883106422044478832111a334c7430cd1117e20d845e859f072c167451f883e147a0ecc1c503b1068e0bf81a2835305fc0d441a182fe0682705c3b51c15110e20c8442887f106421f433b80d60cea7a3c5c10d411536326854c9df301ac77c4e7f87ce39fa05ec73f0179390e0378e428f8b10643e24f45872a0e3c19f4e778262009a135c16b1ced07c603081c7051a07c2132c265070e09aa7a1c56b09cd3d0634c86ce9e0f00f42444e178ace15ac27147f78c423c1a3dbc3e31c2d0a663db8381108e1fda0f9c061038e3a943258295053207ca79fc061104d1f1e3fd87c69e7b017c03e432d8336022c06341f383e60cb41d04f3b81b60ae476380930d7e) (ReplayFast.packedGroup 6 0x1d823d4c3d102f61ea27dbc9e11fee06cc4d947a987021ea43f387d71f6d3fde521877d13c226cc0d58ee913953fd60f2827e9fe714242ed4ff18efa3e0a16cc2d9031138c671882e68a0b1e042824e2d9fd638b40c44fef8b6e175a7f6c3bb08111f3e3e7879303111fee1ee82b50815158e17487db0fc21fbc3fd85630a513fae33885930e9d3fa62db87730bad3f9e2c98e7c9f8716747e14fe58936130a118c37d04620b9a7f1c2bd1fc31bbc7e24fdf8ee21a5c7344fdd87f20ddc1744fdb905214a2767c1e91d9d3f6633d86778cee181a7ebc3cd0ead3f3e1ab8e949f9b1dec282c5050bb5097e1ed825e9e930dc47a44f958efa3e527e5c3af0dde1d2a2c7c58f13c13e767b585469e430adc790458f9f3a28c40d6858f13953e3616283089bef1fd441484a7894e1492531c6210889163e0d683c114de16747c68df51fae042c7e6858f144a0af41a58fce8b1f06b45318a6f1f1a3f5c1e0859d1bea042c7278a3f1f9a37e446488cd1bee0f2c7e582bb1f1a04f451e858f074a05d40308ecf067a0d5c50383e7055629143b58fd19c421d2a7e5cfcd06ae3f3a537c1b51485298e7e581b514863f2c7c68fcb035a298c7e882bd1fae0dbc5374fd7878216746fa810b142d3f461b78fd09fab0fe4709874c9fa33f2c0d68fd09fa738e41924fd186923f347e7c9cb142e0f046fc8e4f0b3a37d451e8a3f01de163c7e287670ed6175c2db8a449f9b272c50b8e4f0dde28fa7e5cf9d14613f261928ebf0ead3f1e08985369bef37dc6fa803f014a03f40134fc5875e3e043a54f938c4a110a551c64b03dd298e7ce8f931546298a7e1c5b50a0a1752551cf8d06d22892531caa314c53f0644787589f7f1a6414f4fbd8a2e03b27ddc1fb1ad12a8e1b48aa29f730dc42024fb78642066c13f4ee98b3a3ba27dac3b91f670dc42044fb1948606bc4e54faf82160c227bcc3b905623de27d6c5130aa13e767d38f9c9f571d5c75f83229f5307941914fa7856e3e963be8fa386e2021a7d0c11306113e7e03380268fd31f5c3f44f9d9f2626ca7c7c59d1f1d3e6e3be840a9f33222c7cbc82b0b993e561b680869f2706ac4e581b3148616740d88f8f14613e463bf840a9f1f1e047744f8d93c206c44d94f8b8b72381a7c4ced904813e1e15e81e50f523e163eb82809f070f6c1b384089f0338c41744f7f861a3df61ca8262913304646fa47f38fe622627bdc8290a493de61ee840a9eef1c143ab4f758efe3dba7b9c2bd0fdd16ce2d985d69ee30eb42c7809f01f606227b7c5990bad3db60f1829e9ed720cc44c4f558a6e14cc0238f5499f3061c67c4f69808a07627b3c61d03b53d860ed81d90bd6002c7374f5d8b3a06527adc3db06ca10227abc47f1eb538060328e008537019c14d4285879e0a143eb87a8885b148c216434580ce0d127a6c7ef0f920912070c0e107013d2e02081dc9e6f189c0ed4e418c523902713c0451c4d3cce2df8dfe9e4f002c0ef46df8dbe0b3a791c6290092339a789c0450c4e0c0c0ef4ef7905e150a779c6290092111a762c6670459394e17e81de9c8301242224e3b849e0e82713c61d1c1f0bec0ef4e0d8c2a10aa6f9c49d0cd135661628340851301bc1444d5788f2110a6aac24b0741354e41084f29a9b189c0ef4d4b8ace154a6a4c3bd1c4534ce09a80ec99d300ec0308ce89a4b18740ee4d078a263b12682c187138133a6322861d19cf202c73781df0f6e077266ac62903bd331615489a89987066c4f14b7b807a120c0404b798c520772442c25303b921fe02f816b00f921f601d81d890f3018c779486b8b763c3a427c05f02ce01f2407c06308fe02023d5c5c31cf51e9e08583bf0c7b168c6fa44cd8fca0c92263c4c70ad613322f0c67d0d9d177e744849b0ace138214dc29b0c96394a1a2c29b11090cb6013814301b50c461f28340800f001c66a425f86ca101212cc26d1d4907ce01884ad025d06fe3e687a8825f13cc40f881d1c7a20342ef40c5858a0c1205dc64f1cdd014e1158606805f15c42bc84e68013214c32a4007801200bc79f800700ae01841a2846100a6191477c8d591cde341c13680ba80a70024003806100a60d1205dc63d1e261132044c5770b02138a029c0571a9e11846a88633089620444108053037e356a029c63300ae112c4068851100a354c408886b089237cc69386550bc2014c3528d5480a709d4343402f800e11240048061005e1914737869909c900be6a88007001211240308d351be63d32003c345005e0cb412c87a716f62de46a7860f00120184230880f1e7e3534318865510a6214471e87a10f562164661803709ca192c75281f3101609b4188832f1a0a014c0cd80c50112000c0038e8b025e1294255815b1a96339c12f818b0175203e32982a51a651f1e333808f04591e9e00483450ca2183c0308461043234d477e8f3f1a0e39bc6ac826d0c6218f43d386548c7b014c7914259868a0964196cd4708fe354212cc345005e002403082591be6349212cc345001201842308d4f0ca2349c7378891034e38346aa82591ab639142e58a5913d21d4c0cd8d591c76341a12cc06111223554136862f0c1e195442888670d0e198435f8d5283cf21642568054819738cc32a40098012335202dc3df0815002668c800904b2015c196834508c218f402d8811102a1e943e38d2704e2))) (q (q (ReplayFast.packedGroup 6 0x2edc2588523152118b61008b988517070431f823d07120e6c1338e6f16fa1a34145442f89621f0a145c01307120e5c022861d1ece3a9c14586f506110a2e1cb857d104e18b20e0c23d0022004c1c4839b04ce16042bb83910ade0e5c2be883d128e0a7c0e0820d0436085c31c828b1712314c2178bfa8c730e5c2be8aed160e2bdc217c61d0c8a209c432428b8ade160411e85770afa20f41cd8391128e0a7c0e0820d0436085c14584cb054200a400880130712099c217863909622da231cc23b13ed10be2178c0d0c223c94258846710c61e3c215442f8c72104c11d86610c8a10bc5b98be90c3a184479284b10c0e216c4aa86d70f0910be32283970afa3be4413842f0c3a2196303862d83b61b9a217c577089215f42ac8b7716a22e34258854115250a2e0088013072e15f40248b81085e2dca0e0c39b0722251c14f856f0aee16042be883d047a0044009839703820a2c2108ab9041e082c56a8ac5085f191430d88270c0e1cbc373428b83822acc11d83890736099c2c0856f09962b0456441c1847a00f41c4839b04ce2c3c604839b0722251c11e803b161615bc2c0803d099600e414f826d00520e2413381c115822bb20e0c3890ade0e5c2be820f041607042588b0715d22bdc3978b110a6e0c3429182e315190706308866102fa29b4339885b10c62194433878f05161a1c21781c10c5a18dc07d880b167e0cc45a74b0f8b0205f42b78b0f15b608ec01e8039099630545a684b116612ae65e38049007a2ae25e3cac900762dda5d7c32f061d2da660084d316d1251e4a38baf178e2ae455e821b1cde19145c04bc7975e251c55e820d041e39bc3228ad4975f251c5d78aed041e07dc5838e6715dd2ebe2b78581047a00f426583890736099c4a38b0b007a2ebc5608b76975f00f410781f713ee12c46068e6717392cc60c38a6c928f15bc2c081830302396c265823d00760e241cd8267128e2acc1008aef1cde191410d8b06928f08ec4a38ac1896227da4a3cac904022e7473786450436303211ec3890736099c4ac8ac107120e6c13381810722060c11e8947053e071c0138b0b1165251e585894712ae16040c0857703062cc40e38027170b106c2754b0b970a41045854b85846e08ec5c24b31966209d41388bb2966316042bb856f0afa2c5c1398b3092af060c0bf80da847b2b041c4839b04ce16040c083910ade060c0bf8bd915e62f745b68957047a132c20c8027038e0a7c5ca894704fa036c58d4ac187120e6c1338581030215bc0c18baf17b22bcc6088b6d12ae13242658419004e071c5ca81fd0d5a2f524abcb6d047a06040c18957095e12c45e78bc70832009c0e385f1172a110c24181fb158130461c4839b04ce25625d7c3890736099c5d78c110b0215bc81f895918661ab42648c4e92b306040c18958a07f2bbc0fb820315da34945834c4f8302060c11d895716d212bc72d8ba303ee353a4acc1dd038a17bc01349578302060c4ab8959004d2da65b484af09562be25b4cb010962301255ecb6903ee083455e4b6996d2080455c4c339866083c1018b6898672e040fb8baa975f0e241cd8267182206040c18baf189e009c0e28c32989f0e241cd826718222ebc81f8c3383ee2e12608c581030215bc0c181c7004e10642f784cb20862c2c60881dd1709304620c8c11046e25642568c33041e1ab462750438ade160420c84cb208608e44ac9045208e083c58350478ade160420c84cb047225648228af909561ab45805045883212c42578c05041e1ab460650438bde1064821823b12b212c40ee8b76a087077457649478302060c4a38945004d410611c8aeca07f17bc0ee41db85fa076a81ec6750cf2181a30fc6210c3e14ca04ac5a1012a02342c1838b032910d62838435092540ee0dd81bd134940e60a28149004d40de20c841d098540d61f285bf029639ea556c5a70b522ab2819c3e502720682818c5bf0276068a817c5bf027639ea816c3e5028e068222ac65908aa12221bac0ad032d09262bc85730aa5090e124837504853c3e27f8f0e950316a42d58a809d3327240d789de94df373465584671bb91f262c886ef0e9e3a6470d458f8b1e27843e48a6f146140ae2e08760a053042c1855017874e0aa480b502787d6409638785bd0ec1408e2dd81350aa540860868f04a0030efc800501f8ee2407638788749cfb16247cc8e7ca0330a9c80bc22104893ec634b8fb08f9327842c78fc30f913ede08685349f630fac3b14a3d8b3a3842503c8950ead1f264e581ad1461163e2c789e11f6e14147d883bb06e221ec4fa817b203202640c78e370216281c50b83d50442073c1d682a5202e28f43e486710481406680e817b140e0f541d9818f06e2406450b877d20160e347d783050df23d2a80cca070442406280ec17b0216285c50383ad04424072503c2b5140d40761b89019078a406e3be8408a0330a940e7823f0f92405e3be8f5b1ee628923d4c2bd03ca0d343d450158c9e07ba809c099031d404607e900f8a3603b2667c09f199d40361b8900c9fdb0dc47f6500d8efe1022805c3b706d61022804c06703d93f6e7ed8886a00f0f642d88758a00b1f7c17350038946025a800c10b031d3fae31181dc8f730ec47b886ef0f7222347f54ebf9d7e1d6a7ffc7ef0f9209027fec36d08113fee03581ec9ff3188c0ed4ff78e22) (ReplayFast.packedGroup 6 0x2c3e01c8b0115f92c2e74889a49603056c5a24afd82fe05f47574af9987207f45d34af795ee01f42c085771d1d20f66198bd5107a2e5257bc08500fa121c0308ba715ee2bbc61c820317a12bde5be81fd18712bbe12a8fea95d3019c4abc28d12ad2b963138e5295c31abc2754adb88ce112a56ac1810306071c0378026959316042bb818302fe036c14884e0958b02fc27147978302060c3cb432f865e07b255ece5303be2abe17d85369553195471988588a0307f46a741c182fa05fc280817d02fe0702553c9e90356274a54bc597076a1d32547cbe704022f02546cbdd04022eca4a3cbd508da2f2a490c0a100c6031a432c4731811218e0378e6c8f0b209c2a945018a0226fc0da89d28a0306ec0d689e8891b12345ca821b17551236100820917a90a2e54b8aa905562e540f28aa6847b085c5cc42378032006c31f8ac883cf05f40bf88a7115a06b446341c19d3228e2079c58f018f302461c846518350286310803d09061e1204dc0c717a2079c04d8237007200ec0798bd1041e2bb459a83890736026c01d8261030e02845e881c1071205f41c889c10d7a0ab420589c8846f031c04d8bd10302060c013807d02fe22b40be88a70bde06b4463863907120e446fd825f03be202c61940f381e6031c5e881e7838a071c61940f38142026c0c0817d030605fc07980270102140445388ad035e239a079c09b018e2c1c5e8839b071200ec01c826117022d2411b817d1a09031e54680a18382031c05080f30d4630c2079c09b091a0284063864b17a2070440580f30c4600ec0ef821906c62fba079c0a1047a2f42050c09b091a071c538828b014203cc234846f180103ce050828b091a031c3258e6f04da2c0c340809b038e29c40f181e7180203cc319847f80ae251a0f3c183030212340e381e7004e2c0c2c0856f013629c4262886483cf2f4414581c1091a026c0e38a71018e1a8c58181e708fd02865e8828b0382123404d81c714e2031c3518345160606040c1841b004e00ec01c847f10b220243cf820f162a028459a447f80762a3a145c1c1091a16042b7809b038e29c426280c70d460d145e88b03073606041c48183181a12b4044841b004e00ec01c826117022d2411b828a818f11fc04d848d038e2f440c08183018e30c4431841b004e00ec11ec20f1a9d031e04d848d038e16040c085770306031c01d8920818f2f4404d848d08fe031c2c0856f038e29c4262839b07120984581823d151f30341078b769243009c11dc41b09c1031e1178429155e071c5388921018e11bc58382371701031e0e38a71124206040c1823b151e106c0138029160608dc25680c7170111fe2c0809b091a15dc322880b08fe1382557cb01046e353a490c92115f111fe1c883971eae11fc0428a9f86d2050456247c981ee1f22246c39b0722060c0bf848d153e0a7c06d4a9f891a060c0bf869901b52a3e2c085770ade15f457e82371c3d29c60c08183083200f4013448d97a212340e085810aee30cc35184e6932309c445a49598bfe19fa490c23716ed123624681830302396c2c0856f098a026c5e881c112422bbc01d862303fe01f40ef836f15ed24860c18181038a00ec0138e5b1812219625688d28f2f071401d8026891b2e8c580809b17a206040be856f0afa060c10181f703fe30c46a78bef038a396c01d8e27081a009c6028b43186a14ec2918187124110a601d89588477112443140f3982a2c841a28b9c81372f4455781c110ca08ec04d85810aee1a8c270409b8b0206040be856f030605fc5838ad51862307c015846b0826014456d8a8f046e2e040e28e5b098a12346068a711322264c04d8027008a2d24079879700ee080410b815902ba2eac55e8bf481e738f43c380f308512a3e5838ad51862307c56d805108d600ac2c0818102fa15bc0c1820d1702071472d84c5091a30345388a8f1326009c02281d516922a7c07a80fb00ee3a842144adb8302060c2568c0d1cb61b5a11dc86518720704351823a9567197c422423b956608ec5578ad1181211c4616423b8cbe08ea562c71706812ae6394855295672f440e08ac507120e6c0c181811cb6098455981830302396c1068b7c956711e442381830302106c0e3802708422acc56d8ab9046e3c7c35b901f0e2e2b944ff875315c12b165628ad09593185c1cb857d0cc6181c39787290dcd2b165e88201174d2b0610b8bf4957b2ebc5b04aaf90ca2a3461c4a938b0215dc2754a91885a2d12546c6b9038129b61b1830892ab306c2338c08928f022c78a486597a2086c56848638b0215dc270485b808e3b8241ec1fd16d91f0e20c841b091d013e19781571dfa153a026c051009e01345e58b951dfa2d523c7c21d042a2f0c7078b6c8f0b12e422146398302060c785462d8ea62aba217c5f30cfd07060e08bd0847b12b44fb423b82fe163a0e0cc3d047a0e241cd8267038215bc01e80390b02132c581823b085e12c41458b44885f00f460441c183822b42051c08b01450a2e0be8b3083832c0c0e0823d051618b431c842f0436135c595442f843610bc60680490daf08345c0442f88ce10ba31cc4d10436307a316c5810ade1324145823b07120e6c13389f7095e086c618428b841a0a2c0398abd047608f41c4839b04ce16040c0856f0afa060c72d80450c3a132c10b862d03b614ec1008b9d166e)) (q (ReplayFast.packedGroup 6 0x255e1df8fae8933105424c479d8b621e723cdc3d30f3512e62e084b88383171c0e04035806a383244cc5911f9510b6019842c889b168444c405980b211324a3c3df1e21074e0be81d2900705fc40149218776064a3cbc5c30f2d21b620d8ad490cb01245bc484780de211a41ec0491da920561ef902e902316e42eb47ad9bea06540468e4c8f4b045c0cb47a3858a0464536479d87b21d5a3cdc5ad1eed1e662db83e70ec11e5e1f480d903511e3e08c878b8df614da3c2c56d032d1e0638883408e1b1a5c378c77101791b5e5828b030b0519de0a587ac8ba7166c27e85d2863b223c3ac87550abe0c743f746398b721e042ec46378b8a0fb43b0461b8df63f1a30bc13907ca0cf22f3c695017915be6ff858e8ab30a7c150808d1f3d12ee1de8f7d060d12e634e870d0eb91236387873688f31c3c3ae43898712139a23bc5a303290e5e34d8606872313fc79c43899d8e01a4270432987d61a5c3af43278dea181a145c70d1e0509760818eb0847b0c4c13f423786520ddc19341e78c3611e46ab806f088a21140edc59f0936341a0aec0610c9e3c8a06fcc6103ee317a026c18103060132045c1ab0366274a044c4fb1dc501de0ab817280a319f405a404f80363aaa026c1c50082009a015c47709721f12014cc3d0052013c1c4848d009a03cc04d806f009e0e2402680f301361234033802a809b01345ea821516d9013610d86d680570e242c0857709d6198c02783970afa123432580891cd6013410d820d183e2cac5b08b810826014431180f301362c1c00d800b0056022c75381df03ba0bec17e822f16921b9c0ae80df1e6a09b406487a30f4a1e743c388110f32028c2f38adb00ee129460684610f8901360278089128e2d545e58bd5009a08543198b6d0896188c079881501362bcc3cd800b005601dc3c7815d16790226044821d04362f0a044cac117a9013e351804f01e6026c0448ad103ce076c033806f1525079e394825d009e03cc04d800b0c2e077c0448ad103ce2f8410b820117fa2eec11b864506c608f212ec089009e03cc568809b00d6076c11b809b00da16042bb806509d5079e0f38397072219141a385770c7e1d94027861701e6026c00581df01122b4432281db05fa389c31f8a8d07360e4414f86430ade15f432d873106da14dc5318a8f12aa1d4c14541e7809e03cc04d800b1a4a185c0ef801b038a0e5c2be81e705fa1b9c33b423d87360e4403382a103dd079e30b804f01e6026c00581df0036022456881c507360e441cb857d0682076c03381ef0542198c30386f50dcd076e0ed823d1729076e1008205178503ce020825c809f0e245be820d17a100a661e86bb0051012e0248aee805330f4044802915a230e41048ba6805330f40f3862304aa03cc0ed8aef009201140148089009e2ba45688b5d00962c9a23fc86d0de1012e0258c3918122d14621886502ba3c0454841e783ce0e260448ad083cf079c61c404f830215dc2be817f00d60cec02741e7842a2df2079c08915a230e410e8bf0818f1e2c794408981e602240f3838902fe163c35d81c700c229c4063841b1e3e2c3c56a8039010a10a60a0817283cf2e9c07981e7054a07e423f438983ce03cc5808389174e07e45be438983ce15dc2b78389083611f456a85d5007201ec57e816316890e26079828f00c2255c54941e781122fc2079c08907360e440bf84bb03ce0174030829d01e62d5c5e18b1d1732066c13889d881e7079c0448397072212ec030833d00ba0e2420280f3085205fc0cd89df06a22772214cb1703fe2c6a12ec62304ba07720f3c09b006e10a41c88089071210140c0818303ce009c0e385591079079e1c88089071210140f344bb8302060c02f809b006e10a431b883d038e29c4013841b124212ec244463780be026c01b839101120e242028559810215dc2b784870baa070223fcbd116022df2079cb5303fe07e45aa8b0116a102862448080811315dc2be817f08fe05ac04480a1038e209c53885530ab218dc42380f28c6f071c0c0818300f618e4013880b06ca079a25dc4bb1d69156632283691015028623f816b0aee15f4050855915723d5a2acc0890142106c3cb8636814302240c081830ab21e1457580a11cb62b2441e4aeb81121e144908503091124860bf80810b1e00f4063478588fe15dc2b7873106e2175c0e045598b0215dc2ac86b909c51566044847f0ab201ec31b8aef0852026a31bcaf916f9156623f816b0aee15f42a880890302060c0bf858f018e028472d8af9000d022623f817f00f2163c02e80630ab2248404445598aee16042ac447f8b0215dc57b847f0f0a0174030806300be2d4c5aa82030c6d1e1623f883b013510a612e842888ff2c045be847f15ee16042bb805d00c2018c02f8b5303fa18de5b08559846e13aa23fcaf70d7611fc2ac8637066615f477780848c6f15dc2be8b6103fa1e145a94559830215dc2be817f029a2d840fe8b53104e3c7c2ac447f907606040bf814f16c22bac0fe8b53038e0a3c4138a7116ca2d9c5ac8637161e2d6c585846503da09b4146847f16252c3e14785810aee39b4423828d08fa139a585c1c714e22d641478b5b08ca2c2c0f88e6f162609b423f4b0b8b0215dc0c1817f03d6036c2754b0180762bba57bcaf7001600dc04d803902fa15dc2b7817f161e175c58084031615) (ReplayFast.packedGroup 6 0x30d62dd8c34a0eb144c723c4311c8d1cd632b87349343261c3b589a0a0e707240e3829e9db3128468347499db21d22838c30520c60772837ced9048d41b6382875a95d70b1437c86f515d53bee3a18efa9da741a4769506b828e050c0134b218e822c82834c03f00820c2a72cc59f1cb1419e2b584a3166d3b160498ec486eb168c1df8374a0cb3dac2a14b4d8a36160a3aac5c31c3a1d52546c44d077e05f42d187a703a62a345a68ac082970f940a54f4ba0c63d2c1824bf58dd22fd27fbc3e71fed418e1828627061130262e18c08a0c30efc08a830b0082063a82fc06d02a5158640c852f096a1584292505d8766091482dced90e9d2be61628af8a0b30c1c1d081cd043e090282bc7670bcd0c761eb87d106394156032814c84f30f3c44787e304f21fba7e5c3e11f95414e110823ea0a31dd4682504f87c21de4805504d8cbe1cf2825cec700163b4a824c3df1bfd411e2cf84c2a08b1be437a8ac8a087170c78750418b86381a11ec7bd0f7e1e0c3eb823ca07f0f7c6fd502b842635a25fec50317f9408e63e8c6b042632027f5c57b0ada14d27e5c77917e13eee3e6823e8e6b193c39a4f9f826e3512694cf9f1a523eec6484f9f9f3e082410a8d1490bf217c42a4fc784a60c1217ac39505ea098a7d7cc951ada07ec6984f9f98da07f463d4f7d888e3bcc0218260989f0ef40ea8c4e9eef0f7c20445738ae63d4605280969e7b085c10d82011ae53cbe37d8b329e532e8c6a24f2588a21392791c4ff0da13c5628c87090dea2d72785cfd91e072d5c3034f018ada2b02651c46519453b9e162833c80a301441304ee19cf601946ff4ed5877a0454055818e9da3220475ac88f0f3506960bf81a503413abe5d181a09d572f14563821915ad3a862b3856b09d52f165618bc5043a2f5a632cbc5172e08145614c63889e2d262dd84e0962f16ec5a44785877a2c5c12982fb0f09317e62f8c63042631925ffcbff18b2084c5c94bd58c9e2f52748c8930f353a3e02e807d1cef003406d430f861e3cf23b1c51f0b050e5e2e084b9072e1d8a179c2f3074139a609c8e690c2d39ce2e18ba30352139c09b8f509cdb35dc64482111a41380e701875a97f7170c73d8bfb1bfd39a61a0864f1cde019c0d04e53877a075408a83049ca307941aa8c7c9c670b14388833e9c3f017c0a94e158fce08da706c00f02a5355e03080ba9aab01844054d058e2218da630c2231819314e1f48e14952319ec5484c0d87d23032627c0ab04c1052e38b814b0681310e093832495731a5455c4c3d824a39ea583c5a1160d30c65518c308f1f144c3c740b18162168c79c4c398b7e197c281844f0922122401e807d00be035461acf530aa130ce80a8e4303da01ac2aa4c319c8640242724c058ee22fc23dbc2c517961edc3a08c04985b04ac3828236983f0b1c071830498370e541864c1587561d2a3b2c71b0ec9304634a87648abf157c3ab4c0d8d323942604c38d058e1d565d18dfe84f309e43aa4c05858a1edc1f1874315d5300637d811306150c9e5db832706152ff632f849097f704c45d14b038936132c5818e4096932d242a84bf5839a0c1a5f8c69517392fbe02e806502e1115e09f84570aa92f9e2e1869917cd2fa608982c7174d2f9e06c8f0e96ab072c5aa4be18566088c1f5869706522cf43278e2e97bb1a5c05e4bd982761e5a5eac0671cdd2f461a188631e2d2f3e3a1822707412f2e1de81d70df20c1a18ec31d05012f1e09b8e7697870734374830a978301740404bbb8ece1c448154b4f81622d3a5dbc1d70df20c2a5d9c7711cd12ebe02080b697570ae43684ba782623ef25d1c0d51da12e762e087629733144c775427986fa09e41914b9581ae3cba5c6c181058e385213fc27f06fa0caa5b2c0d316c92e260ea810f06150dd608a8374970b073418245e18a0e17825c0c1d51d6d2df6763800b1d852de613486bf04c12dde2e28e068b03060c2c084e109ce114c06d4b73820604540134b6d82721e5a5b4c59f16212d9e81c8e7a873701ac7374053872a0e1c1cd805296cb03340134b61883a2e125aec2c90dcd031e063842c96b70c1c1848b59808a07725abc4a10cd12d56163802696a71be439a4af38b3e10c4579853296a3197c3654b4f8b46065a5a6c103004d2cae15c8b2a969315e42704b3d853e2cf4150449d893a127c1164b458086124a59bcdf5166e0652029ce2500a60e825a1c3cb078e29f259fc0411da52cf6033880a966f00fc05b4b31832a37d401f8ec29657197c3b886d2964f1dc42f34b2185920e8258ec41908361222574cae9061908ee20e823a963721444068ee6962f0ef41778d54962b010c2234b13803a054a588c43109852c3e17783a0961717141f68764960f04640cb47ad8b421eb2582c7711c892c0e27d8f3896030f04058826695f30f941d04af78f9a405a442c041110911361df844c95e715e42614aef822614e2575c60715aa07ac19f4ae9872a09a256dc6eb10952b5638587150c0d2b2634586910c0d0c46162831095830efc6fa4ab98a061b4a549c5bb09cd2a461de82b303ae088c131468d8d1a1a4c30341f388c607ca547c4871ca902560be809484630eb411842898ca20a22546c00d1ce51e8e37d87a28f1f16843c74a718b4e3862436c62f1009079e43681e68f930ebc3e44a6d8a36408a531c5131f6d)))) (q (q (ReplayFast.packedGroup 6 0x3a142c083ef03ae43ba2d2c3bd02fe033c5aa8ebd061a3a0c08f80e7071e0e4c2c18b79097e169275ec1c503ae092c72d851d1e151d8e05884350d8a113c26e84db0a06171c28f83bd056643dc0bf87630925147e058877d086a0ae425ec0d91d3102c621a86c500d2106c28184bd1e76124c3be83bf0d7e02c406c80d105662d5483f90e481630efc15c851f01623af279dc5030d8a106c03484bd0efa1afc1b7872d0926147c2f0c0d921c9147e1df82b901623bcc2238f3b0be2033c5b98c09061912f624983bf022a010c0c7443589ba136c28185c7097a147c3be865f06de124c36786210cd600a421a84470bc2077474c80d910c6085264ccf3d1932080c10c8c7c99333cf464081ff193135961048d648a3f1df425e8d68886b113c281800f0cbe124c21a86210b4a1d8c1c583bd0a3e160a3b1c00f0cbe10d42d287630092011c882872d061944160078435008e01242d283050ec70e641648762a203042c1b7817689830efc5aa8309060e07145b944bda2020efc281865f0d9e124c25e8621088e13040ca51038b46130a880c375022a0efc281865f0d9e124c2fd818e83eb07d42a750ff8886004430350fd8ce2088482e49598be22562699c2c71a6510be2f5842ea1f31f1487c50f185f643c287dc9d7055a277a87cc535060614ca87bc00d0016036a87aca310376272a7bfcdb9192e08246b84b15877a3dfa2fdc6211629147e33f85fb0a3d40ee031902380760202587c03b17810bde17b8b0e81bb1cfc16280dc9a6f3cec1de82b89a3705c417d817498e7059c73d421598e634dc68d81fd042a408a69bcc73043a081c8114d1b98de082468b4c7398e6346c0fc82112045346e6b981fb193131ce69b8d1b040a31ca75cc10f01fe2e8a6a8cd511d7207f410a8c7e9d7331c41048d189aa3354465881fb1b0535a681d89c9037226c2574c3bd0086011c5744c91888a131a63dcc911ac635a410e8c7a99233ae4648820719153ae610482051b21349e6b38c8f03f6349a60dceb904ca098c01f8c1aa1e704ec2a84cc9999212c46cc4ee780ca019c7734e999d3206ec0da89bea1c3282415489f6a12f438484b50f18f8a0bf429c5097a12e2812877cb211e1543b64ec82ab13bd43ae0d988fca1cf220c7f34dbb9b1e35c41398dba9f530f3c7d450e5a1ce4392874c197004e15a407650e7836606f44ef50e5934e06d44d850e38af213aa870c2ab055a27b22a1c5a70a852c4e00a8b12a12f0a9c4f94d3d802e002c09146f38de6425a69dcd3b0ea634f2544c3cd07962a22140c2a70501437e3e582408503088414050dd90ca3fe477284c6a1b7392c0bb43338666016a86cce2b0e99435e15e90ae868704f40f483429cef3b947b4818e94c716845314cd78b42065241ed0ab19ae181a03fc05d1cee01fa0f0c83d03c2188c2614337866e0e8282accdd20a9435601b817699f7168429a46e3815604240c74337866e1b8a199c63707763ddc1f685c51cf60ccc7708873017a05f439f86e307420a5c126818f204a39723f4c2df19f50a0e0f282830fd208da869c16b1cf5387e84c8e1ea1a300ec03e4cdd803a005c06d4cd7809e008406d4c5f98be087466b4cd399a6337410a8c5e868f137c26b8488829f072c0118019029e0d1a371c0e9059f1b8c167428584420a12867c07d1a51038e07181a0a19b1bfc39d455f8b4604242af480190021e6a865c3ab06962264709ce131d2930f62e18c3c9f431bec7d050c9825a03e2863c13f00ba05d25b3c5bf16cd43161c68f4a85a700dc0b741bf82f20b4c0df8188969f0f045a747a58b420f0405587a4a1870f7c3d5506d87a641b2860c5bf1de9421679b8ff91dca20f47b49084880f0f6c20350bf84fa35b22afc0ad032109e6447855f04f101c622d8070a17b0eac3a64f819f0242b2859c709216542ee28c8582a1731c2428c854ea16f1c243898fd8a16b168468350b38e2640f27cfcba31f3e009a370c64d0dc142c62118524a15f08841d6878280b70eec02d4b018cfa2c02621c2bd069e310a856c3af0e9d0b6e3e5878305b60902855c01f0032036a5ddc3e717750c961a78324a1530f3c7b94f43a0d60d02372c6e50a360b3a173c2bd05cd3afe2b38f428a3b1474373432b87a63afc19550a78dde164407b8fc4a14b0d3c172506d8b5a41b2851c6d509ae1b32203c367080d42761be82bb21393ee61ef8fb8a14302a481c509f825603e2802c2cb06813db60928172870340141c04291817a0a44439476587ce1d92321c6430c0d2cee59d878285ab0e0c6ff41bf85be0b540df823e85a70eb41694ec58eea1d8214bc2971d891ec63408f6c85a71ec43da87ef0f9a0b4a84ec33f0f1b078c14042d386fa0b4c11f40f987a61c14760879a81e303c407c878c850f18740ef4283850e0de41414bd18e2e05045e84cd78422335a84dce470af23a027f0c59701f63f8266ac2151b812a960248cd4953b0ad41ee840695372a7454d835715492a761a6835115394266007801700f9425e37b8606a12b0d346bb509380823532848c01f002202d2847c041007e0c12846c3a7048138368448e0d016d422e1848045060d422600a800b016d421e0108013016542162cf84cb0af214ea841c3bf20fd4206838803b060941fe0858f4b200141f634c8f0ea0f7081c64450798452029c7a75077889e) (q (ReplayFast.packedGroup 6 0xc9a5d7c67b077a1cb43938b5d1fb207140e581c90bc20c347be8119212112f665084bd196118862e18bae8b0317ac22f42898af215ac29b41078226041c4388d44826f02c409b85810d4a170c35e84e709423c3c27286b7051219fc37c86230e721e5c2a681a08b031a942e186bd09ce128478786b70cfe188424941378162170c2c08136975f15340d14581a092069c15c42d59de60b5437a86f90c0e004422342d58b862eba09bc2d50b020a2436186b10efa02c45ab81a7038e170c5b08d69206607b400b800b026e3ca22c0c0b105aa1ac436184ff0efa069c1df85c30b02218c83384ea85ab0a240588dab0b860b546d34db98946138a6d5c6cf0d223d0433b8b569b4f197439586ab16b62d841648da6975f37fc3cbc38d07060c1a33bcaa3205a39ba1cace430cee211a144c2890162170c824836f1ad10a262e1817f01620efc3be872d1b561acc36482b916c23c3c27384e50f2e0fa42b5857f09460a2403682a31c4a2dcc1ca830d175e065a6d5c3630e621df42e180b1034e36ac5518581a12e16026d5d097077e3c3c83384eb1e3e1602664c01d001e02da646c2c91d650bbe8788c1a81631df405886b30d560bbc6644789838a1e22177cc8d01621acc34586910d4a0dbc393872d1ad243941de82ef071e098c0e281d705f62b042b48b5d0c0e346e45081bd118d0bbe76a817d077a0bbc1318265162a0e740e48103031a1d525c0c3bd04c62e041334c1b877a306a646c77d191a346a693ce990f4e439268dce9922024392664c34516ad32363be8c8d01621acc3558daa991b323464cc77d06de4392646c0b10d661aac3be83631a4d2f1669482f717ae2b0c59fc209172d2c1e6468bc495f341a475b49598aea15fc270423b876e3ab2058c0b104761df42268e091ad11e161df8b068bc307140e48b788117171c04542f58a2e055a11dc36f016211343be8d6881b306e445340bb82fe2be2058c77d01b202c44ac90e48163036405880bb05661b2436285c304760bd47039009019e2cfc10a42f581761b242e1823b01aa033c06c80b105661b143be8d691daa13045aa871f1a3635441de8253199103663be836f21ca02c405d82b306c60dbc36486c50efa03620cfc0af09ba131a06cc5c30476035406790091ad23b546a8817f0f0a067c2f040bb817603641b7877d12b1036605d836f0162033c17a85c31c0e03648048b5685eb170c1b786c30e561adc11d8b3f097502ee3be80bb21c9047e46984ef119902ee3be8d6901623b5464c811f0d861af406a80d901761c7c17a8db90bee39bc5ab4db9819e03645ab8d1b838e36e205dc73901762d5a08fc0d5019e170c64c877d016208ec08f86cf1a3635a26dcd00907ca3d0a68dc3bd1daa13045aa8d1b060a2dcc0e38d509a3703cc664c303031d047e06a80cf0cae1c9439586b709760754260811e99331df4872873106c6036406a81ed192316942c04c8d9d56085c10d8bf68bc307141298db88b4b17842d242ef877a0bbc17d8ac1031e15b471d4c7b96e637d25abcc9918f52c0e2778b02967f07140ea8bc71a3510be2178dd308ce378a3c4c1c904c512f62328ca4885f11b42398dc681631df421780b1191a2d5a058c42f0efa02c426a86c316ae0dbc06c8e0720122cfa058c42f0efa02c425e849b0f121adc64887a71d31324624d836f0b8603642708e071c862cfe84b8c7a8f130dbc3678b3f0cba1cac814830b1da6043c64844bd885e1df425e878916af0dbc4acc17702163a623c4c95906de1e240bb44db8c4619fa25ec0b1085e0dbc21f877d0d9e1cac664900116ae12f484b442f8efa136c2174b3f9c82440c59f84c6991b036415c442f8efa4394058842f09fe126c3be85c301b2035411d84e11c7e32343be88451e2a369c1df8d689c7f10bc24d84ff0b86138406c877d0e62323684b88630b0110be3be8c8d085e1b2436190e51b57036484b8c8f9b56323c10e8d8e885f1df421790e4999341a4761442f816232343be85c301b2033c06a823b0572425c66486cf085e39bc63d4cc98efa1cac6649061098132363be83630e62323436490e51a4f036484b90090b0132363be90e50e620d8c3be80b10b86036406780d504760ae484b90090d9e32344ac83bf16e6063c0798d269b730efc5b98b5521d1369e32b865d0e561adc5ad81cb072a3c0a6b2c66b005134ce28d8d329a6f16242c38a46991b332436790f51d322c0c06c84ef201238fc6b28c8c99931adc7388b57817243d458184ef1992369a581c9cd037628ca3c4c5c304763ae2312cfe713ad10fe3e2843f0f1218941854ae995d2085c10c8cb095d3325c10d8db88c33186430e83068ec716a473e45e18402086c6c145a598fe080c6584581991e36ac1048d668a3f27fc50882a9147502c60588bfc89bb012457444db8bc20ae2045c08b134e06e44df408b811606bc4d2443593d606cc4de42f5877a0bd208fc3bd019e2d545e58309023e147474140b1886a147c1598863077a1d8c058877d0d8a1afc228806909ba136c20d85030ee2171c24985a51d7a42ac69b83891d0a16040eb8ef316062d5c78585690dea2c845ae8ad507dd3af636280cf16aa3af410a4e839d06047c1c780231e153af65e583bd0efa07141258e5b1e161bd418480ff1ad1169615983bd0efa140c1b783630e4e1cb42d290ab1a6e) (ReplayFast.packedGroup 6 0x75c61d886100ba00ac2bf857515c1075e430805d0aea017c030802b0afe075c572863f09d52b961c9839d053a15d40d48b2d17ae2d8c572836b033643b2572cbad03fe2fda0ebc393073a218402e8061053a006c3a18741038a181c30e81d717ae37ec84b486180761184040402b88c200ac65d46d98c860714314825d175a08045eb447f8afe15b40258831099100ae62d8cc308c211d4015821d0412302c20d84490e8615fc1cf85750ada071402488650c522a9460b87c51c8208bc12e86e105a219242528521174a2e6c5de8bb515ca3c345dc88610db211fa015ccc3089211846058aa51c821bec0154cd3957e080c5614cc398b611cc2308cbba0762b4a65bc4b11985316e61d8643838a18743214c37805a070a12ec7430e82106c12e460d88ca10b2015c60b0c1a316c61b802b184d190e3a187410836190a659c04104a63b0a658c41b0dc1329e258842a974b2e945cf8ba100562ec264ccc3b08da2b4a648cad3183a119c605446f981611bc6174c8f9d3227a451c81ad13a513462688c40991b1c4c2a74c89983a11946054c4b82ce3b2260bc7430e82071420c86290c0d2d86307860d182d2a76030902295331db47eb48778efa0db454e444b8776063a000c4630956184422580010855203e17d8ee490170ee415b840a8cd339ec2c7444387c23b12144c5b907be39ea115c49b10ed079e17e909282bb203c6f2404788c2197439086410e4a0574009800b0022079c023803d15322d84737880b08862b5435c86ad045637cc33482891ce12a663928b5d02ba079c01e872900920c62221ccbb1bca11ac6f343199cda08140fc8c7883cf05745ae87290e421c940f38c8d007200ec2218f570e2e0c2c29c8c4b1bb211846f88cfd1ab60c6417085231531110e6258de483cf05745ae87250d8e079c01d8d5b041636b20f3c4610d8e1c944078c8882bb1974230872502ba079c64686c7088632266448de516c236141008dac99131b1c5ae8725194e32540ff8b611911323665d8dd908e2379a0f3c7250cba2d740ae8443197631346f281e7040a3612221c461101e110c65d846b09fe379a407ccbb08ce37620aecb5d0e4a05744078c4b0d8e323a625cdd908c6379a407c725101e3792547c1f91ad905762308a8f16ba1c940ae8d5b1caa07e46c2415d989631340ae883119192a3e230865d088611142cf8b5d0e4a2a3c64886bb1e7132463928b5d191f36b46258c4d03fe082c6c28ce91ab52a3e3638a8f191b36b40ff8d8496bb1ca43928dbc9063094c4324549906215222a6cb5d19750c666f2854d1e3e344c18c8d8498eb16642994c6188ce350a62fc3bb19ad306e69e8f189803300463a8c9b03f2320a600cc010422081468e4c019a7207ec6ba4baf978213aa5d3c59f0a652d9e6e18d5f03f2362a5b0cf2b108d2d766ad82111b792c6e6eb8dd90e8a375258accb319761d1465b4ae987be2d9a54ac3db06ce1012549c3710efa4132543c2bd213d23c62e18e07138d21c60d38e9890230d2c1fc47c391321bbc7ed47a387b2067208cc11909c91afe62f8cd28cf707bc0f685eb1e4d18861b18e328bf716847db45e187763dda2acc101174d14b61df87a28a3b166440844e7879e3e1a26ed0730ab104be231812e865b019419642f782fa0bec78082f689b30f4c54a44bf8bde17f433f44bb87661d2a22fc1bd11e1114e0da90ea888f050478b443786de30021cac0ff1a650cee2d485ab0b4e2a1a186c5a90b5627aa177cfe713e5067e2ba857f09cd041e2dd855080db067c0838177021601b43be8e9885ab15c4871425d8ca2181a0cfc06d0efa439209bc04308850466549845e820f01b464c40e38676153a058c49b220501b608386b3026e1a9435886ab0b8602c4071806d0df6046473184bb0c423b8c70b8f5321f1046637d86b3077a1a943c486b10b861c9c08c811b1dc6106c26c904708762b246048eb282330bbc878811880db041c35986ab0bc202c409b810701c61acc1de86a50f121a2c34886b10d56170c396872700da3b8c7a984e3061a2d7420e82d50c0d01b639680b1026e041c07186b3077a1a943c486b10b86106c12e819f1bfe35141c7806d04ce42847ac425d883602c4083836f0e4e0d8c396813701c61acc1de86a50f121aac2e1830d05aa2b241648f150a3a417c0d140e38d660ef435287890d161ac435585c302fe2ff4249844f08a61f0c26c904509ba0e5439c84bb03ae2b24370874105920c24296825d097e099c1c780e31d610e5635983bd0d4a1e24822872706de0e5412e8437191a2b221cac4dd08662b246a28c090a3a21c212ec4dd077a3bcc60d826304ba2c52193cb1b10d9041e3be80b1026e041c19386c50d920acc2728395088e3dfc2fd8cb1040e31fa2fdc21d040a360a223c4e5072a170c273856b06de35441de825305f6065c6b44327864e04dc05885c3088e17865748c8e85ab1be416a444796c20ef436186570cba1c9439586b709ce1e242bc8b5d044d046608c8b14864f1cc41b1813718c202c42e18c9103da01ac0d1430d89ba110216ac1d70c55089e30382271e15041e2e18f0f16c20ef42818f250cbe2ff42738493089e114c2bc84a10946041c77983270d7e0b54396836309ba2d541868e5d03450c9e3678baf064d041e37d810705110c9e33d83bd0bf63bcc22385e1008e))) (q (q (ReplayFast.packedGroup 6 0x309c3a28731185507ce0008bed0d8e085c5e6405998b6015e0008c1d00ae13446174057985e07cc02b805915a608745f94057851e016431780030cc2182c01582f710a6214471e886700ae075c17c832715962b7c17e842d156a0bec55b42f985f2218a193c1d71c7a000c305802b04122e7c5dc82fd085a2bc459c82fb84a6203a0ebc74103ad015e5618057167d0bde001860b091d0a3e02c862f0006182c000802b18062f34566828f019600ac17e8aff04a6079c7728c2705f610b45a0428f843a2fb202cc00100b230720ffc03b0d0215fc2ba8bae83e730bc02780590193086c569404f80023072001c0010056013c6018c230c461b045e686b918420324566803b03be0b4410c8bed081a0bec6138003168104be1018ba081931ae461086c1018f086c5e6404f838a190c0278c510c461b0412e8bd7175a0804050c05915ad013e5b1839d0726013c0508b970412016458740a18406086c55f805988fa40ea02bc39d0726013e72b886280131d0c26d40038c1e10b40638e3d0bca0022000c327051e0164261802b0e861d040e28b290002187431f804f0c0e004c69281df0d460e741c586af04ce000c255881280071abc009856d17b6215c1a28bb104022b6441d8e111d6d00061478001095612b40018c5101e62c22001c00316520a3c00084ad05ed000e1478001095612b402c84c3005609546288b0d110a32cc3138b2f0a161b5a000cb2900b2130c0f9800101e6095458484f901422b9a000cb29051e0164224802b03fe1acc2918c5117ae00045968345175a080454e8ad68003184402b84f3025e207c40e800310ba38f440687a1000203242f182a70ce5148e59481ff0d6607cc17bc059089215fc2ba84e301430164224834505ee01042918b970436028455f45238082016422482090406028456142f795ea080c57841ff83e62ca402c84c3089215fc2ba86d50d7a07fc27c82f719662bc41048a9d15690bde1ce839316322b9c1038253163e3b9417b80b889f311242bf8575158907fe224857f0aea2c2402082531d86138a0f9cb29051e0164224802b0afe15d40f986bd03fe31445d68611100e0bf20ffc28f00562aa20f9c28f03e600c45948059098600ac31182550d4a2aa45eb8c5903fe2cb41a28bac83ff0a3c02c84c3005615b439f857b040207fc56b8bf7081a1e2c2a08c570a762d2c215852310122ac4410876909f12aa6319860f155107ce02b81f2963b15fc2ba86bc9027197c4c9415584a605540ec8e1101710a3e02c84491026303c58e828f18252c7658e8b29889201644ac4b1d963a19ac4098c0f0c3a1d0c1ce87410716071431f86070026077459486af04cd2ca64098c0f0c3a07143a087430c7e181c00981df03ba0d145cf804f00b2130c1ce856d110a2f241008acb21a238445c04b1d80b2215e224857f1d95204e02c84c3005618cc58e8b230dae204c42b8b29179209544028c1284ab1d0c31182550cfd2ca6015821904362fac565840d16c2195258ec65300b2112454e8acb04122e7c1a28958953b00ec050c05d01411b5e02b8f308d7b0d14271463b8c7e2562309cc3f01e61b5a306cea712b11506307861318ad05561298154864f016461742fd8062329a147c6a312b107c632f8b1c83af189c78982fd1fd61bf202cc02b00b2075c2a08bf3188e0874103821915a62ea45e9864f0d820a3c0f88c3f18820c9c594450b96c218cc74b41d780b2075c61d8c470c661c8c6228c0b1876183c0158727189a142c5a380cb0859142e3c586230e8a30fa258c03b05f605b484c8120891f00ac32a40598c76075c0158c3b1816183c2478b5f1d2e0162247cc0b03ae30ec247860d15a600b4307802b043612c45e9842b0d821ad471e8c3f1882214c43644b18afe15d42b6857b0412086c5d48bd31cd61b042f58c3f110a12c2247c63b0dfe075c224802b181630ec5f9860f040e19545d4885310a238f4406805916be01ac247821d153a2b4a247c02b073a0e2c2ba83930ada141c285848f21a200ec0b38df5168e10b462286271a9a077439d877d0d7a1b246478b811bfd183601d8c0b0c1e18ec015856d0af610342998c450caa214c4288e3d101a183402c8b4716be0bec6254bbd975a08145fb4b638d8230fa587cad90d822b0a3c5c0451c1d196e5fc821d15b1150661d81d78f16075c3638b0f0c3a1d0c3a081c50cb6181c5e98575089215ec37f854f11be15045af8201042e2ea477c8bf2961f1b1c0eb8c470e522fcc10b8bd2896312c436b478b8cae187401587430e820714466860683af2b4c224857f0aea121c3568b0f09d500ae0158b63182e191455284611c82075c3c58e2715a62fcc5d2c2051751130e2bf856d098a03cc261478b8ada15ec3c5402b974a075c0158c9918412e9601581d715a611b460e4b6383ae00ac6484aa781162a9c4dd4861a1ca26ec51c81b113d1132e6b489bb147206dc4e941d7805600ec0eb8287154a132c6448c208997075c552803b050e218403084cb16c62abc6074b6388ca30ea265c02b03ae2a9401d828703be188c0ec839310c201742ba805f035215fc2b6825309962e942328c51165a2d8c65b8b08974b32246074ae588fe1f120ebc46103ae0212557cb9f04062f220ebc86100c2075c5578ae1840e2ea2557c02b08c215b42bd8c8917e639042068aae83af) (ReplayFast.packedGroup 6 0x107c63a40318cbe0202015c037168900161dd87fa80070eec3d64001800630bc0008aa5000a18a40248f2e800b000400286290f1615b42bd853700922cca002c001000a01243148b32800b2fcc00080050902120c61d821d15a500160008aa507160e641848113182e001461d802b1cc6021410e8001182e193c1038abe80570e2c1cc83090226021461d8ac71cc6193c1048b9a800b0004552838b07320c240898085182e2fcc56986451749000e0008c170006193427680548007000c01880050ca600047318aa4800700c400180010c5215b42bd840d005500c600184ed000218a420c87430e82155c30684ed00023bcc23f8059000900b61018ba8800b000c0008005090a30ea002c00300de000455280491c8200b4276857f0aea00c4089800480630e2c1cc86fb061100b60008e410f8a000c314857b081a00ca002ce9d0105000e00180010062015c002802d0c861b640258c50805b000460b8c231842012c3228bcd04022e82002c057000200c400180051846012c0634005809e13b4000802d00022a9402b81c50c520974329800480af000401880030c52071456c8acd009601ca027c031000218a40e2804f00ae2b34039c6430145015e02780310002015c36c8bcd042e2fb202bc04f0ca62c1a018c0030002305c018804b15b2015c5fc865b040a31443228bb080af0004276802d88fe00b47794031889213b43a1800108321d04314860d17a6000460b803100ae08045d44057889213b431d8ad68063194c0008aa5000a334a001c4ed0002305c314857f0aea0714018804f00ae000c56b8ac301461384325807281472b0c56b825d00e7080c55f400380022194335839d0716013c13384ed000601bc0008c17154a012420c857f0aea0e642bd81c509c61a7c02e808d01b601f472d8eb9178e03b2001c00300df000423d903a80af00042768057182d013e2768001182e013c02bc6430c75013e27685750ada17540278001154a20c4276847f1de61e145728c17071615d41c98399005a12447d08e630e2a1c4c8688e1f00ba06a455340558c8e2562027c00109da11fc7798aa50c5210643a1857f073e15d42b681c5005a1b84731403180e619ac2768001182e00c402a86d900ae12440274055800213b423f8ef3005a2b940188c170c52071402a864300af18fc001405580e6124412e8bbc806301cc33584ed0ca600c4027c0010c5215fc2b6857b0f8a390457284c9160e079c019c78b1e5900c6329807309da000460b8451092100b60008629009215b42bd8abc80571e2c29b400580e60e741cf8393160e086c5e2400389da2562000c00309da013c018886300de032c0e2804f0062097430480050c860004001802b00aa303c016803280ab0714027803104ba182478f80050c86000403980030056015461b8e3d10a6086c583833117c618c432a40558002086c5e44031800a013c3218001000600ac0188c0f005a1844019c4ab00aa10aa018c001001308245d44005800201cc0278643000613b4249804f0c86000400184ed098615fc002825518a208245d888630ca201bc448828d02310016002804f0c8600040e28bd717b60824311825d172d001602786430836000400184ed09861d040e2821b040231445d680090ca23f62000c00309da130c000802b038a001430e8643180600c461184ab12b21d0c3a0863f1026181a018c0010c86300c30e800309da130c01587430e821cfc0e280f30d462bfc35b8c25095a30ac40986070c8219643168c28800b000c000802b000a300c5668c210062308c255803315fe015442c4033806600ec00184ed098615b40aa4033800230845e6812f000613b44ac800309da2c72018c0011806183c00184ed098600ac079825500122bfc5e6822f006212b442c88091c7a1e7c42980a3164a04bc1a28c250c5e1952002c0050066015c61f841b000613b426187430e820714311825504ba181c3248bdf04062ed202bc00309da130c0e280571826188c12a825d155d015e31780030056183c32a88531c7a21642bf85750ada15ec3094033800a106c00184ed09861d0c1ce8741072607146288c0f01e6188c12a8b0904ba181c5eb84ad175a192462a829f04e62822002c00500ae30ec0198c0a81972244050c28d033d00ce0198c410d32218a02ccba904062f4a019c0030956182c5d48635040e000c015803301963a2a019c02b0066032c01584270a422fcc2588b4680af0014001802b15ae2b7456584ab00ae20146a9885480af2b5c31a8631157e2b8c0378891104e2c1a002c0030056001456b8acb0c5e016456180a1156a015c42c40a180061a0427684c31966067a02cc0030d0219ac2768058800b000c340866b09da001402cc2a50d9d001661d862f0006198427684c300562f4c002886d10a22154433882100b22c8c6598afb095e13ca02cc68704da09f44318b9e800b01643138c3b000612ac317860b00563114002842700af38f402b4005882218bc3058661005621b44298e3d15b600140e14059987600ec00186810cd613b40ee805904a61b3a02cc03b03ba08bc30580030056016457d84af10da217c786405980760774117862f0c16000c01584ab1e1a217402bc8531009000e0008c2f00ae000c02c80a1184101663218acd090e1ab40ff8c248007015c61780030002016461081f303ae)) (q (ReplayFast.packedGroup 6 0x19c40aa442d80022dfa213c9930ce2254a12cc38b07261b0c363840a82ab1064609841b18461cfc7e688e718a211940aa86c918ba140c02c422d873a11aa0f8c5910a1e03dc3e141df841a07dc1078c808247000413040db9a2e348c1008c6e81b3358c0fe8d90806b00d4024cfcd11cd00d63408327006a09640f880490b52234c24088c70b120f340cf875880931a6412c876901b6118c2e18033119a0f7c06c80490836106424481df09161aac869808681b71a040f880d904b216a42c580db208208b206dc0d9124201242f7841b0036180401080db1c2e3844091841d8dfa2a4a06cc0350026008421783df01b20abc05b422d8b9a2104447875907ae0f4c4b240d981b217f434c842f07be05fc01280130042112c71a856d0b42048420e880b0bc208b4178441d87be170c73d86b300da21fc22840d981b222821b2c77d000907c601a811f009207c2157c77d1015077e20d84190d5e1222024c32711da16a4024858b03be13b42e686811082223c23f404980920edc35a86b1055e0dac04342af8d6a1ac412dc40b07be10ba0f3cd311aba080c69040498d6a1ac402481e71f46231a0f3c1e704b30c9c47641e78092077c34085a9079a1d640dd88931106229c14788bb11322362024c1df006a0c9c34081e7037a23fc48485890b520f343ac88f9075e1064449888311321d2c48086e9009214e20f3c6b50d62171c21788c700b607ca0efc32701e500d6193803501e71da447640598ed2265a01ac365083a106401a84270b4613fc88184c50d4a1aa46d48deb041e03cc6a74035914e06e401a86b10d6a11b47d188a0806b0d9400d801300b21aac01a846100ab020402a403580b21acc3558365114e10b40dc81bb06ca12942f78013006a353c0ef846308da40fc4504035883200d46e6820f1b3100d620d8615006a202471e87d910a6079c10786550c66367a0f3cde91b4a08e410681f7055e32ac12c8d7e80b30d9421690370ace106426385ef0836107402c86af1bd61af444285011b0101661b2841b1bc2229c20c8dd103ce11842338059195d079e1b28da9037610b46f684191ba2131c25285c70bde004c2388d4f03ba077c0f3825b08c611b41b58f7688e308e4106803503ee32bc4048d810fb23a9413682ae885b17bc009867d0d4a1a9c35486a31b5237ac10781dd1a9d0d9620e841909da0d9488184c70026008405988a70372118c23688a1056e0ee47dc43658b9611c41b2867d0cd60c9c34084830b4623b424288931106162c3a683af0766252c4968e11085912162d48681200e1d641eb86991261120e4948911121a162c1d9847da1b2401a238c3650d521a9433e866b064e11c402d847d09031da43b7898e88fb19ac33e836508e21a94354805b0902162c23e874c890313b420c841d0cd619f41b284710b46131404c86a50d52016c19388811112223c3e6848112be263c80b8be712dd120634085a908ff1d641e683d70d3225a223ec3ab0766253a238c3270d0224a448885a90ed2162c1d986990e9a245444083d71f810d9635486a50cd60c9c34085cb152e17240dc8881111e23b423688a10eb2021c1e98365118111b60dd88c688d7000413143318662231a063c2b1018d118e45381af115911461dd8404885f22b4216c1b3114110ae1f0842a80ab106c20c805514de11942368c9e88571dd47f643278ee20c9a02ac41b0832371402a8ddc884f107420c86ad0d46440a193c5c1064d10363b78c14866306d445643279f62106c00d841d00421a5427585e701b50c0e1f6902485fb1e9c05b900085f70f7c3aa42f98df62bba147c10d051d086e20d841f04350bde7ef8be08107197c041428f8832107c67d427d87da40ba133c2c507ce1e02132cd2d1a3e080463b425d87563f4212ac3af1c42226210dc5bf21e507fe1ed833c83e7229c0f3c8e7037222820ebc3df1ff9070e1f38620835316a454c419f9cea17320aec59b09fa3a1a0aac001170e31441078bda825f1bf439e41238066163a08cc3df1e65032e1b5823a818f0f7474f40a38b7201ce2ce85d680df159c6fa40338066118402cc01b0026020202bc3b91e4100ce20d841900de00cc21786c700ae01cc106805880e701bc20c841b006610bc2f785f70d8e015c4aa8c910036004c673807308ce08046be4073883208046bc40598066106c20c8c611a8d015e019841b0832366c2338da0809300940098419083e015c090403380de00cc3618048806701bc0198073014601644d140a3883610640ae806f00921ae43568b15196a1c843a98cb880e7106c20c815d0ed223b403983e100de012435c86ad162a1c843af4073883610640ae87690ede01bc4c7805980921ae458a872110e9015e29985a10239012620d8419097900ce20c841b19220164037805702ba01cc20d84190092371c21780570d8e14246d083f711a6231c211808711b21cbc01940498832106c2178057004a004c0108467009216642cd859d016a332c45388d319f2027c09188b30d721b1c58d830304c901ce20d84191942324402c806f00ae13f42da88d31ede108c46c406f883610640378ca1194a118c654406f88361064037846b08e2371a037c41b0832372c2338dda80b3106c20c895515a1015e20e841f0b9e17442c1405588e6328a027c2b31a91012e1db8876809316d470e40338832) (ReplayFast.packedGroup 6 0x1adc600460b9f461882132c2650c1635ac0fd8c928c433f3401183bb00220edc08e861d0c5a18844bb89051246073c07a86228c43071c0e286211a52073c15381e70c52071c0e489130ed20a7c34b89248c5b0edc1dd861d0046004408e81c50cbe18b44bb8905124626540e780f500ea319a316c1c50c42073c314891f11de01d4638462983722272310c621122d1876314890e8c2700a471283b70c26100430e462992b606e44794623838e07146718ce1040633aa0f3c1c7038a079a310c1b911ed187600880191f4601f2309c1c70396071404388b70c2603641a688bd0c2b1c9419f4613810e071c0e280d90d6e34e46ba81f71b2518461028d148c1f322c0fd8d628137004400c801f02fa02cc04d460d8392072c1dc87891aca0e82305c20d03ee321a304c011003201f2028c3b9002207240e2801f056e01443c446078ce21f22051c77b0145181609280f88c031d9c3b585e711d107fe0e381cb03fd14ae286852a8bfb0d341ab897a8a7b050429e45f78a9e154437f81251f9117be008801f016618f405b45e5929223cc07a890e8bc705f41ed83bb1c490c9615e83248bbf0a84839842c8baf00041ce822d04c21a9420e40898b76113c04445d185f21f1421b45cf858a3b3a2e4c2c506c20c222dacf750df915be2c887f08a8316747f4453b85523a52253c4a70fe90a261dd859d1eba0a246fa45338b86148e6ff8ee1083d007628d81450aa5005e00e801709610a26144803f128d142e16d90ac8a03113c08344fd84460294068900289f30dbc0b944f38a6e216c29944dd8b3a3fba26dc69d0d36096203dc07b00f2009a01fc08d007e004a26acdff07060652268c7110f311326331864904b1130e28785a70a89004e0098e008007004c00144c180262ba225fc01321fd12f60098c7a8963004c26042278026089a257c01316a9123e0098eb88917004c86d448780262dca242c0130de5120e009906a8903004c7cf447f80262f1a23cc013216511d600990b688e3004c794446f80262baa236c013151911ae0098e7288d3004c564439780260e5a233c0131d5d11960098bfa88c7004c604446180262e52217c013174510b60098b6480a7004c029442780261eda20fc0130f59107600984dc8517004c145441b80263f6220cc0130d190cc60098ad4865f004c81c432d8026392a193c01320790bf60098e4c851b004c196426b80263ac212dc0131d4d09660098606804f004c01342438b7a11e210dc50f014316443e14009801202845f9800104262dfa10bce2b0f39082e0008ae116ea084c0fe8b9a800f2f0400340a19876313436280a081d700040758ac704162aea075c001041a085c5ba40c98e560c1a050c009085a2f4c1058bf280cf19146aa400984b2019c016806700120284064406780ce2f4a050c26b0436021405080ea843701845bd40eb8aea0e4c0b5866880cf10b40fe8c4d00121c9c10d80670aea15ec5d48243193203ac60e424380c202140b58b7b0143096c6444067975215d41c9856f0cd2019c146832e8013028412c800915a6090c2ba839304d619a2121c21b187602845d480010a0211a4121846f10f23072121cad308ea30ba050c243189a02843598bd28143090c05042fba1ce1ffa050cbd312b20284431428f841e07dc5d6425b8aea15ec79f8553108d090e1218259843630ea121c001041e2dfa10dc731189907ce0008b9716de07ec56140eb908e3bf42a940e781ce03ac1c18df482ab0ed404f8e2c809b073c12140498026013404d4035806a06bc0da8a6a806b299c0dd8a7280273f34473801302aa22ea009c0130662012412d83270436237c0f9825911b2161c47684811c2200d42b385cd1c0e210475a88c082ab055412d81f311b2004c1988049064e086c46f850f04b2161c476848111321f0c44080ef111e2a643cd86ff11820f941b48e070272159c1a083851be900d6276825b009200d420d85dd1c21096e0098fcd11ce11b445341f3851e01220aac013118d012602480131a3500ce66d90bf1b6500961ee82b11c5d00861ef880a802700847d380128043004c15b877d00260ee47e6825b11cd004e00980331f9a07ca00dc7691fcd004e00d877d1f9a239c0aa80330026008405b842f0776009400981d70242112a0aac5a102fa00cc7e688e7085e0554302802500260bea00dc4ff003503ce10e821318f1036643780d90416083c0fb8d7281b303640fc902a806703cc00d803320661354703403381e6205419385f70c021c741b88033119a097e3be865f0e7503ce1938fcd11ce118c12f80f31f9a239c2318921116617bc30086fd0026077446c88bb039e1bbc3be8d6084bf004c01082fc84b316a42d3899e80ab0f843af401b806a106400d841b00aa421c2ef405580aa096400d85ef0c02106420f85a30bf6384420e425980363f34473803508363b7421740558066015208fc3dd056a101202ac055003501661dd825e80ab00d420d8edd0b1d006e7e688e708c2047c230841b0036004c20c8055097e377c6e78081119a119c656405580b2118400d801300aa109a02cc66b006a01643be86d080b3004c2f781dd1a9e006c23080811f9a239c193825900660162230c0350bfa17bc33f877d16a1096615a86c51cce32bc0fd8d8082ab00d420d89590a0613fc019895304b217f42f7867f1326))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc5c58b3511c60bfc2da420b838e19140f28367117902d605d82b7115e0ad445a817d0776188447485e5116e073c10583fb0806389432087690169082e05d82b7115e0ad445a85e5116e073c1dd81c70c0222f42f183db0416102436286428c03071c0e281e5069a345a2f2c3bb038e004400c81c5003e12fc03e889d06da12c410a872b0cbe3e0c46488bd00ea394205dc2a50176093445a44bf877e042c2f79000849b230c1d5824d07d2180438688e90c5e0f34305902f117a236c1a888008177230c05d8601049902ee05d824d9f9a185a05dc2a51186188c13682b91bf2233c2c983c102fa17fc2fc85f1038e180c0e585e501761aec363865f0cfe002425f824d07ca22f40f28d8b1b0212ac6bd40bb84e623a40e4862d06920d5c1a8864d116e02ec45e462d87920eac74a825d0ffa1ba44478ee911c606a437f87328bcb188c13682b9078209cc6fc88cf0b260a940e48019038a1b145bc85e5117a0f940d281390ef618b22f2c8e90c46230c1e483ab06a23a5412e87fd0ffe1ba444788830ef6238c2f281a903261bfc46a873911320dbc45b467f839207141e082688c5319ac1c8460f8ede1da44c540db838e071406d86290c1d19ce2428672808b219402285388cef144c2dd8459191919ce2d082fd1bf9038e78f80e2895f2a8c80a875c86731dec2d941d583aa12ba19ac339066a0e82037c06f1cf519a63fc86da8cc71c2c16683408cc3145411540478e6e011c39e465b8566388a32ac00f0016054a329c0ef031111be1b1846e8c530a94314411d8b3e04720aac59502a9075e1db81d68ca305fc629463b869e2a1a1a2c3450c7503ae0758c648c9b00045ff453d86d214f2324c039109d00762df801c802f003c00b426786c6099a323c5b10f45014e1c7805289a31dcc268422d871608b2322c00116d5190e0008b828c8300045c942db875a0b6a0dfc3b1037d08f61e7823c84f30f3c13c437786ee427231fc17f0ea909fe1e7827e8c7b2c4c706446f87c611ba25ec3bf097918ee3258676844f11a4113442786c6109a31ac36f1f41118e1e88c42873b072c2314053873a014a319c5130a0118c62dd907c8baf0f843ba902485f3088c5804271886e219417c414f8396071c0a74033806622bc0e381c9054a175c1c183b907823efc138462383ce230a2ebc01100460a9431188b50bae3de2311c623116918be7e6862d8bca230a311c2a503923f3460686168baf0f742eb862284e3244c4b381bb1f9a25aa019c033115d079e45181bb016b3f34471403380660aac46140338392071415283b90f12098433e82a504da071c008801f016a1df402d90ab00661a8c0f34033854a00cc66f82711b1918860e481cb0e7e0f841d0420f857a43220fbc62111e9079e0e381e703ee35b40fe8db083ef07dc1078d888c53071c0e280db03ee083463e460d8c1a026a311c3dd056218322fec5fd12e60d444b84621925e049c4b1461d9d0e04ec81884d30aa9185e45488e3036a230a309c36917a118463b4879a829f053c1b4833e8c17071c0e583690c2d18263bb85e68ba71dec2e945e5913a06f4471440d857a429a205c58b081909ce0bf873f07da389211cc1c703923efa04dc09b04720e0c0e381cb038a0db4183884d01b109be0e381c51a622a3c6cb42398472026c1ee83e107be0f147e685e504e625744a4892b128a256c1d782bd02f616c42c5876903ca1d2c2058881111e1fbc137875884e7179404d83dd07c218244bc827312d918261d985e51f9a08e404d83dd0c1225844b582bd039e0d3471884008c1317947e681e504e625dc3b482a7081708e404d81c71ada0ff46b581c7038a102a2f2cfcd0472026c1ee83db07c2071c0e2894d130225c44b1897f054e073c3b48d311a5a0ff4205c72b01b110062c58769097509ce0e381c5054e07940e78d148473100404d83e10efa102c11c8fa30366241a11cc40b0efa100404d82391f460f740d988f4847310043b4840b0b561df42c5809b07b60f7c1e28019004617943ab90070c123e8c0a68239036623ea11cc3af038e0af411c8d6d063e343a11cc17b038e0714139826f1a4234343fc8127111a23cc11c874c80671a04019827504e63362304c40b0efa182420045e588161df420085e50c133e8c0d988f68bcb026c1ed88bd112605ec04d83c5057a42bc7d181b311e5102e3be84010b16026c1ee83db07c20f7c1e281c7038a24ac4998943126a24bc1d985a90ed20af4110840b1102006c3a6893b0cd617943ac8893215e2e3c11c8be48bcb1a04791440b911e1fbc3ac8be504e62efa200cfcd01360f741ed83df078a256c4a0897f12d625dc377899b0efa0af40bd90af0fca10044918921120a049c1a7840583ca0c82200c1ab1f46241214cc2991ee104762838b108137026c1c5840b023a026c147c7310059047604d838b080900b60e381c5005a2f5c5b781fd172d00b60e381c5005a0a3c5c1409b823a182443d809b08023e8a04dc1c90396026c1d0411d8c161df47cd811d010d16963088c6c823b0eec1db811d038e0714132872f0b4a34a208ec11d1f4617943a281c7038a184c47b8faf05c6188a08ec01100463e8c7e6811d0c421872311cc7904023482310c1c50e8a33b411c8cf68c27184c11c816118f1184e0b08c948c1700a471286130c1610040e381c501b2) (q (ReplayFast.packedGroup 6 0x1bbc74d4327864e3bda22fc0fd03e510e620b84150b5a1fcc3cd414b858a052a1a3c44f020e2c5c61a85190a361aac1a381870872036a229c327105e1512217c6e90e9a19ac579442d905e14bc29344278b7216742ec441f89461224248803d00610ff62d7817b082e10542b783fc8837113c77f8c6287fb20bc1fe44198e1e3bba203cf7b0ac90ff620b8413025215121fbc5bf1f590fd62e08c10872f0b141b19063006635621aec24f016d0cc66e08cbf040a3622020c223070a0b2c131865b00820062196c6770b4205f4227832c865f19dc2dd85a102fa144c2a78eef065b116c0048d070942128c0084327882a105c3f840df8862167c08685fb01be3d8c28b8515004e029c03d865909250c7e32f850709250c2e034884485fb16e4170c1f71cf5039e2e1849b0b46036c0738393071639ec0098df481cf05f4073858283f70b8464b81fb1a690b860fc820518e10a3e1e08194851b0e3471440558eea0152008c0110ce50a2e0088532807f004401f407b802201ea144c011099109d600884da84e70044291426f80220a22009c0110025000e008800284cb00442604259802212f2113c011044d0936008848e84730044245420d8022121a100c011090907f60088cb083ef004424141f3802212020f3c01108fd077e00884788397004423a41c9802211c20e3c01108dd0716008846c834b00442354187802211a20aac011072d054e0088466829f0044232414d802218fa075c01108c1036e008842e81b3004421640c98022109a04dc011083d020e008828a80fb004420d405180221062019c011066100c6008832e805b0044196402780220c9a012c01105f9008e008828c803f004412c4019804e00460e280190022071c00f8023005a00c4012807d029900c6018802d003e071c0088019039600cc19f802502a6053c306807d01d500ce0168fcd004a054c019814f07ca0d72019c77d004500c600f81c7038a03643928022804b008c3b38024805b008c3b3809b00a2007c01680331b1e00c41c1809b07e2007c0e381c5005a036401181cb02a900ce018809b077a00ca018c01f038e071401680d900461cac04d80c907e2004400c88b70062007c0e381c501b6099417080830b49032600f81c7038a00b406c80230396032204dc09b1185055630a85fc8137007c0e381c5005a0364011809b07721adc3c4402d86de00b2041c0230ece01444614033897e079a016c08300461d9c0168025806608bc01240838046007c1478186805b008c398802d12e6008c3968155003e071c0e28d29010605ac0d282e30e4e0da468a8d011a5e0c7c4bd41a5803e071c0e28d2d1ad607f46d741878046007c1fe860c82ab008c00f81c7038a05b40a6402d8046007c0e381c5005a05363988d2881bf04742bc8e46805b0fc4311802302da05ac3988fcd003e00b41f880190c2e22dc1d280c701be17bc1c1824d0349037e0b6834900461d9c00f83c102aa37d43c483c50b0a19ac7ea40c7831e06441c180bb8ace39ea028c2ad0065009600f809b11860ab44574023803e02ec7d18011003201f400f80bb01360ee43c4867d039217fc2fc85f10022180c0118eb700b620f41ee82388047009405d801f01360ee4203805100b6007c04d81c5038e037c06383b90f12264400c8023029a071c0c381df041a1a8c6348c8504ea07da0c3c1c7038a33fc635815f0336269a06fc0df040208346684025803e02ec04380bb06e2007c0e380110032071401290ce8107007c0e381c519c633bc0fe8cf4804b007c05d809b07721e240e485ff0bf217c40e380110046180c35186b9004a020c0f9860d07be014441e802f09ca3afc78488490e5e3e5427b40838022006404140bb918602ec15683f7006502ee0c384531f9a02ea0c3c01f04de054c1fa88c282a7007c6c7414f830e054c4bd40bb829e007c0e38019038a02ec43a87291a522ae478d415386aa23f20a7c01f038e006401181c508a615dc7e680bb029e09cc1c1902502ae054c31b830b02d61ca4694430b803e071c0e280d90e420c2c2fe8d2308be33ca139c14f0032008c139901f02ad15de7e684530176095c30b445f838a0c2c2bb82e31f9a117a2bbc01f038e35ac0fc8d9488bf25cc3b7897688a7007c6d644038e1e2c2a1fdc3d71c090d761fd835c87ff1e5c639830a829f0f9c0a741c9803e07240e28f1d01350fee1fd894106ba114c0d88904829f39fc3888d05029d0fee229845e86bb24dc229898686330c646bb8d3f03f63272182c1f91b110bfe6e08d7703fa34fa17dc6711db63f9a105c2fb07f107fe1d98fe70ce23e220c3c35106ba23ea0aac17d0782389205dc60f134102d62c58f99113102ce2cc85b90a3a1b242ea4029910e22343ef87951fb9007e0e380110396071400f80bb056a0adc45a88af016a228c059802902aa22dc0e78601117a0f6c0ff833f0efa3f3438888e311d21da46638d3f030e0c643248cec82ab02ec3be80bb056e22bc1db80290396071418386e9016a228c18280ef02aa233c15a88b50bfe17e42f881c70c0610241ed83e107be22f447488a9107a07941058cd91aee066c18c86491a19082e3b48ff311c500a605d82b70022007c05a80b3114622bc15a88b507f60ffc2018029039e0db445b40298be2180c0e2820b1c4a05fc2bb802917222bb44548745030e) (ReplayFast.packedGroup 6 0x6c44f380a305c50bf61df8f5d0b3a2b0408a82fd166218f47af42fd87ca0bf40468f1087eb0b8c7c782e31e920fd422889d1137228744fd82e30356279c2dc8f75149e1ee42388a4888a327444dc81ab13ce0f7c17183b71f210fd617189d1137206ac4f383df07723e42171ca5505c6121c51b82fb836a279c0de89b90b8a381c51581a7141a06ec4e8876f07560fd44fd822105520bec50e90cb0696293c74a902108d21ffc04c8a490f9619c480b43f58b8a381c5158257024a21cc1f68e4f149e114450e889911021f8c41b86ff07e9114676a9001011a079a171ca5505c628342288a37092706d4249404180fa0102228c2e3141a29541ee84a108a20dc44dc81b3092512864e881af0927069c4f342e394aa295c1eb8487146e1db40da81bb037a279c4e889b90b160eac24789fb04420aa417d8a1d208228ac86582bd0696293c74a825d204204343ff80990f962cec171823e85f740043d3809905f62922247c1bd137206ec4e881b513ce1db47278a4f091628748208a2b0556432a245ced51c2240040858569014a079c05d838d01da07ca243ca55090e27443be8fa300b626e40d989e6890f1df40dc8fa313711216383822682ab17043b0870702a912061b78bb688f3134451544718b36142431c446f814e079a21cc1a714190c2e18586ca885b21d434a8707097201f4113865d0d9507667f98a48808b076479b8044820b04147234413856e2a520aec15d1491022604480088007000c24081b9037606bc462889f1156205446e85a7085a1dd412b8637024a104a216c00302f212042c681bb118a06bc45581b9113e205446e842d11d610e482088be88271bfc209442d890210b40018481035e2c9c45544178e261c2400f41a5830e069220ac36710f5104e001859702f2105c20984150a9111b62cf846c88cb113c24d84fb169101ee09980a500f504661ef85bf08ca04620c5c13d0835045e0c58117012200fc04d806907ed110e22d841b814e02b400c441188b6041a1bdc193070640ba193c34b04a9037e28380de84cb02340b88bef006e00620afc7570eb21bfc340841a812316fc28985a102fa068c6ff84d500620e4c04840e7a1721224219818680bf033c073400380062294221848111ba099444f876900be22ac81783830326235c0af83251171017e2c587690b52105c20a817b036a1fd43f888c506e22104440889306f605dc0b985cd200e2124225803700be04d4340856b0b46006446880a509da006c2778c6312a1099646e84870ed206cc2d488ab0b7e0f7c08c83fd1cf6235c0a2815f1172099408a80da84cb16fc1ef8ee107fa235c0af88b9038a234408c858b0822104c2258327011a13bc13288cb008600dc227806d1b9111560ed849b09fe1d04004811d004e10c422a4465807e39ea229ced501b5025604a847a888722940018fcd11d6110c229899d0bae2622229c453130a10ac3ba89030366120c49f44538bae2312221cfcd11ca06d446e88ab04fa06f444f44078efa0adc02d43258276042c27c415b9fce0aa470941038a360514081853082531a3c1214003914a000c0ad8129090223140da876f1156410445f8325164e23aa193c411082a173473e8843116220641e0901309690c962d6841708261c14832879a82533f344728325089602641938411082a169c4688129096a20642158843085a1732094c4ef11963f2c475842d02521bfc1b8825e864b0dec7e688e5021a042c07783270b4e0c9446b8411082e104c2938825105a150c37f840708ca22e2203c7670ede1da449c863713190dee085810d1f9a239446b88b902be10ac21643279f9a162c23c432582f606d4193415b800612040ad8921064a06d4462432582b6043445581930abe0c920adc48102b6235c45587a71172057c3b3876f085a0ccc462415b890205ec2d387a711ae056c45c43279306056c4ba4325a0420e14053855903ce00641c18bef034108ae1f480d90341057e2c8846482b7104420b84150b221bbc20340038006227a094c5a7082e104c2a183270f220dec5034003864a04a4001890b0256246c1f28c3c80071204192815b025204ac00181bd024a24e44be83e50f550176221822a8007049409480030fee22aa001c12500ba000c861893c80bb01a402e815f08263292216c76911d50c960ad8481064a114c0de88ab118a10b446b44438a2e036a192c453091e242c2c5846f124e171420984170b4e151441a87ed0eea4144221891b0dfe0c9c1bd832503ae2462237c46f08e1114e2d3817b0b16114a23dc0251e0911e62c98998885b0eec1ef828a87fb0eec1ef827282b73f3447283fd0822056c60383fd02b6148429f841308f6306423c842d159d11ee1fe815b082611ec216c5870822105c209815f02c210b4261447b983211ec567447980c616042ab415b8b0e16b4208841708f2114c412815a88ff1df40eb43fd87fa22ac23f88eb090a122a247c1bd1239122e7e688e5090f06f44624485914a120e0eb833288ff11fc240cfcd11c911fe23f88ea82b7056c293447f837a1dd4462423783ca08da23cc417082a16b43fa4327882e104c19344758ef63dba238c5ad08a511be0bc88a488a7105c209845288db126c683851303060604235813f08b63eb2235c02d003210f429a44698abe119e1f6814e88cb104420b889908c3))) (q (q (ReplayFast.packedGroup 6 0xabc27684ef02be28c2247c475072b38441ca90010ad2029400c813f08210abe2d480b481230abc203809088a7289c2068a188123123c048876708a606f43b683031379114e3b3809b060628ea04dc751097d024624782af1bf2026c0de89b50b12114c81a89af078216fc6ff81a301220e3c0a28149136e0ccc00c80ab1daa063c4d686ef01de0af41a58fc488a7114c4d68117136e37e44da8589206a26bc1a584dc822f0f042d0828f022e37d226ed035135e0af41e085bf0dde3f140778df5031e15a405280ab01b600c4076838d1cf5026e4d8809b206a288c2df8dff034602441c78a35066600c476a840d1429026e81a8a2313620f0406a84530136285426dca35081b0d3c20640918f4a0242268c50302bd13260818ed50392036c0a48031098309ac19944538206114a25fc76f0ed228ea247c2af08ea10ca046c475206204ec2aa801d1dda01a42b48019011a0a3a219d02f071a40c409d80cf03e6117c80742af834e020c6b490352062402413e8433138627244e389d5055607943b68d85206a271c818813b068e0abc393836f2182271486589ce8867020c6b49031205e0f141c78383027609f481a85bf0376288c5028a3b03ca16a4247843306920dbc50a82bd0ed23f8451a8ef50dfe3eaa219c17502e60abc01c865f209a1b7439d8f130e26072c1348eb70a06113c11384330911123e81a8a23206204ec24782af068f140c1a3448f8ece04ec1a4872706de430450a848f14690abe0ba817300722f02041c3df055d0156041868f00a90b5634082d4897b02ac00c41058a2e041225ac771097221d434a870700fa1b32250c3e904460f0423a806f045603640f385731bfd01be09880fd00dd12661ef84938efa3fb2193ce15112909d613a8326891f0af47f04487845615c407e86648907064c34a877107062e7223cc4ff035911d61e086e288e338ac44c446f814a15a40f981e701d90ac615a8fa4823f0dc408f40cb8562032a217c499085d07be0f785f50bd61bf439a44698b86157c2d1805f1a8a11bc26a4397877a05fc162813907ca40cc5e7824d072d094610e907a8497092c12883a088a3159c598443f821605ca078c7411cc9000e00180f08873000c40b442f800617a2216c0031095109e0018786882708940fb422d8772104a057c6f50df2061a027c3e902fe19f41de822305662a440278b21045a02bc0288b8d0bbd00be017851701d50c7e218831e85b7220c85e82db1d250fd61e0828a85b7156c16d42f985660be217ec2b304460f041f4817f15222c8462780510542177c06980cd05fa2e321f9c0d920f10cce2518f50864f1c7c58542fd8ada096217dc2bd1f510b8e1eb90d6842f1df402d420b885e1d2a0ecc4ed035b1dc4216415d87c21dd47fe40b382ba076452a80b30c12295a059c0b303b21dec52a40b3835a28dc1e6876b03b22954059815d05c60a941598a0d041626e47c5851d1456293c1a885912196097450e86e91dbe0dbc0238a40841706b451b81d914aa06dc77489d083b306b451b80b302ba0bec52b848f087106b605982b705c502ce0d68a3703b229543bd815d05c60a9410586091f1602cc52b8a2b149e1dac1e68217147a0c9c50e421787ea176a105c9fb0766057417182a5137206dc4e884270a121ad452482fd017a287452b83590ed60f3410541d9946e0b8c24982b8835b27ec0ae81ad14aa16e4137877f1eea27440eb8a4f143a1ee40ec41ad93f606b44e88179037226e41b8815d07be0ecc17182a5056a1df45068f7703ae08841c28a1d039e39a451581e5069a139c3408217017a1da452b42179aee19ec69f41ed8eea120a0d6c3bb13f6057417182b50efa28340eb8f83143a0ccc73b8a2b039e295c0f287691a4206ae80481ed00d61fda0aec1ab13ce0b8c152815d14ae10fc10b8451146e06d40d683cb14aa274451e8e4f143a293c1f9825488a3085c0ae8a570356279c1dc846914aa06bc228446987c2403210bc15d14ae279c10b8a37036a06b452a854113a1085e4fd815d14ae0f840d589e708561dd44e8900b035e085c50e443f82ba295c0d5876708d228dc1f08fb5087d11a63b3815d14ae279c0da81ad14aa13744e8443f93f6057452b81ab087e114621589d0887f1d9c0d5815d14ae0f848058a1d13ce06bc10bca550b6e3dd47f48a4f0b361ee4524415d8356279c17182a507b210fc2288469146e06d452a8a3d143a05747278a4f06ae09520aec1ab087e279c2348a37036a295451e8a1d075611441ec82e3054a27ec10b8a2b06960fe43ff88831fce057210bc9fb13ce11a451b81b514aa11440d582e30ef60da42ed86c70a121cec52486ff042e3f9a234c2e3056e11a451581ab087e11441b889fb07761df4204838d20fe287473b81cf069a34fa234c1ab087e0eec3be8f5a88a310fc3b4876b14aa3e3c51b443f93ce27440d68a37035e141452a43f593f6274417186c10a12292405c8671199d06ae4f389b9036228dc0d589d103663e3c52a43f3869611e2171c2e31f8611441fa8a3705c627440d689e70b7218247c58a5714561dac1f98a1d06960af47f0846887e727441fa8a37035a279c22882e30b720fd451b860914ae1dac1b782e307ea28dc76f877b0ba629042e8843f1492293c2118db507e63672228c451137111a623a8a4e88a30fd451b81b713a2) (ReplayFast.packedGroup 6 0x1df41869035033202442c481b9099e1da426e89fe89c31da44ea44cf837201fc3be830d03ae40d42df819901221624267805b07fa0a940fd84e1044213742d484eb83fe39f427781cf142d13864f889ef081a27e2267c1b900fe0c343be81d7206a02444e289c7138227541d782bd079e088400d888118921fba186c09100fe0c3421a87690b52133c2c784ef1cfa26a2186c09100fe16240d989eb13ae0c3400d8769111620ac267858f09de173226ec22100fe27544f58a2f0bc20ecc2df83cf06da0ff4510837314a5133e26781fb987207ea26ac4ef13e90c3e1108f7283f7113c2818bfd061e07ea11bc355046d133e38b832c85e31f1c17844918b02061a196c36704bd01fe03f8491037a26d2008c17d0b420cb418082cd0292128c008409784d6025a22fc10908bd01fe252807e86630f04198430182fa42d2179c30105e510fe1b5843e80ab17cc02a441f8e821982094c771025105761db815c80ff124403f84ef037a107c4d94491946601fc20f84ef1461107e872807f09da113c32f8bfd083e124441c441f8b7e113c32f84e3083e41da14cc22105310c0e1d3853a82b70eac0ad407fa1ca01fc04884bf068d01fe81a807f06050dce377834f057a03dc2b14299876205e415e8298868f0d1c0de8a3314761d8c4f94347937a26a43b189b4852737fc1c784dd09a907d678a86f9003d01fe03f844f03e907ee747907680ff15cc1b9807f03eb2ff428183471d1e0c3c61a407f8ece00241b985bb012213ac80f81f516fa337487b905500fe0fbc2a885df0ad215e42be85130dca20fc1e183a1052e0a4c2a484e083eb13ac80f876702fe07d427684cf03f5136e1d78a8a83f700240488d69216a162c2f184da83eb176427580d503ea1a2c067901f0ece02446b480110a8907d61b985bb09c215942bc85d9012207d40fd44eba1ca0dcc2dd80911bfe0e0c2f486b109d63a842f245e98b7637fc1c183730122385c27185e589462cdc6b443478cbe0d1c5fe45df8e4e15522b2c7271dfd15162c585e50a8a159450b85df136517966d185e38a3e16a42e68843110614c40de8cc513550dce2278e430bb202441b981fb83f602145ab45df881a28fa0fdc731010a3d9c0fd40118cee004226dc5df1446285426d89b08bbf06f44d589af135a432c4db45d981220ae2020c223008107d62dd8e4303ea041a2eac7691489174e3098c3289cb0b3c27241f59c8607d2166c7431db107a609a8500809303cc65f404183d2010402483a080830b340f580408b6b16f43b2457b94ca06cc54143319d76036201ec03d007214d20fdc1fb0b6a08441028d1883f707ec6b842ff85fe0c16182820704263482128c33104a232741048d76860b0c146ae41818afa15ea072c18101c916e62dd865f0a06113c36986d521721a4403e412f8dba04ba2dbcfc7031d16d60fd8c7e8b4b3b1c03283ea8b37337487b81208af715ec37283a08b3315fc6318008812f006406c8096866708941994491891200f424840eb893e03aa12dc25b1e89160637c865d0e7915de09d9031049a13e21a3c5031e0e0d1a2b9c08500d9159651284ef144d156e1b48428882f4304389841688cb126c27f84e081cf13fc2dd844f0cbe039c232454589de15121a3c503089e16ec1a38031019e36e22abc02d0a6d02a606d80a8893f06045a640a9893e02a400c454f86ae0d4450945498d921b0c5ab4545948e114c4da414b86c6052a299c34b145114c651a8899142913ee27d8a628a4715a46a544fb9f262e6224fc4fb0031009624f802484a3094419842f380020bca26cc3cd07ae1362290c4590e26155228ec5190aa509a60008268882f144c100841708762e9a27dc26b1e9d13762b58096897b0b2c19e446d8a321b9a196c513065a041a09ac13f0269036605284bc813716fc1f48dff1cf6051406c40918122171c04d8c8f1f4e2a9a22bc1e52129080e289859f0c35057e2dd846c8137024404d815f21ca1df47bc409b82be080c3b38f790ede026c8138a3a87d7116c2aa42038782057c08f820301220f040af83eb036a28ec1ec8df91466064c51a830d091e137450a42038122277c04883c102be0fac4f5819313ca37e44f1830d056611d4111848f13b60eac37788991102221c445888f0fbe20ac0d486ff0a2a163c27d845713ba05041f183690852080c1a0451589de39e21f5c2b3044616f41f586970d421d9438c8b3c84070aec10144fb88ea0f041e982bd0eae1bfc22b82031bea063c2b48567014a154c09ac1350031080e1e080ef01fa0bac00c81cd014a09820afc09102be080c27d805709cf1da421a420382be139c04884fb04060e564ec81b31355080e04884fb02be37e428b839509de163c15b822d0efa080a1cac09109f6141404884fb02be015c28a830d056e08b43be880b010e0f141a4851d036626dc4d782bd137a144c2dd83948a3b27740f28c331b09145e4da81b313c5080e32f8c331b5a37bc1018d848a2b0c3405a4505935a06cc4ed44fb9f4e057a27bc13501fa05ca273c2b71f29139613583a0872b0cb42fb415f82be1dbc0af87670136407451d415f8122439423a8395012243941e081931bf2407c186815f147606d44f5415f89ca06d41e689e513c6276c44c8881111e0abc27684ef02be2782272ca05146628d450a89df07aa137644c8881111e)) (q (ReplayFast.packedGroup 6 0x1bec2cf811b0a6e107c5db8001015201747a9845d044d0bce529879b14510a26778817683fb02fc82141a98cbe1bec2cf843116d21ccc24486750cf207f20a4c4ff01b6110c7878ee30cf20a2200bc3f10b161dbc0a483e5037a35a42859035077e0d8c16280b30a92169c4de81a909da1734421888308161ba42e1908b002e036c6ff41a9a06a02cc1b181bd13560fc46b4876f0352220c17984e3081506a62d383c9089a26dc1f28893105e1d640d486810dfe170c6ac8dff1dc2049406784c304b10bce81a80b3037a0fc46b4844d136e143c1628363077e26ac1f283ab0ede162c0bf87cb0a5e220c2b2840b0dd20c447c68307135203bc17981cd044219c4293823f136a108404c85a3093a1312271c6e9062233120a4c149037a26ba0a4cb270a160fc40de8d69135626f4271876f0bde1ba42058881111e1844059805b02060dd40a445ef869211344db801720c20524059879b0e0a22543c885ef14e1052602d81490389138e1d5876f09c6024405982ab0be5138e1f88d69037a0eac3b789a9198a056c2f989b5016607141ba8103029305240e444438b4616fc24d80db0722110c271450b837a26b2103c17f0e7e0fb405e863710e6081c12b42d98b2e0eb404f850b1fce220444587ef0f260b62266c2bd079e42bc266446b8b3e11aa285c671013e41bc7f34337a0b60902170c13320090b6e1d788830a150b5e1f282e0852f3ffc16b87490481087616d87fe84130e146a040ed870a03b2005c00f0016055a103c297066d08161048205040e087464142059b0e081465e42099b7e326c1048d748bf3073c53a45e58b5a1792165c3691cd1040616581011f79118e3ce88950fce118a2fbc2e3112517d61ec812d0e0a3b04836437d9f0a225a1b0c3610b390cae2d883d7025a1c14836832b112e0df47c245f3879a2002141c3510505167616290828673167419c45f19f9a26ea2f7c1250391178633885e11fcd17a67688fe68bc32bdc44442dd85ba3d32118c2310ff117661c38229166d15ee32e801e8a8b1f543f382368287050c2a281bd146515162a2851703da17622b2c58b217915263b885488ac71e6c09585628a2f145c0a18a4c8a2f1da40de81430a2e2aac2b28aa108fe050c2bd45178a8a050c2f08a3308fe145a2f0c14300b602cc50c863b144e0cb451945d98286145a2a2c1430a89139e1db8f828287050c3b384e70bce43947e584e6880b0af42024549858a0f9c3888363065215222b9c2a720a5139e0a185730bb2139c2f084be8bcb04ac3828e188bc7088415e83ad039e101415390df0fc917860a1876700b60eec0eb8f83016617843b48a2113fe181c52945e187760f7c2d08c5f166218f40d045df910237dc44345d9828615f60dc84e08ae7050c3b384e7004212fa188c3bd02fe0f941b182c51f1a422c1838bcf17960bcc019831089cf139c0a1c1bd02850bde3b882f684e70f0413941438ae62c9c0a1457380b606cc2b981430d2a29fc3b88bb302a229ec0958d128ae73f2c0a144c183e228d2202c3cf0809104e3988d5084e70fb42e2827280ff08a403f4123877a088c0918650828706f40a1431188260c421a3c3a5055a073c846830d86fa0b920a1c30d028628ea029c61f00a5050e2b9814300b60c3405981b3155a277c2608a15077e113451a82ef068e2204276888f105a170c0d3879b140a288c1eb83e50eb237fc73d868116620494261c5dd0892130a260c30d00b602cc0a185730366277c31d8a2307ca0d1c0f884ed09de28d451885c30cbe3b846ff8e7b019e07dc015847a8287016c1868aad0ae6016c05981b313be176450a82fd140a0f5c2e181430eae22542268791146a15f470c41438dfe1c145118363058a0f946ac8e53028e050c0fb80db098117660d989df0c7607c45118a3507eb0f941fa457d824a04ac73d83e5144515ce6b4830d861a1594510877d03ae10d22b2c05b0a0a02cc1dd843507be07c41458a52880b0d54202450583722752186c30d0aca016c059850508fe016c059857d0a0a0f7c1dd877d1f0615ca2bec79b0c76224c87389ee8ae7284c0f8828b14510ff64208843111e220c3cd83fc8acb016c05984070a09158e3828f9c8a0b06cc1dd85650c4a275c44088890ce2223c3e6879b13ba0f6c2b1850506bf0d7c80d4563876607c42b189e5056a317c1ca8099203115960d982b70ac63e542824563877618ec54a89dc865b0eec7f8430d8aca158c04585a90372270473e8fe709de22040d389cb111e0c343cd83d7138e1d5c37f832c8acb0adc1dc808b07be3e6a2b1c05b0165152639d8341067e195c1cd454583722732229c3a7074a27ba10bc2b5042d016e02d81a708a514ee3b489ea89d71da451044dd8ed228ba229c05b01160d9487243fd9fce27c203fc3e31d510106000804080b701fc2eb805a85030f3c140405b87fa016c52643fd80b601fc28b89b5206a16fc0dc89cd07fa291c3b4847f08a50a060f2828089ab1254180405b80b601fc18689ab0366276450885bf206a0ff43b48a0314161034267c47f14010c364d581b91385016e267805b03f71da44de405b899e01fc3be830d03ae40d42df809109ba016c1fe82a503f613542d489bc89ab135411084ea89ab135452f80b514c113764d4822107663f9c4de89af135a269444083d7057a05e43f744cf80fe) (ReplayFast.packedGroup 6 0xefc0be82c507c6071c2e4415786de042c22587a7211233242ce8157087d03ce70584bb14cd002e005907104a20b1c0358156809303cc0248c9c81e703cc66a8d3e81e708440798d5c80ff060c03f41f9a0021e9c664908902ad019e6de8d5b042607e46f780671b09047624d811c8593115405940eb8b76126c075429b80020c1a0cfcb5b0536067c5a941c79df6071a14dc61916b509461288d250631091e0738017048e439212cc20d031d091e0ae83b7048e14fc0458435089a26dc3b4877d1f063a3408789ae848f171c55390e502ba0edc0d985a7089a27ac4f2853b0efa143c7c1856313b9067e2f685eb0e39061e3be84e681ff1cfc2e084e881cf02cc01ac03501fe039c0cf81af094a016c8278091030e06942704187812206bc252805b06d60edc3be81a51f2a10242c089c1054a0e34110867103fe174c0e68b670d76061a0cfc4a500b6413c1b58589076e03fc00b8091033e27ac1eb8769137e05e41da89d70c4a088404f824682530884094424791161e4c329812883bb1da44ff41299fce0ecc3388128833f024425281a500b5039e01a801703ba067c0d780e7139a02440d2419f83ba016c2d58035076e03fc00b85c7012206cc5538e3715fa26a42d180a7044237d412c819f137a1da42dd84ff0936116c1c48ee30d0202fc15383fa8487126c27f85bb08ca0e2422c8203804e0e420eec035002e07744f180e781220dac3d380e68353195c35786bb1be6007a0c3c25105fe2d6484040e78efa16041018f150b7613fc07381a9030e43dc8258465088a116401384c683bb00d41db80170b8e016c1b685d70efa3e547c182b7154e27ac71b876900b6171c553837503ba02142dd84ff093630cc1c486af04a1077632f85811b7a30cc0ee8304833f0edc39f83e10ef216f420782f1081100d601a80b28253220444487ef0f9a0aec5c28246806b067c07f801702521dbc0948243036a024402d829b0c2606ec01a8a6906a2056a14dc0912002275c04c85e0825304a425f81291502090c4ef8e9907aa04a43c7809105de28ec51a88811116223c41584d10a2a28c2121ca3303eb06d44f141db84420a9c7fa415f8b76076c1cf815e82533c543b8870f0252090c34481f5003e197439941a38ee2068a0cfc0171a4d03fe50080ff002e07b47d381ed034a067a0f6c9d9036a28120d4c4ff06de3c54248886a834b0edc1b7810b0926431422541a386de04a424682430d1207d202cce110ada042c0be836b076e0f6c1628059049603120cfc9d9035e270a0b3d08f011e0d7207fc017072900ee0cf879a802f00ec267803b002e281201dc03b002e285407f8fcb09d503fe07f803b002e28541ef877d06e23ddc1c28e69142606ac0f28d8481ff03fc01d8017029207b450a40ff8076005c50a80ff0292017e2e183bb03a6017c8244149935a06e44e241138b86218c1a2846481ff145c4d640a986323d9c128406d86de042c80090d508cd00ee593847f002e28ec3b4801702920c942e1836f007602441de8397016601b451a8a230e0a1e6c449889511061e447058a710dd204945c481a3073a0934184406d877a0dbc0898be90df602a431a8bb7171217441c682c90a06069201dc3d706de05e400b89f3076208840d4806d0aee02cc2e18e0714461e6c44988830f06100415d86e907fe00ec0a78383061203fc0b381c8835327cc2bb80b30b8606a451982ef1102381c447879b144506a62bb80b304420ec42e183d706de05e47038a230e0a1e6c449889511061e0c3c88a970cd606a451a850f14e2150c0928315063611240d18d7705361192192c47f1392075e1b7810b2002075c86a839c83af0efc1b7848b20fd052600b81490ece075c00b84bf029311fc4d8847f02860c946b48375029216a40a180b3089a071451a850f0ac6288c1f2836306150ff602e904283fb1a040fe432588fe28ea0a4cf15020616fc0a443118232016a185cee7205904662d18849023206520d4c4ff0936170c0bf81550352410c1858edc84eb026431441db89fe076c2cc81558d22126c20f8187004e10ec82341538202054a087c7050f363dac53840178376005c0878a0113861dbc3d383251c22122c50480b30ace27b47f38e071102280c447879b164e2842087c1bb002e055404880b3021e271423a827508ce288213ac3ab0ede410408d8a12821f06ec245831113aa21cc1f6836f021e053c1268b8909021bd413a431183760eac3b78397138e0244059811b8556046a0aac1bb002e05544f789c50ede0c445108b7708d228642a7815a86231dbc1e485a908d228643388fe711022224445888f0f9a20ac80b8099208240845098a1b0c22145405984d1142d055600b83f106de055418887a702164004708858b0ace0ff4144c2891bfd0ff680080990f4e0e341f6895713fe147c52686e921f90c460dd8b2713a9055600b836f0b521db418885770166055408590011c2202642b38e0708160ff470885671c0e40042c5836f086e02bc2e6908906de13b475f85dd1de22acc721806d04a110de4ab90610739102e1d590e113ee289c110861111261f2c441823f1786102a0aac1bb0aee02cc1d589c105520552188c3ab03761e9c4e082a90aee02cc0aac76d0376170c70389c702370d442f9410f87da0554240810f08cd02a627f85c306de05fc089843717d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0da8f0513c6276c31280990ce222243e690fb009900a60038d370166003419d800b036a278c4ed89e50a1e18943778671016a22044438829094e14941bf84ad21f64172003c00d000e27cc00ec1b513ad001e05b855f0b4600340058029093613fc0f080ed142a007451a815f01be04342af81cf1ab6001c0b8817708260da439680fb00d60bd200eca15113222243e688870fbe220444786ef075a16ac2af81cf005e02640538573140a2c1451d83d9003a1d5a076c02901d9007637f801d144602f61a682e6805f28540e783ad0b4640847b281950a6228d407783850706221c37787df05d60af45118a9f017900a60da800d001602dc27f849b13b60e9c2af85a302fa43ec0e783570052026408089e5021a03fc2b88155005e0e2207fc58b036a03fc4f583cd04ba1ba47964101874e226412a888906f23eea014d0211eca279407786ef00522262076c00d13bd02de0068e9880870a9c3d4403b8266040200ec36906860f8c1708018801b2c9c00682850076007400680b306f604ec3198043160643d2021c01d001a02cc28985bf027615445ec903109a6425c15c8da28077003400e817f059100de15e834b0c09006e08685a11dd614d437b8136801b006c00e803b204242240c983850ab20e2c1c1810d0b4224840d3814d001a010c01b82390a721cb484b82b91b5900ee234801b81da04e400d8179007602e40058111016e027c3be8ccc816f28641ef83711f4a1df415a8f77016e0e141654139801628840a9819e816f289c05b8a088223006c01d819f037628cc1778881111e1e6c8208a22803700ec4e689d5003622044478138807700ec076c9c1001627bc0dd89f306e21df47bb838507be3e9415a89ed1cd203b44f8403b80760444276800b1f4a1df415a801721ba06460e78d5a822300ec00e817f00160dc47d2877d056a3ddc00b838b0b8613fc0aa904300ba36dc86e8d4f02221fa20a9c3df06e23e943be82b51eee28441c28e69145e03b60d584568077002c0cf803b139228540bc85c317ce381c50280b7026100ee01d84ed0016136c2c5801d02fe06ec09c8893110612ec10586e9001203b42e1815507f904e63cd88f08077162c00e819109761ba4076803b02720f940a941918b16169c7cc41318376288a07dc1691e5903b6088843d0a71031e110817905b1007659380fb034e005c063801d13f2291c5058499146a056c8208532818f08a407d81a701da02cc00e800fa06204ec219800f0212099406340eda082143c00b8587055e0ebc44c86ef1102221c444888f10521f343cd85251406289c4f884ad09564062073ce0702720da4073856702120b4c0c8406f8abe01bc09883f303cd01be1f4822b1cf603f4037857101d908a6114801d093228ea114c1a707e2005c8208a110a3e432c51740fb88d20072073ce070272121a05ec21b01650076073800b003a27e44e78179037603ea00ec01d017a069c00b8229102a02cc103c50f040d08a60dd800b033e27cc50a8a330b86069c7038a051446136414c40bd817a08a44e48285902a02ca114c0bd139241041ef85c31cf604944ea810f138d02f600589c51382069c4e182a92082432c4e340a185520d2c2f9401d8b16002c00e8179037602845bb822913f2286c51a8a2907620af45bb8a2910e602fc3ba8fa3017a0a941488681050a282a114c01d014209f405981bb0016143c7e582071429028600e81bb02f2002c05089f901f7286c51a881501660ac4505904114a628a42fb82f28143007411481bb02f2002c0cf853113e628541da888101f6028428780b3206a2f6451184d9061e281214dd035016508a640a80b30a1e069c00b820781f6028200ec01d01cf3f2c00583c30ee2081a00ec9cf003a41044ea81a7002e205405988991102223c3cd89c6803b067c07380b3205e0f1409d9031001627142d488990dde02d4440888709da223c41487570dfe3bb400e8523049214342928529084203bc13284c481cf067c820829b0f36224c44181a71132005a05bc2e31d21002e2c582d1001602dc073421185a2039e12381a721c902de05b82d1058d02de17887a705a202dc073900121123324085836f0b3a14fc03b40b785e21e9c8008e110ace15a408583bf06de060c0bb80371de202dc114817303f23c5483f80e3071a084414e403b8b4e00ec14d430589de278a178c00b05a20b1c74c429b944606ec4e3419f93aa06ec51d416f864e1e6a094c5051379002e168800b05e103ce14d905880170b4416381a506d60edc09482d102ba012c138877d01ce402c7c1853f071a067c37480f3110e20a400580ef1c362792005d081001605ba163c1a7002d04a61688129058e2c1412342c7858e06d4182844d146a0c140cc82c7025206d42d5831906de38442b4810b1a4e28cc7f3888b105614542c7841902e616740fc4319858e06d44f94305860a0b1e0ae8129836a06cc16389b106320b1c18d83d920020264708856906de042c22681991a4e0efc0da85ab02f628d451989f3003604a4440888b140a223c41581830f3a145451186ff0b1e0a8c77780b2863706d451d4319858e0c160cc8e98858f0b4416382f18096091a0abc53f02ad0b1e0d2819901160edc0d782d1009609c43be80e7139e27547ad89c7054704b408742518ee23ec2108c2a30d66160402841838216) (ReplayFast.packedGroup 6 0x9451889f302b242140428075039e31c2020c3c102fa13f434c82b304460f8c078814d03d6010403e8262823b13fc2e1817f1dba116c0ec400d9fca047421e800c83b3119427f85a30936166424f84590b06106c28c8202801b002400641ad80be011a0c8c49b0b76166485d8242808b01140b2c00b1379025618080b28017001404a800b05ee001404a877100ba002c0a2cc05071a21d41b784b90e0e2f2c1134095828a02541634145812a3f2c50a81b513b502565938094816b169c00280b4812b02547e58e98827311e409c4095964e3f2c002809521ca393c00341398ee22c140b240959f96001404a8091000e439204ac0951f96001405985a721ca06d4003813913c902567e58005032216f4048805b000e168c87283ed04ae21cc7708403028a106c7b281ad0a2602520d6c005000e0b4472f81ac835f26c451a840d144506b626b8e88834b13044d84199808a26c20c8c0b3164e169c7e5800521ca001c7278a350273076405a4079800a0054003405b800a016c048800680870d9c8428d3e806b0f843ba8fb2800b06443b787671c8a010c09c8079000a29e402e836f006a1d9c0cc83bf021638442b38ff717e221d425c838d0e0e418c113814e82cb13fc0b24199808601e474c41398272064603c84be82cb1a5443a84b917561c1c013413980f2059409c82f700ba06643b38e990216120443a84b90909059609c819900f21d9c74c90e5021638440d1836f0ace3fdc0a7c1f902e504e603c80050ede2852082cfa7034901e603c8fcb009601740828fa703b904167e580790096017411781a509c2001400b81af0a7501e67e5800509d5010e002876717ba005a002c005027212fa00ac07901fa117c021801501b101e623a814f071a0f040c7846f1be9010e2e1810901fa117c06d8292800b04141dd87670272010c7c180050b960b440fd819109ba011c0d9835b03ca168c0e9853b1bea01e40d580ef016604ac20287eb0f5e059403a85d5004a141c7648d0a808704141dd8767000a3d6c7d384990272064426e853b00860772082c139097e04e40d68fa7020a07720d6c57d03f504167d282b502720dc41d68767032213840bc81af0a760f7c7bb83850596050c26e40258cbe141c18f8431020a1224031841b1d02009484d41979dca3da40cb41a982fe167c16686770a26105c10084f283231da450841399f962c9c09c90e4829b0acc7174139a03e05343b38e450ece21d425c84ff0e0e06b415c8138829b1d9c5dd814d0bce3a620b7c34d05f505360599057029a1dbc511414d8ece39141a682d10ece07b40a6816f0b821a542578dba82df079415c8e4f03de35c20a6c1ed03ca0d3415e8767029a170443a84af0e5212d484b8d66829b1d9c15c8e4f078211d42e08bf110ea12e40d684af078a1bfc38387290e461b0428182270b1e11043158253031e05b40b781e513b204b40da814d146905be6c18d7908e631fa0afc3ad039e0d6c1764155826a404400c4153857a08840e7834d0701010e1d68042829b3f4c5384143854e073c11083cf057a0d347ff8745070104e601386d10daa1a242bd41378ace065200dc01b204104ce02e812f035e296a097c05d002e297208fc3a505563f3a08cc51b03d1044e382816e822319740d440ff8b223f8a006c5c30019037e1d280de817b0f3c0ed40b797ce044a03cc3bb062101de000824a806b14fc01a40678776046202ac5eb00a901761688246808f056428b404582b2050a017c3af06e500ae1e085b6801b05fc02e40078056011c003800d124202dc4eb402b800e011c015802f001601141b8877d0cbe097c0e782ff009234fc6ae864f00f2086473782b51a6100be005800d000e011c490802e808f011c4fc804700ce02f400380b707761df42158f83023e001c1b889ed13fe27c4151834d03ca01dc05940bd801627ba05bc1af138101de2e98d7680cf011c00689d6808f00ac0038a930efa002c1b8865f025e189c6de8def0426356a015c0070016011c1dd84930efa0f6c73b83710055011e003877d06e20034005858f005e011c79b8190805f276c0d789c48057019c2a6401d83ca3482003c01d13e600bc2c4801d016e3f9c3388889103600ac0038a35021a298c0c98f0508420e2c04c84d5096d001e00680b7000e007401786711fce222440d888b105600ac03b88870fbe002c50a86ef089e111c0148a2280ef163c0768077146900ae017800d003a3f9c44487cd0ce20ecc00380b7001602f407f8a35021a064c7828383070e026466481110b1e197c80c8a15140a01342818699054a00ac20e411189de39f207fc0bd01663f9c4438829110216242878e7d13be28540bd86ef094d02f62d385ab14fd010e1108042805f00740038a3280530eb40e780bc803b00a4006801c805306d4014802f01fe00343128671110e222444687df0f9a1e541d390fb01be0d5c1a389dd01de156a080c30d047d03fe006800b13b503ee2308fe681db0434289801b1e0901de2778589084614542ae84b2805f001c00681f4805306d401780b701da04340068f05013200a42f089d8805302dc076810d1e0a00a4003800d199242247a38e450e221c9c03b40ed836a02cc003800d0052002c2d389db13ca02d427683050d2a2c14595858e81bf0f1c408402f800e00344f14029805202dc0868007001a)) (q (ReplayFast.packedGroup 6 0x3f7c52c80e713d216bc525803b13fa3f9c440888f1fae1c0438188890f9a0ebc2c9867108fa1a040bd836907c609b402085a1021a40842ec817701323bc415082a5009901060028a4b1fce22042c988e114a2143c3fa84970d0e21a4216842501f500ee02080179f860014507801700760414010403b8076010c3d39001091602640368044808f3b443a54045800a28e452c8a4b13fa1dac2f04043800a005c50f403b8076010c0028a39145a29641d5876b0235010e00b803b00420dbc085853f029e1dc40a2403b802e00ec010805906c100ee820801700420efc085852d0b921ba401d800513d228e452c8a5102f616bc1d5876b0a1e16443a58881110e223c3fa8829200e125480087a71c221a0452585670712140c858858e80770efc0858369058a03140be80dd20021e9c0b34021800a287a00bc01701460014507800500420ebc00b8b2714b21dac8208a2d057a0d2c38280a104f227f44408e4f003900860028017093228e200ec89914a1005e7e18005002e27a200dc00513d1005e010801b000a283c0108017003a006e3bd8edf00e6176c2b8850900350076002810d075e120c52c876b1c9e40844fe8099014217845168a4b06d20072010cfc3000a00ec00b8a51141e29643b580208077001400b854114a2283c01080050ece143c2d78bbb10ea28b437f812d106e1fac419854680471bfc01140179f86005a011d0210326043401d841b027a05c40308208802f00141d782d100160eec4908fa70efa124c1b88f83078a39dc00b8a77150a29d453e85f90dde0d345b88152802f05ec0028a0f14a21bbc00b401d8076062c0b94017800a27f451683ad02a5002e0028a38800f2964002c007003a06f40da83f1000a35a44d380170166016c81a85bf042226bc4d6834b001626ac04d8085100602b47b2847b01de03fc4db400b803a06f4003800507e235a400b80b300b608444d681b5134e40d44d7834b0122114c4d4800b137a331411083030ffa0c74340811c802f007400381bd036a269c0d3801d000e06f400589bd036a001409789ab074a005c4d480a1135e010c4db801d037a06d400389a707ca26ac1f88d69000a170c6ff8ee11cf6033c23d8023013202b42f089b48087001c00e81bd13560fc400b89a9044233142c581b5025e0e9400589bd079a35a4002850f11321bbc10d80b504aa221c27682df105207fc19b8525136a19ac21080b0802f00741f880071ad20f040de81b5025e002c4de89a7000a170c00b89b70f4a3aec1fa81c9006e26ba00bc01d07e2001c6b483c1037a06d4097800b137a269c002889904362204077888f031e184405580a505ae26ba003c01d000e005c1f88870800f005c00e8005000e024405983f1038206d40058e4f094227944f5804313b6042c064836f13ba3db40874043803a00140038017094202440598e4f036a279400589eb11322204020888f0c22277200bc047000a00740dd8045000e02440598043002e270c1d285c31c0e046c4e3404780f2010a022c043000a001c00e81bb001600544ea4043803a001400380910166169c0da83f10016171c64781ed13d6393c1e08df91a6e0eac02189db0216400470885670ad6046c4ee85c90dd202bc60a8389111613b47cb4043803a0fc400281b5000e171c6478e4f13ca008644c888d0f2a047a00ec0450086061404581a700860614022808b076a06e40bc800500ba04cc4d5801d0166016c0489035135226bc11090a9110222640d489b6803b011402181b90016061409489ab07ae04cc02e8d69011605e40028207136e1df401089a90442073c16c89b5210a011c69f8367135e06ac00e4047808601140dc8005030a04cc10389b702f2002c09489ab07ae022c6b4877d004226a411082d9136a167c0e782a7076a163414b8275037d011600280071f4e011400280071f4e010c0c285c7191e281400b80050086001c04880b3030a002c0cf85c7191e170c703814d02610116021818510e1010e03d804500ea010c0d3808a80872694005804700ba00140948149011605fc24d877d004227040e78641008602cc81a85bf1cb2271c20689ce80870d6c4e081cf03e218ec4e78043138d01d6022807b1ad101160228365008a069c0ea404580ea01ec044800b035a0112044c00b008a011c2d188490776074c02e817d000a02240d9800b13d63fc40914045808a017c0b280450b4621241dd81d3034a01740be800503320226059849b0b761154090859b0112127a0b2c00b086901160d283bb008a05941ef805b01660eec00285c3051639ec4db8125021e0cb44d741a580ba26b2022c04500b602cc0ccc005134e1df47c189af069a083a03ac1d5002e01ec02e817d000a06644d88075016640d422a81ae80eb01ec0cc8df9000a01d40d241d580f643920a6c14d0c2101ee00280071f4e01ea0b7c3e9034239ec06680d30ae2159c2ab407b80f627220a6c705112a1f9c0b7407b800a001c6fc8e4f012202cc2d3858b001628ec51a8a330a1e01e44ef817b0546288c0a684ef14620da40ea8a15021640040b9807b02ed075644c86ef0bbd05360028007012202cc7278a350a1e37e451983c10b4e162c05a85cd142a2104421810b20021fd444185c901321ba42b084a90e8d048e00289db134e18ec4ee40f184460ef409181d504c10216066907880eb) (ReplayFast.packedGroup 6 0xefc56084c9031e168c04c80448063003c02d814b00e2002c1a9800700b201bc005800f0b7e05fc26590350206045426480710392036c018804300c637fc2518293074e08841818393031a1ff42c1831d0a960b52016c00b055601ba007d031007604ec0ba81730072033c0f98119049a0354016800f183500ee09d827d17b220542df836906de01d477a85230c3a00ea03ac727027640c403a85b30bb615a4269810680eb003c81887290e4e1bfc5ec836f06d20d2413e813b102a16fc03a83f7007501d629084d309be0084003806f00e2018417d81790fca0b8c03180750d95019e3a9823680cb0f24110821d0605017e19a8ffa80af02a443e82fe80ab0ad4037405387621f3c122403f9ec23fe47b3887d040900a63da87b30f9a1f7c080401586b60082009c005003601c41e8817b00420eec1d7801300b600540c9806300d21bbc01488990ece1fec0a9806e8053221c3ef8028802700fc3bc83e10776001400d80710042004c03485a1069e049c0ac83af02f601542eb815100ae018c0cb81cf1a12340c0a1806f06520ad412886970e0e1ca459e857100a61b3201fc0050036001c2d883bb00e2008400980690b420d3c09383af057a0f440bd884901de00fc3b387fb00de050c20280630fca1fac6fc880b056e1f743c187c1071e0e4c17482e5033a1ba40e6827b04c617d404a80b30af216e47aa403f800e05640108071000a006c04284630dfe0cbc0594013869e0ebc15e80f701fe1bbc3b382e90fb6049c1e887e3064205ec3f787bb0ff601bc110827700c6191c02b8006800b09bc1ef8013102a40d42df80671cf60014092840700e201b40318671042e11fc03785e3004100be1a782bd0dde3e02009c0b3002e0cb48618b13002602241dd805f0b8618f403e818e80270cb4059801707be0eec0098655015604dc73d40138166005c00281a7065a0f7c13783bb005e10243b381ab21862c4c70f812500e201bc1aa8e5103ca044c003816110e6004c678402f87be1eac1dd83df065a020405280b3002e00140d3826f09e200fc032884901b20cc42c2807100de01ec03483cf043e00bc1b6802081130cb4059801707be0eec32a81d30fee114473d4081832a02042b38ee0810b016c03880210c76001a040c18f032a397405d407d87be41240098e7a80f70f7c1dd817d00f6412473d80e900260e842b6884880f70f7c1dd85670aea03944244079857a03d485240758396147403e4005800a17c2039c00511c101c60028a2c80df0014507406d800a292a034c00514a1018e00289fc80c300144e9405d800a13d202dc0051375016600287670ed6179c52c403d800a005400b80b302fa27f400789e90796407c52c876b00b6168c2af803d09fe017400e80590086283c0c888810a7a088434087d10f19016e00280170166003c4f48015143e27f41e5901f14b216c43b585bb1496164c7f38881110e223c41484d11fae290c07686ff14a20164377842306d20504214855301de14aa02cc005143e29443778a2d0696016201ec10d1732144c0c9902120ea016c1c280a7007a05ac807846b0e46018c2aa405d8b4618c406b80d101d60e640aa405b8abe05c47b280a7026901660028a1f1472114c4fe89e9003a29445168b4302f6221c4468255057a1f7c118404d800a287c52880ff145900f62d0810d0a26408401e84fb09ee05cc09f841a8087001451c89fd0552283a00acfa70029008e1e0826b01b2098200ac015002e0ce40594015802a005c05980230e1e0f040c984a10dfe001450f8a3914b227a4528876b08e21e72011c0170166005423a84fd14da04d41f58018802b0054011403b800a283c51c82ab0075008e00b80b30672008a01dc005143e283c51c8a59145a29443b590ca8047005c05980230e2e1c3c1f781cb0e121c4c23a8df90782064c0be8227007633741678043027e431c02c844100b5010e66e8e8500b900ee00b80b300461c5c23a83c1066604d40218f35007637d40b88569082207a4040403b807605b40384043800a11d400b80b3066604d401187170e1e0f040c9817301de2a6c030402388ea005c05983c102fa02340118cdd0b4a010c147818f1d0a15b4291814102d2407c1f7804c8047005c059847507820ccc09a85550492148c6fa845b004501860028a1f147229645168a510ed603fa02ecec704d2139202dc65d0e4e1c8c85180770c550166280844f17fa3a8c0c0404d87421b7c39b8739050e2de2021c13f00d2155201dc3c102fa042407e80230afe139200ec005003a287a011c10901fa025a00bc0170046042c01d83dd0f4e3844065836b0896159c1448017004600ec0658156808300144fe8a2d149617a452c403b802e069c01d802306de005c0c1810b0a7e053a01dc0050046042c5a7801709420dbc0c18a3d147227a45258a2d0756164c096803b14b21dac02386e912ae0aec1a880f880770bdc00b40239f86001450f801700460f742494023800a002c011876b0ece005c7228a5880470014011800b002e28b415e834b007627f40218a4b00de27a48648040808700142f48041960a296201dc005002e128417b89e921922962011c00b002e008c3b580051fbe2962011c005002e00ec17c80e700163f7c54483af13d229644fe85af06ae0ab412a83f914a21ff444780231fad00ee0058005002e))) (q (q (ReplayFast.packedGroup 6 0x54085801706de1e9c8008e1109f2006c0bb806d013215a42b38ef10ce2011423e806f0d02020200cc06300160ab404b400f8012000c007848f0029005e00181d70011003e00580090006016c04b81b100360bf4016400d8b620032004c00f0016000c01e88610012003c02c800a8013005c010800f0006002c01e805b001201a407b8359009a07c414d4017801e000c005803d10c10026007800b000600f443080170012003c0058003007a006404281170165006600483f50005005e00182730013003c0058003007a21840d38063001e010c004400d8142006a004c00f00160084001803d00b60d6403783030ffe220c00e815b00ca1684036866b004a04e424d84ff0722002404a80a7015a06c4042801b07ca07dc00681a0801f000c196800e802b000c00b80b28027199c12d400f8026000e001801501060064005807106a2018400180150032007c013800700161dac038802900420af47f08069005e003c44d8795005a037a017c76b0b2e0ea41f4802f0dd2011c029402f8ed62f6401b816e8053018400180150032007c013800700161dac2cb83a900e205fc1de836f00520fa415982231522013c5ec8b2100a202cc044804701a603343748af901e100a6005876b078e0ea4007889b0f2a00b41fc4027804e0bdc037402790e602fc12b8125001601c413686f10ee21a0431b802d0dfe0a0a00fc0150006020c265401980064104265822d002b007c265801f007e001c02d800307be006437f8027030e00840318015039e0d9c3be8f83010e0e1415a833f06823d84035889100f5009e001847f0006018c00f803f000e00640388705016616fc1e9806100b6165c37f877d07be0ec40bc802101ea0af41a781cf00f21f6c3f087df1cf61f8c3f78793110e0494190821f044206240f1806f00aa00c41198235053e1fec017874f0e9a1a4c1c280690dd211b48428027014500663be800307be018c00f803f000e028402d8061003201bc02a804b00421054038834f057a0f4c1d881cf00f21f6c3fd888f0fc60e1c3ad87b106450066031801f007e001c1eb82210efa000c1ef80a100b601841d88179054e0104038836700321d6c01a8893112e078c3ee87830fae0ddc2cb84e70042005407a82db02be1d145ae8056803301840bc800300c60ec400f805b007e001c020807106ce0a9c3be83df0d02139c0018011003e016c03180610042005407a81cf003201b40188595005100662e19043016e13fc23280d5019e4374559801919ca00e410a4041854e0f5c11083df014205fc1aa81e5006a1a0400880b30256026c6168067099a01a43f280bf00421bec3e5878320860edc1b682bb00da19c4079403f964e000a00fc003164e000c00f8b6d0006007c158800b07d2001c3b5803f0082014a01bc0370165014e81780b2807f007c5f38002803f018403183b1000605e4037801f00da00fc1ef83710efa102423f838500420b2c03881ab03ca0d340a18d76807f001c03783d700c60884050800b00864104038876b001e224c44a889711361e0c3f387d70f2a0fe418b8315062600d40fe827e801f1e6c007403587ae0df43ad401f800e01bc1eb8063044201842528595013e02e400f803f06e23e941528034807f0114037401f8ce2018a001c06100362a9c001806d0b2a007c00383d9191e0dc47d380630172027c7d282a5056a01541108671006b018c1d881791e9a014c15d80ef006a0edc18486e920b900d60318021007e073c0df8cc0803f006c00f83d500c2000c0368595154e05e4647815d006a0dc43ba802107460ee40438063054a027c338822100a60b7482e401f954e323c1b8877500aa021a001c0031f9604e4001caa7191e000c13680551f49000e030801b154e323c0038fa700de0ed42cb83710b620f64252817900e6018c1108fa50efa0a94001802109ce402c1388071071e01a40f2801f01661c14096850f06561a1434184ff18620174046808b0ade20bc70c408d8dd60b0c334405d83a21bb43378336803f3c54088873b0b021bfc0ef8713003e37cc3408e030501000e2cb806f00c61df47d282a504420ed41b883d9094a05e403982d10f52073c03883db1eb6184c1c28387016613fc86e8d4f00ba207c411808d0336030c0608003015202742138511057e0382054c1bf00510236152822107b202a409286470f7a1efc3e590af05b61f5c04682c10cda3b5c342842c81530d04331833d02222f546ab86be814b01bc02a823a814734ac3a28d2c812f21840388097164e001a04bc00b00b60d4c1d5876b0be6025a007c00f016502862d680968137179471c8c2c812f0044059409191061f2c1d9874f17ea0902046c3b303a219bc120408b82f610e4217882101820174323823d1add01d61df817d058a0f9c06e871b0b6a3d141a0864b00ea0e6a00cc1f7097a0062044c2b31c9102067a580e3051901f6085814109f101ee69d8d3e80eb0a547a24029875a00a40c4403180da027c0304011a06a01c403a800b001e016c018802100b230e42068009036e01a4008806080eb00c401083af000a01840bc80750106018c0d3903500de050c0384075800a0184007805b0062008407a903500e20d3c02681a90bae01b400383d3034e01bc063808300c500c6593847f0061019e2a280bc8077019c1404031834e003c265803100de) (ReplayFast.packedGroup 4 0xd8c1628003077e418418381cd000201bc0218221002e07fc04c847700d9005e0068015000a0024001804510c207141f2830a80030024002836300060efc16283070002003403f84b10b9e051c430400f800a0054006800b0ed6003c1f28860802b0014004800300fa0052007c009000a0b141b18bcb00063b540be80c9077e2f3c0198e611ab201ac007801700020e84112824f04b1005e1df8c1f0045003e035800900063b5400282c5077e05f403b802b1cce307c324826b01b22de4024400d8012001400183bf07b60d7a002c009000a00340ae800a801b003c00a805b000a06c4006400f8012001400781a300b5003e00880050bae0564430400d964e006a002c003000e003c3b5800b000a006c0388009020a016c093804b00de0db43b38087056e018c00687d30fca00ea006c071000e003c004876b0016012c0378003020a016c002801b024e1d9c1b68087056e018c00b844d00d20d540f2809b01663c541108591077e10241c7838d054a00341e980910ce201b42d1811100321d6c340824280331d9c8664017912a225c3f387d70075003e038800f00120db400b826d0006001400d83bf02fa1df4082840900b60e3c1c9812706aa0794688805f1aed005e0528008801f003c031800700160eac0018009077e113403485910032)) (q (ReplayFast.packedGroup 2 0x1400a8363001a0004388817d077e03741628f8d20c61bd40098b0b10c100060038009000600142968069001a002c16283bf02fa005400780630b221dac00086e9182a221c44688290f2a004403783e3038d004602d800d00160c0c43081630022386c0594001800e0034005876b001e018c00a8009000a) (ReplayFast.packedGroup 1 0x3f34002800300120efc0be8363002a000406e8267038601d403580071d9a08342e28093011e0a4a003c0090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26523 : (runProg 6 (evenMask 217) (s26523,get4 s26523 0) p26523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z995 20),(R (R Z4813 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1645,Z6534,Z1645,Z1645⟩,(R u113 Z2518 113)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3873,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1170,Z5267,Z1170,Z1170⟩,⟨Z1856,Z6812,Z1856,Z1856⟩,Z2787⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,⟨Z1350,Z6070,Z1350,Z1350⟩,⟨(R u103 Z2061 103),Z7308,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3011⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4510,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6378,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),Z7611,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z269 u8 8),(R (R Z3976 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1198,Z5624,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6841 u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2833 103)⟩,⟨⟨Z509,Z4164,Z509,Z509⟩,⟨Z1381,Z6130,Z1381,Z1381⟩,⟨Z2136,Z7500,Z2136,Z2136⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z771 u80 80),Z4706,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),Z6416,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z7653 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1117,(R (R Z4862 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1760,(R (R Z6640 u44 44) u108 108),Z1760,Z1760⟩,(R u113 Z2603 113)⟩,⟨⟨Z314,(R (R Z4004 u8 8) u72 72),Z314,Z314⟩,⟨(R u29 Z1261 29),Z5982,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1969,Z6948,Z1969,Z1969⟩,(R u120 Z2882 120)⟩,⟨⟨Z548,Z4234,Z548,Z548⟩,⟨Z1409,Z6200,Z1409,Z1409⟩,⟨Z2209,Z7522,Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4753 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z6446,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7722,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z4959,Z1142,Z1142⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,(R u49 Z2682 49)⟩,⟨⟨Z429,(R (R Z4029 u8 8) u72 72),Z429,Z429⟩,⟨Z1322,Z6022,Z1322,Z1322⟩,⟨(R u103 Z2024 103),Z7202,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z576 16),Z4370,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,Z6270,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z7565,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩,⟨⟨Z934,(R (R Z4774 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1583 93),Z6486,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),Z7775,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z999 20),(R (R Z4817 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1655 u80 80),(R (R Z6542 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2522⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1175,Z5306,Z1175,Z1175⟩,⟨(R Z1865 u108 108),Z6817,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u120 Z2815 120)⟩,⟨⟨Z496,Z4120,Z496,Z496⟩,⟨Z1356,Z6080,Z1356,Z1356⟩,⟨(R u120 Z2070 120),Z7319,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3028 124)⟩,⟨⟨Z696,Z4535,Z696,Z696⟩,⟨(R u93 Z1487 93),Z6386,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z7622,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1734,Z6596,Z1734,Z1734⟩,(R u113 Z2558 113)⟩,⟨⟨Z283,(R (R Z3982 u8 8) u72 72),Z283,Z283⟩,⟨Z1203,Z5716,Z1203,Z1203⟩,⟨Z1930,(R (R Z6856 u44 44) u108 108),Z1930,Z1930⟩,(R u120 Z2870 120)⟩,⟨⟨Z519,Z4188,Z519,Z519⟩,⟨Z1385,(R (R Z6144 u44 44) u108 108),Z1385,Z1385⟩,⟨(R Z2159 u44 44),Z7506,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z776,(R (R Z4736 u8 8) u72 72),Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z6424 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z7666,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z4870 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1765,(R (R Z6649 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4010 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5990,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6974,Z1974,Z1974⟩,(R u120 Z2886 120)⟩,⟨⟨Z556,Z4318,Z556,Z556⟩,⟨Z1413,Z6210,Z1413,Z1413⟩,⟨Z2215,Z7533,Z2215,Z2215⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4757 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z6456,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2444 16),Z7740,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨Z1824,Z6766,Z1824,Z1824⟩,Z2731⟩,⟨⟨(R u65 Z446 65),(R (R Z4046 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z6034,Z1330,Z1330⟩,⟨(R u103 Z2028 103),(R (R Z7208 u44 44) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2946⟩,⟨⟨Z594,Z4380,Z594,Z594⟩,⟨(R u124 Z1449 124),Z6350,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),Z7572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3267 62)⟩,⟨⟨Z979,(R (R Z4779 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1593 93),Z6494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z7803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1003 20),(R (R Z4825 u8 8) u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,Z5474,Z1184,Z1184⟩,⟨(R Z1869 u108 108),Z6823,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,⟨Z1360,Z6090,Z1360,Z1360⟩,⟨(R u45 Z2096 45),Z7352,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z719 u80 80),Z4553,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),Z6398,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7637,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R (R Z4849 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1749,Z6606,Z1749,Z1749⟩,(R u49 Z2577 49)⟩,⟨⟨Z293,(R (R Z3991 u8 8) u72 72),Z293,Z293⟩,⟨Z1229,Z5801,Z1229,Z1229⟩,⟨Z1943,(R (R Z6863 u44 44) u108 108),Z1943,Z1943⟩,(R u120 Z2874 120)⟩,⟨⟨Z539,Z4200,Z539,Z539⟩,⟨Z1395,Z6154,Z1395,Z1395⟩,⟨Z2182,Z7511,Z2182,Z2182⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 Z783 16),(R (R Z4740 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1508 29),Z6432,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z7677,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,(R (R Z4884 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u103 Z1797 103),Z6656,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z342 103),(R (R Z4015 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,(R (R Z6002 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u103 Z2009 103),Z7082,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u120 Z2890 120)⟩,⟨⟨Z561,Z4331,Z561,Z561⟩,⟨(R u20 Z1418 20),Z6238,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2237 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211⟩,⟨⟨(R u20 Z896 20),(R (R Z4762 u8 8) u72 72),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1565 29),(R (R Z6466 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,Z7747,Z2475,Z2475⟩,Z3536⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1154,Z5148,Z1154,Z1154⟩,⟨Z1831,(R (R Z6799 u44 44) u108 108),Z1831,Z1831⟩,(R u62 Z2754 62)⟩,⟨⟨Z465,Z4054,Z465,Z465⟩,⟨Z1336,Z6052,Z1336,Z1336⟩,⟨(R (R Z2052 u8 8) u39 39),Z7216,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4422,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),Z6357,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z985 u84 84),(R (R Z4801 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,(R (R Z6506 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z7831 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1007 20),(R (R Z4829 u8 8) u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6573 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2550 113)⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1192,Z5591,Z1192,Z1192⟩,⟨(R Z1894 u39 39),Z6833,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z504,Z4139,Z504,Z504⟩,⟨Z1368,Z6120,Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3042⟩,⟨⟨Z724,Z4603,Z724,Z724⟩,⟨(R u93 Z1495 93),Z6406,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z7644,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z4854 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1754,(R (R Z6630 u44 44) u108 108),Z1754,Z1754⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z297 u72 72),(R (R Z3999 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5974,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1962,(R (R Z6867 u44 44) u108 108),Z1962,Z1962⟩,(R u120 Z2878 120)⟩,⟨⟨Z544,Z4211,Z544,Z544⟩,⟨Z1403,Z6184,Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z7517,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u16 Z790 16),(R (R Z4745 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1528 93),Z6440,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z7712 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z4897 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u103 Z1808 103),Z6672,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u120 Z2660 120)⟩,⟨⟨(R u103 Z346 103),(R (R Z4024 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1315,Z6012,Z1315,Z1315⟩,⟨(R u103 Z2015 103),Z7106,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨Z1425,Z6254,Z1425,Z1425⟩,⟨Z2241,(R (R Z7550 u44 44) u108 108),Z2241,Z2241⟩,(R Z3235 u61 61)⟩,⟨⟨(R Z930 u84 84),(R (R Z4770 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z6474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2485 u80 80),(R (R Z7753 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3547⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1161,Z5236,Z1161,Z1161⟩,⟨Z1847,Z6805,Z1847,Z1847⟩,(R u120 Z2772 120)⟩,⟨⟨Z476,Z4072,Z476,Z476⟩,⟨Z1345,Z6062,Z1345,Z1345⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z7250 u44 44) u108 108),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z6366,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u20 Z991 20),(R (R Z4806 u8 8) u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1628,Z6516,Z1628,Z1628⟩,(R u113 Z2514 113),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z996 20),(R (R Z4814 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1650,Z6536,Z1650,Z1650⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z191 u84 84),Z3874,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1171,Z5284,Z1171,Z1171⟩,⟨Z1857,Z6813,Z1857,Z1857⟩,Z2802⟩,⟨⟨Z491,Z4099,Z491,Z491⟩,⟨Z1353,(R (R Z6074 u44 44) u108 108),Z1353,Z1353⟩,⟨(R u120 (R u103 Z2062 103) 120),Z7309,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3016⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z6380,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R (R Z7612 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,Z6584,Z1723,Z1723⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z270 u8 8),(R (R Z3978 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,Z5653,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6848,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2867 120)⟩,⟨⟨Z510,Z4170,Z510,Z510⟩,⟨Z1382,Z6132,Z1382,Z1382⟩,⟨Z2156,Z7501,Z2156,Z2156⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z772 u80 80),Z4708,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,Z6418,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R (R Z7660 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z4863 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1761,(R (R Z6642 u44 44) u108 108),Z1761,Z1761⟩,(R u113 Z2604 113)⟩,⟨⟨Z317,(R (R Z4006 u8 8) u72 72),Z317,Z317⟩,⟨(R u29 Z1267 29),Z5984,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1971,Z6950,Z1971,Z1971⟩,(R u120 Z2883 120)⟩,⟨⟨Z550,Z4250,Z550,Z550⟩,⟨Z1410,Z6202,Z1410,Z1410⟩,⟨(R Z2210 u44 44),(R (R Z7524 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4754 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),Z6450,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7726,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,Z5002,Z1143,Z1143⟩,⟨Z1819,Z6737,Z1819,Z1819⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4030 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨(R u103 Z2025 103),Z7203,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z577 16),Z4374,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u124 Z1443 124),Z6272,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2308 45),Z7567,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3261⟩,⟨⟨Z936,(R (R Z4775 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1590 93),Z6488,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1000 20),(R (R Z4819 u8 8) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1656 u80 80),(R (R Z6544 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z5432,Z1179,Z1179⟩,⟨(R Z1866 u108 108),Z6818,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,⟨Z1357,Z6082,Z1357,Z1357⟩,⟨(R u120 Z2073 120),Z7324,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3029 124)⟩,⟨⟨Z714,Z4550,Z714,Z714⟩,⟨(R u93 Z1488 93),Z6390,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7626,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1735,Z6600,Z1735,Z1735⟩,Z2574⟩,⟨⟨Z290,(R (R Z3983 u8 8) u72 72),Z290,Z290⟩,⟨(R u20 Z1206 20),Z5724,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1936,Z6857,Z1936,Z1936⟩,(R u120 Z2871 120)⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨Z1386,Z6146,Z1386,Z1386⟩,⟨Z2161,Z7507,Z2161,Z2161⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 Z778 16),(R (R Z4737 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6426,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z7667 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,(R (R Z4871 u8 8) u72 72),Z1122,Z1122⟩,⟨(R Z1788 u39 39),(R (R Z6650 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4011 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z5992,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,(R (R Z6994 u44 44) u108 108),Z1975,Z1975⟩,(R u120 Z2887 120)⟩,⟨⟨Z557,Z4320,Z557,Z557⟩,⟨Z1414,Z6212,Z1414,Z1414⟩,⟨Z2230,Z7534,Z2230,Z2230⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4758 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z6458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2455 16),(R (R Z7741 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨Z1825,Z6793,Z1825,Z1825⟩,Z2734⟩,⟨⟨(R u65 Z447 65),(R (R Z4047 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,Z6038,Z1332,Z1332⟩,⟨(R u103 Z2029 103),Z7209,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u62 Z2952 62)⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨Z1451,Z6352,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z7575,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 Z3268 62)⟩,⟨⟨Z980,(R (R Z4783 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1594 93),Z6496,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z7807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1004 20),(R (R Z4826 u8 8) u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6552,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z5475,Z1186,Z1186⟩,⟨(R Z1870 u108 108),Z6826,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u120 Z2820 120)⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨Z1362,Z6106,Z1362,Z1362⟩,⟨(R u109 Z2110 109),(R (R Z7382 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z720 u80 80),Z4556,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),Z6400,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7638,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1098,(R (R Z4850 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1750,Z6610,Z1750,Z1750⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z294 u72 72),(R (R Z3992 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1231 120),Z5954,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1945,(R (R Z6864 u44 44) u108 108),Z1945,Z1945⟩,(R u120 Z2875 120)⟩,⟨⟨Z541,Z4202,Z541,Z541⟩,⟨Z1396,Z6156,Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z7513,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u16 Z784 16),(R (R Z4741 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6434,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2409 109),Z7684,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,(R (R Z4888 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u103 Z1798 103),Z6658,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2628⟩,⟨⟨Z343,(R (R Z4016 u8 8) u72 72),Z343,Z343⟩,⟨Z1309,(R (R Z6004 u44 44) u108 108),Z1309,Z1309⟩,⟨(R u103 Z2010 103),Z7084,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u120 Z2891 120)⟩,⟨⟨Z562,Z4332,Z562,Z562⟩,⟨Z1419,Z6242,Z1419,Z1419⟩,⟨(R Z2238 u108 108),(R (R Z7547 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3216⟩,⟨⟨Z908,(R (R Z4763 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 Z1566 29),(R (R Z6468 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u108 108),(R (R Z7748 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3538⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,⟨Z1155,Z5211,Z1155,Z1155⟩,⟨Z1834,Z6800,Z1834,Z1834⟩,(R Z2757 u56 56)⟩,⟨⟨Z466,Z4062,Z466,Z466⟩,⟨Z1341,Z6054,Z1341,Z1341⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z7227,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4426,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1460 u84 84),Z6358,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),Z7582,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z986 u84 84),(R (R Z4802 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1623 16),(R (R Z6508 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2511 113),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),(R (R Z4831 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6574 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2551 113)⟩,⟨⟨Z255,Z3886,Z255,Z255⟩,⟨Z1193,Z5593,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6834,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,⟨Z1374,Z6122,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z7495,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3044⟩,⟨⟨(R u16 Z729 16),Z4654,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1496 93),Z6408,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z7645 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z4858 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1755,(R (R Z6632 u44 44) u108 108),Z1755,Z1755⟩,(R u49 Z2589 49)⟩,⟨⟨Z298,(R (R Z4000 u8 8) u72 72),Z298,Z298⟩,⟨Z1254,Z5976,Z1254,Z1254⟩,⟨Z1966,(R (R Z6868 u44 44) u108 108),Z1966,Z1966⟩,(R u120 Z2879 120)⟩,⟨⟨Z545,Z4218,Z545,Z545⟩,⟨Z1406,Z6185,Z1406,Z1406⟩,⟨Z2187,Z7518,Z2187,Z2187⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u16 Z793 16),(R (R Z4746 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1529 93),Z6442,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7714 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,Z4908,Z1138,Z1138⟩,⟨(R u103 Z1809 103),Z6680,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z2662 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z4026 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1316,Z6014,Z1316,Z1316⟩,⟨(R u103 Z2016 103),Z7117,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2916 u61 61)⟩,⟨⟨(R u16 Z566 16),Z4350,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u20 Z1427 20),Z6258,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2301 45),(R (R Z7551 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z931 u84 84),(R (R Z4771 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z6476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7769 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3563⟩⟩,⟨⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨Z1848,Z6806,Z1848,Z1848⟩,(R u120 Z2773 120)⟩,⟨⟨Z478,Z4074,Z478,Z478⟩,⟨Z1347,Z6064,Z1347,Z1347⟩,⟨(R u103 Z2057 103),Z7271,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z6368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z7596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R u20 Z992 20),(R (R Z4807 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1637,Z6518,Z1637,Z1637⟩,(R u113 Z2515 113),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z997 20),(R (R Z4815 u8 8) u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1653 u80 80),Z6538,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2520 113)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3875,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1172,Z5293,Z1172,Z1172⟩,⟨Z1860,Z6814,Z1860,Z1860⟩,Z2805⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,⟨Z1354,(R (R Z6076 u44 44) u108 108),Z1354,Z1354⟩,⟨(R u120 (R u103 Z2064 103) 120),Z7311,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3018⟩,⟨⟨Z671,Z4531,Z671,Z671⟩,⟨(R u93 Z1485 93),Z6382,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R Z7617 u44 44) u108 108),Z2329,Z2329⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1729,Z6588,Z1729,Z1729⟩,(R u113 Z2556 113)⟩,⟨⟨Z281,(R (R Z3979 u8 8) u72 72),Z281,Z281⟩,⟨Z1201,Z5658,Z1201,Z1201⟩,⟨Z1924,(R (R Z6849 u44 44) u108 108),Z1924,Z1924⟩,(R u120 Z2868 120)⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1383,Z6136,Z1383,Z1383⟩,⟨(R Z2157 u44 44),Z7503,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4733 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),Z6420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u126 126),Z7661,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z4867 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1762,(R (R Z6644 u44 44) u108 108),Z1762,Z1762⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z321 u8 8),(R (R Z4007 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),Z5986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,(R (R Z6952 u44 44) u108 108),Z1972,Z1972⟩,(R u120 Z2884 120)⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1411,(R (R Z6206 u44 44) u108 108),Z1411,Z1411⟩,⟨(R Z2211 u44 44),Z7525,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4755 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z6452,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z7733,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,Z5028,Z1144,Z1144⟩,⟨Z1821,Z6742,Z1821,Z1821⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4031 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,Z6026,Z1328,Z1328⟩,⟨(R u103 Z2026 103),Z7204,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z589 u44 44),Z4376,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1445,Z6278,Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),Z7570,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3263⟩,⟨⟨(R u20 Z941 20),(R (R Z4777 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1591 93),Z6489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R (R Z7781 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1001 20),(R (R Z4820 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1657 u80 80),Z6546,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨Z1867,Z6821,Z1867,Z1867⟩,(R u120 Z2817 120)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,⟨Z1358,Z6084,Z1358,Z1358⟩,⟨Z2083,Z7331,Z2083,Z2083⟩,(R u124 Z3030 124)⟩,⟨⟨Z715,Z4551,Z715,Z715⟩,⟨(R u93 Z1489 93),Z6394,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z7629,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z4844 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1736,(R (R Z6602 u44 44) u108 108),Z1736,Z1736⟩,Z2575⟩,⟨⟨Z291,(R (R Z3984 u8 8) u72 72),Z291,Z291⟩,⟨(R u20 Z1212 20),Z5742,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1937,Z6858,Z1937,Z1937⟩,(R u120 Z2872 120)⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨Z2171,Z7509,Z2171,Z2171⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 Z780 16),(R (R Z4738 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z7672 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1124,(R (R Z4875 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1789,(R (R Z6652 u44 44) u108 108),Z1789,Z1789⟩,(R u113 Z2615 113)⟩,⟨⟨Z340,(R (R Z4012 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1293 93),Z5996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R (R Z7021 u44 44) u108 108),Z1976,Z1976⟩,(R u120 Z2888 120)⟩,⟨⟨Z559,Z4322,Z559,Z559⟩,⟨(R u20 Z1415 20),Z6218,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,Z7537,Z2235,Z2235⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z883,(R (R Z4759 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1557 29),Z6460,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u44 44),Z7742,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1828,Z6794,Z1828,Z1828⟩,(R u62 Z2743 62)⟩,⟨⟨Z455,(R (R Z4048 u8 8) u72 72),Z455,Z455⟩,⟨Z1333,Z6046,Z1333,Z1333⟩,⟨Z2030,Z7214,Z2030,Z2030⟩,(R u62 Z2963 62)⟩,⟨⟨Z605,Z4418,Z605,Z605⟩,⟨(R u124 Z1452 124),Z6354,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z7577,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3274⟩,⟨⟨(R Z983 u84 84),(R (R Z4799 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1595 93),Z6500,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z7811,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),(R (R Z4827 u8 8) u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z5521,Z1187,Z1187⟩,⟨Z1871,Z6828,Z1871,Z1871⟩,(R u120 (R u103 Z2821 103) 120)⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨(R u109 Z2115 109),Z7489,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z721 u80 80),Z4570,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z6402,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z7640,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z4852 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1751,Z6618,Z1751,Z1751⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z295 u72 72),(R (R Z3994 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 Z1236 120),Z5956,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1946,(R (R Z6865 u44 44) u108 108),Z1946,Z1946⟩,(R u120 Z2876 120)⟩,⟨⟨Z542,Z4206,Z542,Z542⟩,⟨Z1400,Z6178,Z1400,Z1400⟩,⟨(R Z2184 u108 108),(R (R Z7515 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u16 Z787 16),(R (R Z4742 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6436,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7696,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1134,(R (R Z4889 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1799,Z6660,Z1799,Z1799⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R u103 Z344 103),(R (R Z4022 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1310,Z6006,Z1310,Z1310⟩,⟨(R u103 Z2012 103),(R (R Z7088 u44 44) u108 108),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u120 Z2892 120)⟩,⟨⟨Z563,Z4333,Z563,Z563⟩,⟨(R u20 Z1421 20),Z6246,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2239 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3233 u61 61)⟩,⟨⟨Z926,(R (R Z4767 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1567 29),Z6470,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7749 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3539⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3847,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1158,Z5217,Z1158,Z1158⟩,⟨Z1837,Z6801,Z1837,Z1837⟩,(R u120 Z2763 120)⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,⟨Z1342,Z6056,Z1342,Z1342⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z7232,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4427,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z6360,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z7583,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z988,(R (R Z4803 u8 8) u72 72),Z988,Z988⟩,⟨(R u16 Z1625 16),Z6510,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2512 113),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),(R (R Z4832 u8 8) u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6576 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2552 113)⟩,⟨⟨Z264,(R (R Z3974 u8 8) u72 72),Z264,Z264⟩,⟨Z1195,Z5603,Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6838,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2830 103)⟩,⟨⟨Z506,Z4147,Z506,Z506⟩,⟨Z1375,Z6126,Z1375,Z1375⟩,⟨(R u109 Z2128 109),Z7496,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3051⟩,⟨⟨Z750,Z4675,Z750,Z750⟩,⟨(R u93 Z1497 93),Z6410,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z7651,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z4859 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1756,(R (R Z6634 u44 44) u108 108),Z1756,Z1756⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z299 u72 72),(R (R Z4002 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z5978,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6869,Z1967,Z1967⟩,(R u120 Z2880 120)⟩,⟨⟨Z546,Z4227,Z546,Z546⟩,⟨Z1407,Z6186,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z7520,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u16 Z796 16),(R (R Z4750 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),Z6444,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R (R Z7717 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨(R u103 Z1810 103),Z6688,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨Z406,(R (R Z4027 u8 8) u72 72),Z406,Z406⟩,⟨Z1317,Z6016,Z1317,Z1317⟩,⟨(R u103 Z2021 103),Z7122,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z567,Z4366,Z567,Z567⟩,⟨(R u20 Z1430 20),(R (R Z6266 u44 44) u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2303 45),Z7556,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3258⟩,⟨⟨(R Z932 u84 84),(R (R Z4772 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),Z6478,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7770,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3866,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨Z1851,Z6807,Z1851,Z1851⟩,(R u120 Z2776 120)⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,⟨Z1348,Z6066,Z1348,Z1348⟩,⟨(R u103 Z2058 103),(R (R Z7277 u44 44) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4471,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z6374 u44 44) u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R u20 Z993 20),(R (R Z4808 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1639,Z6526,Z1639,Z1639⟩,(R u113 Z2516 113),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z998 20),(R (R Z4816 u8 8) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1654,(R (R Z6541 u44 44) u108 108),Z1654,Z1654⟩,(R u113 Z2521 113)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3876,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1173,Z5302,Z1173,Z1173⟩,⟨Z1863,Z6815,Z1863,Z1863⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,⟨Z1355,Z6078,Z1355,Z1355⟩,⟨(R u120 Z2068 120),(R (R Z7313 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u16 Z682 16),Z4534,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),Z6384,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z7618,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1733,Z6592,Z1733,Z1733⟩,(R u113 Z2557 113)⟩,⟨⟨Z282,(R (R Z3980 u8 8) u72 72),Z282,Z282⟩,⟨(R u20 Z1202 20),Z5671,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1925,Z6855,Z1925,Z1925⟩,(R u120 Z2869 120)⟩,⟨⟨Z518,Z4187,Z518,Z518⟩,⟨Z1384,(R (R Z6142 u44 44) u108 108),Z1384,Z1384⟩,⟨(R Z2158 u44 44),(R (R Z7505 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z4734 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6422 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z7662,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,(R (R Z4869 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1763,(R (R Z6648 u44 44) u108 108),Z1763,Z1763⟩,(R u113 Z2612 113)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4008 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5988,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z6958,Z1973,Z1973⟩,(R u120 Z2885 120)⟩,⟨⟨Z555,Z4316,Z555,Z555⟩,⟨Z1412,(R (R Z6208 u44 44) u108 108),Z1412,Z1412⟩,⟨(R Z2212 u44 44),(R (R Z7532 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4756 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z6454,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z7734 u44 44) u108 108),Z2435,Z2435⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z5058,Z1145,Z1145⟩,⟨Z1822,Z6750,Z1822,Z1822⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z4032 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z6032,Z1329,Z1329⟩,⟨(R u103 Z2027 103),Z7206,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2942⟩,⟨⟨Z593,Z4378,Z593,Z593⟩,⟨(R u124 Z1446 124),Z6286,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),(R (R Z7571 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3264⟩,⟨⟨Z962,(R (R Z4778 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1592 93),Z6490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R (R Z7802 u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1002 20),(R (R Z4821 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1658 u80 80),Z6548,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨(R Z1868 u108 108),(R (R Z6822 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 Z2818 120)⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,⟨Z1359,Z6086,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z7342,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z718 u80 80),Z4552,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z6397,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R Z7636 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4848 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1737,(R (R Z6604 u44 44) u108 108),Z1737,Z1737⟩,(R u49 Z2576 49)⟩,⟨⟨Z292,(R (R Z3990 u8 8) u72 72),Z292,Z292⟩,⟨(R (R Z1225 u8 8) u56 56),Z5760,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1940,Z6862,Z1940,Z1940⟩,(R u120 Z2873 120)⟩,⟨⟨Z533,Z4198,Z533,Z533⟩,⟨Z1394,Z6152,Z1394,Z1394⟩,⟨Z2180,Z7510,Z2180,Z2180⟩,(R u124 Z3093 124)⟩,⟨⟨(R u16 Z781 16),(R (R Z4739 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6430,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),Z7675,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z4883 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u103 Z1796 103),Z6654,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z341 103),(R (R Z4014 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,(R (R Z6001 u44 44) u108 108),Z1304,Z1304⟩,⟨(R u103 Z2007 103),Z7030,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u120 Z2889 120)⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨Z1416,Z6226,Z1416,Z1416⟩,⟨(R Z2236 u108 108),(R (R Z7539 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u20 Z894 20),(R (R Z4761 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z6462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z7743,Z2469,Z2469⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1152,Z5117,Z1152,Z1152⟩,⟨Z1830,Z6795,Z1830,Z1830⟩,(R u62 Z2752 62)⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,⟨Z1335,Z6050,Z1335,Z1335⟩,⟨Z2041,Z7215,Z2041,Z2041⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z612 u80 80),Z4420,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1455 124),Z6356,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z7580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z984 u84 84),(R (R Z4800 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1604,Z6502,Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R (R Z7822 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),(R (R Z4828 u8 8) u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2549 113)⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨Z1190,Z5550,Z1190,Z1190⟩,⟨(R u45 Z1879 45),(R (R Z6832 u44 44) u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u120 Z2822 120)⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨Z1364,Z6118,Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z7490,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3035 124)⟩,⟨⟨Z722,Z4588,Z722,Z722⟩,⟨(R u93 Z1494 93),Z6404,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7642,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4853 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1752,Z6620,Z1752,Z1752⟩,(R u49 Z2586 49)⟩,⟨⟨(R Z296 u72 72),(R (R Z3998 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 Z1242 120),Z5964,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1949,(R (R Z6866 u44 44) u108 108),Z1949,Z1949⟩,(R u120 Z2877 120)⟩,⟨⟨Z543,Z4210,Z543,Z543⟩,⟨Z1402,Z6182,Z1402,Z1402⟩,⟨(R Z2185 u108 108),Z7516,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z4744 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1527 93),Z6438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z7711,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1135,(R (R Z4893 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1800,Z6664,Z1800,Z1800⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z4023 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1311,Z6008,Z1311,Z1311⟩,⟨(R u103 Z2013 103),Z7089,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2893⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R u20 Z1424 20),Z6250,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2240 u108 108),(R (R Z7549 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3234 u61 61)⟩,⟨⟨Z927,(R (R Z4769 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1568 29),Z6472,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7751 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3540⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3848,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨Z1845,Z6803,Z1845,Z1845⟩,(R u120 Z2764 120)⟩,⟨⟨Z475,Z4070,Z475,Z475⟩,⟨Z1344,Z6058,Z1344,Z1344⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z7237,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4450,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z6362,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z7587,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u20 Z990 20),(R (R Z4804 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1626 16),Z6512,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2513 113),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4833 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6578,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2553 113)⟩,⟨⟨Z267,(R (R Z3975 u8 8) u72 72),Z267,Z267⟩,⟨Z1196,Z5608,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z6840,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2832 103)⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,⟨Z1380,Z6128,Z1380,Z1380⟩,⟨Z2133,Z7498,Z2133,Z2133⟩,(R u124 Z3079 124)⟩,⟨⟨Z767,Z4692,Z767,Z767⟩,⟨(R u93 Z1498 93),Z6412,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z7652,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,(R (R Z4861 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1759,(R (R Z6636 u44 44) u108 108),Z1759,Z1759⟩,(R u113 Z2602 113)⟩,⟨⟨Z300,(R (R Z4003 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1260 29),Z5980,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1968,Z6873,Z1968,Z1968⟩,(R u120 Z2881 120)⟩,⟨⟨Z547,Z4231,Z547,Z547⟩,⟨Z1408,Z6190,Z1408,Z1408⟩,⟨Z2189,Z7521,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4751 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1532 93),Z6445,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z7718,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,Z4953,Z1141,Z1141⟩,⟨Z1815,Z6734,Z1815,Z1815⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4028 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z6020,Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z7169,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z570 16),Z4368,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1440,(R (R Z6268 u44 44) u108 108),Z1440,Z1440⟩,⟨(R u45 Z2305 45),Z7560,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3259⟩,⟨⟨(R Z933 u84 84),(R (R Z4773 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z6480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z7771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3868,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1169,Z5262,Z1169,Z1169⟩,⟨Z1854,(R (R Z6811 u44 44) u108 108),Z1854,Z1854⟩,(R Z2785 u126 126)⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,⟨Z1349,Z6068,Z1349,Z1349⟩,⟨(R u120 (R u103 Z2059 103) 120),Z7307,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z2999⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1480 29),(R (R Z6376 u44 44) u108 108),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2325 109),Z7606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u20 Z994 20),(R (R Z4812 u8 8) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,Z6532,Z1643,Z1643⟩,(R u113 Z2517 113),Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26523 ok26523)
