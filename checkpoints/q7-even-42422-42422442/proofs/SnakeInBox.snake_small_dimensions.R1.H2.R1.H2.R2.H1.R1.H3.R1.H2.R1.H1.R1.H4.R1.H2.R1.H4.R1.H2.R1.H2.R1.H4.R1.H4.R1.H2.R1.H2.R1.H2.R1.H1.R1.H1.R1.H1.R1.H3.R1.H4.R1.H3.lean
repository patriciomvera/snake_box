import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 140748495478820) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 7379481341585722294300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 1130533264412213352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182836929063844724740) (lf 864785697394393132) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308953267) (lf 7084360459103108497438) (lf 16308953267) (lf 16308953267)) (node (lf 14161584277) (lf 10402988040) (lf 14161584277) (lf 14161584277)) (node (lf 69826975260759) (lf 17181081620) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 8855401018067335692328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 85222083919892) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 17181884534) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 8855337958876459368472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 8855446057362144362542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1130511270958104632) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 10201096216) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 8264961085922410414108) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99135754527527676485861384) (lf 900825486912454720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175194347) (lf 7305586267904576503816) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147925125) (lf 107214061666350) (lf 12147925125) (lf 12147925125)) (node (lf 134702859460773) (lf 864777998195752990) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 129753378816036) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 5829873772398985314328) (lf 253979) (lf 253979)) (node (lf 516157) (lf 95669054717996) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 1130533258909286422) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 972885277557784644) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 7046766629) (lf 139648178307096) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 1044942876092203076) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10537246853) (lf 10469531676) (lf 10537246853) (lf 10537246853)) (node (lf 131404458745999) (lf 963856090486456348) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486246156182241290) (lf 117661166649416) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129856946281) (lf 7969876220142187741192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 1080950780309930014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1130522263121756172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106302) (lf 135252279214136) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399822) (lf 8855148807692109463576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 16845946950) (lf 942183) (lf 942183)) (node (lf 3277107) (lf 140751984590928) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 7379454319987958022172) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 1080962874937835572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1049465172316979368) (lf 118757658394704) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 122893) (lf 10603749406) (lf 122893) (lf 122893)) (node (lf 368681) (lf 92369580261406) (lf 368681) (lf 368681)) (node (lf 6510223433) (lf 139652339056726) (lf 6510223433) (lf 6510223433)) (node (lf 140753663541480) (lf 135249326424076) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1253401) (lf 1144021520621748288) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 7084360464600666636328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 137998239399950) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 15972810832) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 8855211858086892765208) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 9371909854331165917228) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 2097307) (lf 1925283) (lf 1925283)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 7379517368183718068248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964941) (lf 95667980976156) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 1130537662727225452) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626131) (lf 900814488306475052) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412501) (lf 8855247890182446678046) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 747682759421771784) (lf 16443285653) (lf 16443285653)) (node (lf 140204310421719) (lf 10066984982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119309428007063) (lf 16107724912) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 8855446054063609479208) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 8265105198911463276568) (lf 2751782949) (lf 2751782949)) (node (lf 1153027620231151800) (lf 131953073193006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1130522266074546232) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 107212585271320) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 7896071240443822080028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906183) (lf 963875881695756352) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114734831) (lf 107761266884616) (lf 17114734831) (lf 17114734831))) (node (node (lf 30238650343447) (lf 963869287243235380) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 109961766567966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130484879725854732) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 11140726822) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 7084252369413516525592) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 7896017206044386557996) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 11007123492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260709) (lf 8707836088069808390212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 3825541129) (lf 6641539521041959993372) (lf 3825541129) (lf 3825541129)) (node (lf 11953940559313576148996) (lf 864790092823658548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 1130538759554515012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 107212853706780) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 9371954881531346681884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15839297676) (lf 9372026963314640552008) (lf 15839297676) (lf 15839297676)) (node (lf 7584211049) (lf 1044909887320621064) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985488019) (lf 900825483422752832) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 6420241649148895789096) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 141304358904033) (lf 118760409858116) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581552459926) (lf 7895963151853741735960) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1400987) (lf 864785694777147436) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 14496784472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 756690507627036700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503794375) (lf 1144013269855338548) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 130852286480464) (lf 7315742763) (lf 7315742763))) (node (node (lf 106505) (lf 1144001175226966046) (lf 106505) (lf 106505)) (node (lf 925741) (lf 6641602572536254922782) (lf 925741) (lf 925741)) (node (lf 1728595) (lf 9372026976508780085344) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9530114062) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 109959484866627) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 7379517376979811090472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1130533258372415502) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 127557845188696) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 6641611576436974796824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130504672546062372) (lf 1876069) (lf 1876069)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 819738703387082776) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114341567) (lf 8855301942174068244526) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 1130522264866586662) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111941) (lf 819744752580083736) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238057828838834188) (lf 7084360458003596869660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 1080963974449463350) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 140754334695542) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339658901) (lf 11543273516) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7896026205547059920926) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154513055892) (lf 1130511267736879112) (lf 134154513055892) (lf 134154513055892)) (node (lf 140204310323383) (lf 7305658333195195957270) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119309428007049) (lf 1335420) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 131952670539816) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 16845553686) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 7969876236634862157862) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 9371909843336049639448) (lf 3825541159) (lf 3825541159)) (node (lf 140750441906360) (lf 7084369478396991160372) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 878288799225069596) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 864776898684125212) (lf 7449468943) (lf 7449468943)) (node (lf 119310502109321) (lf 9371954901322555981888) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 127552476479496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371463) (lf 12080144436) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 117658348077086) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130493675819008012) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 17181229094) (lf 2089087) (lf 2089087))) (node (node (lf 86321998758028) (lf 85772107743256) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564861) (lf 810742499248603180) (lf 1564861) (lf 1564861)) (node (lf 15101313240) (lf 12348489755) (lf 15101313240) (lf 15101313240)) (node (lf 3211559) (lf 1044943972181082182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495621) (lf 900818889842688052) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 1130522267014070342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911371) (lf 878296495940796446) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461229) (lf 10469998620) (lf 4362461229) (lf 4362461229)) (node (lf 16040648847) (lf 8855446079352376918102) (lf 16040648847) (lf 16040648847)) (node (lf 7584194641) (lf 91268860657676) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782210711) (lf 1080969471201927232) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 16845488142) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304291786976) (lf 13288210502) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 303139) (lf 756688308603781144) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8855337969871575646252) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 15838961772) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 105565330604086) (lf 14430036103) (lf 14430036103)) (node (lf 1126030764565946538) (lf 138005219033168) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1543675923) (lf 11275624488) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161132335144) (lf 8264916051025648255006) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1728659) (lf 16107143280) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 82473304375316) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 14362632278) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 8265006128515753967656) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 17181638744) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 8264925054926368129048) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 11543740460) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 1130522264732368932) (lf 7047258149) (lf 7047258149)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 1080947480969109528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460010125) (lf 810733703155580956) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 1144014369366966326) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666995246) (lf 6789041405042750504968) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147957909) (lf 878307492130979886) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280234678) (lf 91270471270436) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7969822186296669536392) (lf 17046683715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 7379481350381815316524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114587351) (lf 1130512368188047382) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1153056756886061112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 131951596797976) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 8855256909476329340980) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 107762542051396) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 963856087936163868) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 9371846795140289593372) (lf 131403384971407) (lf 131403384971407)) (node (lf 972888033719779464) (lf 12885917760) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 864791188510081078) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 123155906297886) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1130511268005314572) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457101795695841518534718) (lf 127555697705016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 13154607172) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 1062968266563715152) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 9371657643955939688476) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613957) (lf 123157382692916) (lf 1613957) (lf 1613957)) (node (lf 132506789388457) (lf 1130534361642156102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480967) (lf 963857187447529502) (lf 10671480967) (lf 10671480967)) (node (lf 532527) (lf 6420223629252828135454) (lf 532527) (lf 532527)) (node (lf 15973531790) (lf 131955757547606) (lf 15973531790) (lf 15973531790)) (node (lf 141303419363561) (lf 9395896332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900690) (lf 13087801408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 8264925063722461151272) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 882790748645785614) (lf 14564384969) (lf 14564384969)) (node (lf 1157564758318907584) (lf 17181491270) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1351843) (lf 7084324427007554584600) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 8265105209906579554348) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 16846323828) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 774704906136551452) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 109963377180726) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7084333437505344225310) (lf 12282405043) (lf 12282405043)) (node (lf 14564352197) (lf 1130480481410842632) (lf 14564352197) (lf 14564352197)) (node (lf 16443662517) (lf 9932767252) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330573011789929414664) (lf 117660831416406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542185) (lf 8855337967672552390696) (lf 35737953542185) (lf 35737953542185)) (node (lf 137453853360282) (lf 1130494775867523092) (lf 137453853360282) (lf 137453853360282)) (node (lf 3195157) (lf 135255768875116) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 9371729699350954491928) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 7896017207143898185774) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549)) (lf 3244363))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 810731504132325400) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 7379517380278345973806) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1130504672680280102) (lf 15638241477) (lf 15638241477))) (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 963870384137617462) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 1130534363923857512) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657363) (lf 864785690951942188) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 7379508364282998194206) (lf 16308920467) (lf 16308920467)) (node (lf 16443449541) (lf 16845438984) (lf 16443449541) (lf 16443449541)) (node (lf 69826975162455) (lf 828743700665794580) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 101715094462613) (lf 15033983072) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 117659019165736) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 3375385) (lf 6789149506826970382372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 109961363914776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744825) (lf 123156980039726) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 100066027552796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125765) (lf 9371846814931498893376) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 90169080578056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 1144021519413788718) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1130538755527983112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1040507) (lf 135250937036836) (lf 1040507) (lf 1040507))) (node (node (lf 1286299) (lf 6420169582758764707864) (lf 1286299) (lf 1286299)) (node (lf 499739) (lf 783720901484331052) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 1044942872669454404) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 1143997876692549656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459221259681833026) (lf 8265006135112823734324) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129453998121) (lf 1130533261996294212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11610988677) (lf 13087506460) (lf 11610988677) (lf 11610988677)) (node (lf 855780147877691534) (lf 9371909845535072895004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906414733) (lf 123158724870216) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946257) (lf 891787498379329544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 10604216350) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1044920335097200652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 17181376568) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606218043535) (lf 86871619387416) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1269840) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 140753058463824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3342709) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 7895963154052764991516) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 9372026952319524274228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 138003205521488) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 122889) (lf 13087522846) (lf 122889) (lf 122889)) (node (lf 7583670313) (lf 756691607138664478) (lf 7583670313) (lf 7583670313)) (node (lf 7583965257) (lf 1144031961553010774) (lf 7583965257) (lf 7583965257)) (node (lf 140753663525096) (lf 9002749775282748817420) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7379508369780556333096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 1130522263255973902) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 16375513168) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 94568200896536) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 8855446056262632734764) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 2097403) (lf 1990851) (lf 1990851)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8264961083723387158552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 819750798014988334) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111943) (lf 711652308504789016) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020201997) (lf 783712105391308828) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852101) (lf 1008906380411404342) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 1130538762373087342) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312403) (lf 1080958479508570156) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915823812) (lf 1130494775062216712) (lf 134154915823812) (lf 134154915823812)) (node (lf 140204310421687) (lf 118757322850326) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094446217) (lf 131952335093872) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 7969876235535350530084) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 8855401009271242670104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 11677958190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1130531062167699512) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 1143997876691820568) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 9371909865326282195008) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735727) (lf 108860778528776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 1008905283517022260) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 9371846796239801221150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 10403020812) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 118758396592166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 7379400274593406222360) (lf 1286173) (lf 1286173)) (node (lf 1007679) (lf 8264952087519248678956) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 16845668388) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309861) (lf 8781623064364780814404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 6715326497336932417564) (lf 7046897705) (lf 7046897705)) (node (lf 1459221259480481796) (lf 9371810779537410097204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282128667113555558440) (lf 108862053679174) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080497675) (lf 1144021518205829148) (lf 2080497675) (lf 2080497675)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1933452) (lf 13422788680) (lf 1933452) (lf 1933452)) (node (lf 7584211025) (lf 78074720927756) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171532435) (lf 963875879145463872) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 7084324435803647606824) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 1130537656284774412) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358904001) (lf 127556503011396) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 999903581552459918) (lf 8264898033328603856920) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 16846094424) (lf 1892581) (lf 1892581)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 9371702679952213475356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 138004682096720) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435924489) (lf 1144021518340046878) (lf 5435924489) (lf 5435924489)) (node (lf 532521) (lf 7084324430306089467934) (lf 532521) (lf 532521)) (node (lf 12470512451469747699730) (lf 15033401440) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 135249460641806) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346057) (lf 109964250021960) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1130534357884059662) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 129756868477016) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 6715398552731947221016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 131952938975276) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 7379562404179991855128) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 105564793733166) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 819738699561877528) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 8264952078723155656732) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 9372026953419035902006) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 76974940848136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537345173) (lf 13087637548) (lf 10537345173) (lf 10537345173)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154915709076) (lf 1130512367248523272) (lf 134154915709076) (lf 134154915709076)) (node (lf 140204310192311) (lf 1107967979624726550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 828746454143238280) (lf 1015875) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 11275305000) (lf 101716973658265) (lf 101716973658265)) (node (lf 17114603743) (lf 1130494776001740822) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 972868784883367974) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 123155503644696) (lf 2751782921) (lf 2751782921)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1130538758749208632) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946263563) (lf 878296495806578716) (lf 1946263563) (lf 1946263563)) (node (lf 61026049810471) (lf 9371810766343270563868) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 131954281152576) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 134149546344456) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 98966986260532) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 963857189998084126) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 747682759690207244) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529118) (lf 108863999754296) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103364630364308) (lf 702645113075236888) (lf 103364630364308) (lf 103364630364308)) (node (lf 1548467) (lf 9371756731943835041836) (lf 1548467) (lf 1548467)) (node (lf 17181712606) (lf 12349300792) (lf 17181712606) (lf 17181712606)) (node (lf 3227943) (lf 140750776565830) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369576645) (lf 8265105214304626065460) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 1044943975603830854) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 878297595452440606) (lf 10671480971) (lf 10671480971)) (node (lf 385069) (lf 139648446742556) (lf 385069) (lf 385069)) (node (lf 16040845455) (lf 123159664394326) (lf 16040845455) (lf 16040845455)) (node (lf 7584161873) (lf 101164465455116) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145159) (lf 12885426211) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 94569274638376) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977352) (lf 738675560569667598) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141304291786944) (lf 118760544075846) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 319523) (lf 6420241640352802766872) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 16846258284) (lf 1876131) (lf 1876131)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7084324429206577840156) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 864791192335286326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 17181925456) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 139654083887216) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 90169885884436) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48932092846101) (lf 14362001475) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 105564391079976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 9932333076) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 135255500439656) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 8855220865286147522584) (lf 99517145063557) (lf 99517145063557)) (node (lf 864795044384964764) (lf 139649520484396) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 864774699660869656) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 1080953530968047640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 9371756723147742019612) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 7896107289032050409536) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541573166) (lf 81372987424776) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 99516339626117) (lf 11678277678) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1130531058946473992) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 101166076067876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 833265998702641304) (lf 7895990184446622285868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967038111) (lf 85222218137622) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 891820483728162884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1080947481775046680) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 138001863278660) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 1080971123422527516) (lf 10537246859) (lf 10537246859)) (node (lf 105015105872015) (lf 8265105201110486532124) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 139650862661696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718383) (lf 828737103596027912) (lf 17114718383) (lf 17114718383))) (node (node (lf 118207768879251) (lf 900827140072210486) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1008893186271871006) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 85221547048972) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 129754720993336) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551816850382935736334) (lf 7084261376612771282968) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 16845930564) (lf 827459) (lf 827459)) (node (lf 3326251) (lf 1071975465952673872) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543626759) (lf 3178869) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 6346436651858344083484) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1008905280899776564) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 1130537660177088582) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 11745222791) (lf 11745222791)) (node (lf 7583834159) (lf 7084306415907579953182) (lf 7583834159) (lf 7583834159)) (node (lf 15973728398) (lf 1080981566635507798) (lf 15973728398) (lf 15973728398)) (node (lf 141303419347177) (lf 127552744914956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026202252887867526) (lf 105561438314560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 8855220874082240544808) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1130511268139532302) (lf 14564384921) (lf 14564384921)) (node (lf 141303352131776) (lf 14496235600) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368227) (lf 7379472332187444281368) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 8855401020266358947884) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 16510050422) (lf 1892515) (lf 1892515)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 6641611578635998052380) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9371846809433940754486) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 1130534362850115672) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 16443449555) (lf 1130481580922486792) (lf 16443449555) (lf 16443449555)) (node (lf 16443547829) (lf 118757188632596) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560988180) (lf 1144031961552699459) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 1130504671472320532) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 135255903092846) (lf 3277077) (lf 3277077))) (node (node (lf 6641602578041397330052) (lf 7084360455804573614104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1130534359360454692) (lf 7852564517) (lf 7852564517)) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 9371756720948718764056) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3020251173) (lf 8264925057125391384604) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745223) (lf 9371909859828724056118) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 1130538761970434152) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190675) (lf 878307491996762156) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 7896017198347805163550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564237461) (lf 738675560167014408) (lf 14564237461) (lf 14564237461)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 16107462768) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 963862687556223016) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 3408153) (lf 8560036937906308562980) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 900803496679899160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 1008901982364893230) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 101165472284728) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 89620399226904) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 819740902410338332) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147973) (lf 8855401031261475225664) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 91268592222216) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7896107270340352737310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 140747891343368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 17181212708) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 6641530511643681980440) (lf 1302683) (lf 1302683)) (node (lf 1007677) (lf 7084360466799689891884) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1130537656955863062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 140750642348100) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 6346391615862070296604) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459205866317692932) (lf 8855301945472603127860) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11611119757) (lf 89620667662364) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260774) (lf 8855446047466539712540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1933508) (lf 131954818023496) (lf 1933508) (lf 1933508)) (node (lf 7584211053) (lf 7969885227341442498568) (lf 7584211053) (lf 7584211053))) (node (node (lf 118207768879239) (lf 100066497888310) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 139648580960286) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1130531059214909452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 108864805060676) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 855771350710796430) (lf 711652312329994264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 8855301941074556616748) (lf 1466523) (lf 1466523)) (node (lf 876611) (lf 2056272) (lf 876611) (lf 876611)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3162487) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 8264898035527627112476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 12080611380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992018976014504) (lf 138004279394384) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5435940873) (lf 86869740642334) (lf 5435940873) (lf 5435940873)) (node (lf 532525) (lf 9371702681051725103134) (lf 532525) (lf 532525)) (node (lf 7584096337) (lf 131956428636256) (lf 7584096337) (lf 7584096337)) (node (lf 7986913395) (lf 81373390077966) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 13422362691) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 8264952085320225423400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 1044920335231418382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 16509747280) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 774702707113295896) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107741) (lf 123156845821996) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8855256894083166552088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 91269867634726) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325701) (lf 774708756306296856) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234853) (lf 9371729701549977747484) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874309) (lf 9371954895824997842998) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 140754334629998) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12147925139) (lf 11543085091) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864357) (lf 810734802667208734) (lf 64325255864357) (lf 64325255864357)) (node (lf 118761350267028) (lf 1130504670667014152) (lf 118761350267028) (lf 118761350267028)) (node (lf 135805995245751) (lf 135249997512726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280490633) (lf 131949717749827) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 1008898683830009896) (lf 101717107875993) (lf 101717107875993)) (node (lf 8523603999) (lf 10066550806) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 117657945423896) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922748) (lf 139649654702126) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1130533261190987832) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 3154436111) (lf 8855301932278463594524) (lf 3154436111) (lf 3154436111)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 9127460872) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447000599) (lf 1008913530995081268) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 16845471756) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675216444) (lf 127554489745446) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10478164998020038606868) (lf 7895909108658213191704) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 8855247897879028072492) (lf 417835) (lf 417835)) (node (lf 1585320401457315920) (lf 11141341222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326245) (lf 1153040265016705092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 7046766601) (lf 7084261378811794538524) (lf 7046766601) (lf 7046766601)) (node (lf 1646789) (lf 8855337974269622157364) (lf 1646789) (lf 1646789)) (node (lf 13282160193960348811304) (lf 138001997496390) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2080497671) (lf 774708756708950046) (lf 2080497671) (lf 2080497671)) (node (lf 8781505959233624260750) (lf 1080949680798302236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15839297676) (lf 139651399532616) (lf 15839297676) (lf 15839297676)) (node (lf 62129722695761) (lf 81373255860236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 7379472340983537303592) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 1130485979371716622) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358772929) (lf 135253084520516) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140077751713934) (lf 8855193843688383250456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 6420241642551826022428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 138005084799056) (lf 15906726059) (lf 15906726059))) (node (node (lf 663565) (lf 774711505823563816) (lf 663565) (lf 663565)) (node (lf 925737) (lf 7379472335485979164702) (lf 925737) (lf 925737)) (node (lf 1761491) (lf 139653010145376) (lf 1761491) (lf 1761491)) (node (lf 16577880243) (lf 17181032462) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846103) (lf 1144024269602144328) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 8264961092519480180776) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1130537656418992142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 130856380121176) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 7084333434206809341976) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 1080958476891324460) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 7896071238244798824472) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 864786794288775214) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 756688309476966532) (lf 864780748853870616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 8855247889082935050268) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 12214829110) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 9076428662987640897544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190661) (lf 107213927448620) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 100066161770526) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 85221278613512) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 140747555340310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 972861642219094152) (lf 1597564) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 139649252048936) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321375) (lf 1130504671606538262) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 7969876246530466807864) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 7046766631) (lf 1008889887736987672) (lf 7046766631) (lf 7046766631)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 891820488761327684) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020136461) (lf 878297595318222876) (lf 3020136461) (lf 3020136461)) (node (lf 96218744414351) (lf 8855337961075482624028) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 1080969472007602240) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718439) (lf 135249057988616) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546404981246148614) (lf 98964368547892) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 9371909846634584522782) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130494775330652172) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902398014) (lf 12348686392) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103364630364300) (lf 9371648634557661675544) (lf 103364630364300) (lf 103364630364300)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 17181712600) (lf 16845832248) (lf 17181712600) (lf 17181712600)) (node (lf 3260711) (lf 1153040265150922822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 86871887822876) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495621) (lf 8855401024664405458996) (lf 13490495621) (lf 13490495621)) (node (lf 128108608430249) (lf 1130531063107223622) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 864777994370547742) (lf 11745222795) (lf 11745222795)) (node (lf 7583686701) (lf 1144000075715805212) (lf 7583686701) (lf 7583686701)) (node (lf 15973728454) (lf 1008923972597448790) (lf 15973728454) (lf 15973728454)) (node (lf 132507192107241) (lf 107761535320076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 7084333443002902364200) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549287205854838808) (lf 1130494775464869902) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304291655872) (lf 127556637229126) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 352291) (lf 6641602569237720039448) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 900814491796176940) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 15973179502) (lf 1925351) (lf 1925351)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 1044953871208480856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 774706005648179230) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1144046255204171888) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 101165002326036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48932092846089) (lf 14362894422) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 7896107275837910876200) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 10403086356) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 17181769832) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 95667712540696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 1144008871808827436) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1130531060825522212) (lf 7315693637) (lf 7315693637)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 9371810764144247308312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325151) (lf 117659421818926) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231))) (node (node (lf 900812294652502150) (lf 10200834072) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739076749) (lf 7084369465202851627036) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 8855337980866691924032) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584177088541540398) (lf 82472499068936) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10537312389) (lf 11677491246) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025317) (lf 8855301933377975222302) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050110474928310) (lf 11006509092) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 972878684850651272) (lf 139646433460291) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 8264925065921484406828) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2089183) (lf 1130522263792844822) (lf 2089183) (lf 2089183)) (node (lf 3440927) (lf 7969885260326791331908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 9372026936926361485336) (lf 3825541157) (lf 3825541157)) (node (lf 1630403) (lf 819754096549871668) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 972885282054144068) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 10469269532) (lf 11610988683) (lf 11610988683)) (node (lf 131404458746023) (lf 8855401011470265925660) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044953874296258696) (lf 1144019866925105216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9372026984762366017710) (lf 7305793433487435923464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87421443301511) (lf 1080963977066709046) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 9371954882630858309662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 137998105182220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358953151) (lf 130854232637496) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10551960965571011592206) (lf 7379409281792660979736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564843) (lf 819749698503360556) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 13288128539) (lf 827427) (lf 827427)) (node (lf 3457325) (lf 1098997064119550032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 6420223628153316507676) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 9371954894725486215220) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461640) (lf 1130538759688732742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745353871) (lf 1080953531370700830) (lf 11745353871) (lf 11745353871)) (node (lf 925743) (lf 7895963155152276619294) (lf 925743) (lf 925743)) (node (lf 130856783495310) (lf 9372026971011221946454) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507124990184) (lf 129751768203276) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7896026205551489900678) (lf 107215269625920) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 95668786282536) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 891797947900542990) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 15570108496) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 7895981166252251250712) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 117659287601196) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 16846340214) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 4899020807) (lf 3359103) (lf 4899020807) (lf 4899020807)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 8265105215404137693238) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144620) (lf 1130537661385048152) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004497941) (lf 819749701120606252) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 14564352149) (lf 1130484879457419272) (lf 14564352149) (lf 14564352149)) (node (lf 134706416615604) (lf 127553281785876) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988168) (lf 1144031966183538774) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 900812292772921384) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 1130511268542185492) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 135256305746036) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 7379508360984463310872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 98967723868206) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1130537657895387172) (lf 6778560549) (lf 6778560549)) (lf 3342667))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 88858040197222780681601030) (lf 7084369463003828371480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234859) (lf 8855220867485170778140) (lf 7315234859) (lf 7315234859)) (node (lf 48933166964745) (lf 8855446061760190873654) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876947) (lf 900814494413422636) (lf 10268876947) (lf 10268876947)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 1130493675550572552) (lf 16443449493) (lf 16443449493)) (node (lf 13798700558169410289718) (lf 108861718052886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119307280507017) (lf 16107044931) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 9371909852132142661672) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1130534358286712852) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 9371846792941266337816) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 9371954891426951331886) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 138001057972280) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033287691) (lf 83571205759000) (lf 5033287691) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 9371765730346996776988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 117660629778496) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 101164197019656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17044108140563) (lf 864790095440904244) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 8855337962174994251806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 698136016963354636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 101166210285606) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 6715317487938654404632) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1130538756467507222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 8560262135479863541828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 6420178592157042720796) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 105565196386356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040680) (lf 1130537660042870852) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 774704907278172292) (lf 85770229014556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071952929991475342) (lf 123155772080156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1605772) (lf 1080973870054113352) (lf 1605772) (lf 1605772)) (node (lf 62129856913489) (lf 972852292208951304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 100063880175670) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 1144001175227432990) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1130533258238197772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 13153992772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999886538786652302) (lf 9371657641756916432920) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 942147) (lf 14496235547) (lf 942147) (lf 942147)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468516) (lf 92369446043676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430052551) (lf 139650057355316) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 138004547862608) (lf 7449976939) (lf 7449976939))) (node (node (lf 663567) (lf 107212987924510) (lf 663567) (lf 663567)) (node (lf 7583834157) (lf 6420241643651337650206) (lf 7583834157) (lf 7583834157)) (node (lf 1513271053890756680) (lf 1080987064193646688) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346069) (lf 13423370312) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 98967321215016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1130531059349127182) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 2097232) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 9371720692151699734552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 1008900882853265452) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 137999850012710) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 810737553325326360) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 6715425576528734748700) (lf 7315234829) (lf 7315234829)) (node (lf 44535120437257) (lf 131953610063926) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 11544059948) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 9371756724247253647390) (lf 64325255864341) (lf 64325255864341)) (node (lf 134154915823764) (lf 882790748243132424) (lf 134154915823764) (lf 134154915823764)) (node (lf 140204310323415) (lf 17181098006) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007061) (lf 131954482577520) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 9371954888128416448552) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 963853891463200792) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922744) (lf 1144009971320455214) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 1130534360702631992) (lf 15638257831) (lf 15638257831))) (node (node (lf 765696608578928779) (lf 711654507528044572) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906181) (lf 123158187999296) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718443) (lf 118756383326216) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 12080930868) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 8855401012569777553438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 738675560435449868) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050138345532) (lf 135251071254566) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606860) (lf 8264843990133075312664) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 98967589650476) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401323098192) (lf 16845684774) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 7895918118056491204636) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369576645) (lf 109963242962996) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960214593576) (lf 972886381565771846) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3154370575) (lf 774706001822973982) (lf 3154370575) (lf 3154370575)) (node (lf 3154485289) (lf 9372026939125384740892) (lf 3154485289) (lf 3154485289)) (node (lf 14966907023) (lf 1144024264971616328) (lf 14966907023) (lf 14966907023)) (node (lf 7584194665) (lf 90169349013516) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532423) (lf 1008913531800387648) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 7895981175048344272936) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 10403037198) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419248833) (lf 17181474884) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 16846225512) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 6641602571436743295004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503909063) (lf 8855301946572114755638) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 135250333057104) (lf 16040943787) (lf 16040943787))) (node (node (lf 663561) (lf 1080956280485314600) (lf 663561) (lf 663561)) (node (lf 925761) (lf 7895981169550786134046) (lf 925761) (lf 925761)) (node (lf 1990867) (lf 1144037459111149664) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 828740402130911246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 1080981571400237142) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 100066832859176) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 1130538755930636302) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 135254426697816) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 7895990173451506008088) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058205) (lf 9372026947921477763116) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 8855301930079440338968) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 109962840309806) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 1130533259983028262) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 864774695835664408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125901) (lf 98966515908636) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 139650191573046) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291503) (lf 78074452492296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876933) (lf 1144021519279570988) (lf 10268876933) (lf 10268876933)) (node (lf 134702322573477) (lf 7379562407478526738462) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254355) (lf 137997836746760) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050111280365750) (lf 1153040261929697302) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 972878684850667668) (lf 17046986878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 7084333445201925619756) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827031) (lf 1130511268676403222) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 972878680488017976) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 9371954879332323426328) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1130512371275055172) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 819740898585133084) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 109961632350236) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 9372026958916594040896) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203773452463) (lf 17180983304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87421443301523) (lf 864791194952532022) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 8855446048566051340318) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1130504670935449612) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544365527102) (lf 118759604551736) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 846763051944411276) (lf 6346391613663047041048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 7896026213243641315372) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 13153894427) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 1044953867785797712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 711654511353249820) (lf 101716168335497) (lf 101716168335497)) (node (lf 1876165) (lf 117659824472116) (lf 1876165) (lf 1876165)) (node (lf 132506789388489) (lf 1130533262130511942) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 900806791725080606) (lf 96217938911367) (lf 96217938911367)) (node (lf 385065) (lf 6346436652957855711262) (lf 385065) (lf 385065)) (node (lf 14899789966) (lf 9371954913417183887446) (lf 14899789966) (lf 14899789966)) (node (lf 141303419363565) (lf 108861046964236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 7379481348182792060968) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1130504671069667342) (lf 15101272279) (lf 15101272279)) (node (lf 1157564758318907584) (lf 135253218738246) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 417827) (lf 6715389545532692463640) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 9371846803936382615596) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 16846274670) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 8855337975369133785142) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930661) (lf 1130531064315183192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 6715398556030482104350) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 17046683772) (lf 16309182611) (lf 16309182611)) (node (lf 1675403390463279156) (lf 107762072190996) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10330428896601853558792) (lf 117656066375747) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 8265042157312772997160) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 1130493676355878932) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 134156257230956) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 783709906368053272) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 7084360467899201519662) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 8265042148516679974936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 140754334040102) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812294652502148) (lf 10939990040) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846771849111306380) (lf 7896026204447548293148) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99135164195684672269221896) (lf 109964048269376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735787) (lf 6124994647185017716744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147990677) (lf 13087653934) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1130534357481406472) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372058511608756486326) (lf 127554355527716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 139651063988348) (lf 237595) (lf 237595)) (node (lf 864792845361676440) (lf 8855220876281263800364) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 1130531059885998102) (lf 1826975) (lf 1826975)) (node (lf 3490079) (lf 1153030369411907652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 10201563160) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 1130522266879852612) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 8855401035659521736776) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1974385) (lf 882780299124572168) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 12215148598) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 131951999451166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 972862741059141644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099734106334) (lf 134152767569976) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399830) (lf 8264852997332330070040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564827) (lf 9371765739143089799212) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 13288824902) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 1108004263508508752) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764852231) (lf 3228021) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 6641584557038233780252) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 131953475846196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461608) (lf 140754334302278) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 783713206178758790) (lf 10940039198) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362444841) (lf 8264898036627138740254) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192777) (lf 14362312790) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541484) (lf 134149814779916) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7896026205551422750854) (lf 1144019866924638272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 9371729708147047514152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 85221681266702) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 15838576720) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 963864886579478572) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 2097179) (lf 1925315) (lf 1925315)) (lf 3506497))) (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 8855401025763917086774) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177963) (lf 1130538760896692312) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004465157) (lf 864785690750451747) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 95668115193886) (lf 12282388627) (lf 12282388627)) (node (lf 16443400389) (lf 1130485978969063432) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 15033720928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 8265105207707556298792) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 1130512368053829652) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 17181868148) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 8855247886883911794712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 810743598760230958) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1130538757407031332) (lf 15906709733) (lf 15906709733)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p31370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c68528838a25f0abc10545f9886617e422445458fae1fd423045438a8615bc2a2512d8ab644ae2768540a2530cec88948418fae210432351278c4614842315125a20a016441f80850ee7207c3b95123830e01a404d43678c6e01b4239436586ca0eec1b351218c02198284ac1d12129444e0e99112a23f104480c511d82b6003c04b511b83a60cd411c820d2172193288cc53308e5445e007800b02a944560058156a227186c030820ca223074c0788165066608343bfc1350f6a214c3bf432f84c612d404e432b865e0ecc195510f83421c8c2c284090e6a3f740df510d8b2e119c29e458f8b1e16c281ac0792069442e089850ea07716442d9473f8b3a1aa439f4f7f883640ea78fc15d18920f8c5d2415d87b20f4c1ea8bb082b3057400b81589e033c047bf8f1f04863ce27bfc247049e3c6a780ceb11d4e09147514efb9efe3c941888f009de33bc477d8f3702ca3c2a778d10b1dea05b4778510b82e6059c782510981e6048a883c55f0b611ef642c87bca20b186432551038c220802880c5010af143fe05480c6a1fb1b9c37e50fb8dce183437e434d81a6009a1a3c34d068e0f3a87cc41306bd43de07981568b9b172c2e686bca1eb15c426b50f38c124092878c61b00ca192c3aec75d107143be08f8328a1db02a406f50eb8b2e15e2874c7250ea91c7680a83cf0dda0c1238cc7190bae1c72804c1a5201215e2873c10b1f91089631c8224a1cb103482150e38b2213520e4c59f03911f561d787e30fa9220e1a088830f9321b43e450e18c621cec38b50df8d521d520e5c419039506d60d181b4a1bb16542d850db89de1bba42ec87110b943660ee8279004d435e7eb83950245435619a820ca1a71034213475d8eba1fbc23050d18032179a867c62708c310d423050cd886a0194231486190a62182865c2f9079d43260ed86350bcd431e7f5876ea18b164426b50c384ae18d40358220a183019c8474e9581da03bc74a47a58f4a42fe43887708f7f219c3df50bd8c9242ee10590b99fd620e23ffc81f0ffd42de24d84811a2542d613b82c2a16738c41858d88a163019c26b50af8d76037c26b50ad8bce1c9c855c6eb0af121d62d1875a83d7074481681ea8e5715fc395876790ea1d9c854c8230b511cae2bf872aa14f0f5c21044478866111a22ec43508b9429643787eea147428c79682291e3d428e12082351e31079e0e881e6a14301a404b509f80ce427603684d68e571c84395509b8c521972374c7270dd1426621985ef091a111a84bc5910b611ba63748578a12b0c2c2f8803903d1424e2f784910c9542461c087af10de1f2a847c277015a037a765cecb01da03847744ecb9d96039c76c508d8b4210743a24fef882a3fba845c44d098d422639285990e261d0a843c1a1080204a40df5085905220ac3ef5083834a0722840c5930e4a1d3483fc4110e8910c63b4879c885f0764021860f063a09740ff409f88620ec4217409d813e002c04e507d8b561cdc83dc87d104141e6412878790da1e1a83bc41b0e8d41d60ed834f04b2088a839c6c90c2a1932838c5f103cd41be2988472a0db02b415a80dea0d718dc37383530e3541a618083cea0cf0be41b0506590de20e2831c0f302b51d1e3928746a0c310ec0ec8051004d1de62768578800b00140008778909721bc425505f902620ea3f5c81f0fd51de608087790aa9204e43887a48f5b1b9c38d47658eca1eb2057c1a9015d202e42988128f33202c3cc505d8c6618ec162476d8f4216ac3b6882ca09b41343cc505b8d1e0b2282cc725044a18d431c8746a0af18e4111505583b60892829c0f302a9414606e82c8a09f0fc40d9504d90fe2082825c11d0216009a824c107022e009a823c5dd0df9411606e904384ee0b22820c4d11ea140fe81885aaa07b0e5480e41cb8b3e069406e81caa0771c942ce86bb0e8940e60ed863b044940be27685108eef219c3bb5029834640ba3bdc8530ef5211643388448ef340a43bc503790e21f9a81ac63b0445200e43f8802a0671e3c41150319fc6208a405c87f10e5201e415880a8ed31da4403502f87d606d2816c7eb103e1eaa815c3e9202540a643888108e831c943a04007800e00042f784470c96409e3f3887110754096335868c8ccb09dc16241f184ee1a2c0f882a08cc7198c2e58664a0471dac43c5021816219cc809501f8c621c5a7ffc3e11ffd40761f48426a0370e54213501987223f52166c36907860b3280bc0c1036940560ee81df079d404e13b82a49fe71c847f950119fee1082807c7db0f1f21dc3c7500d83da402e1f6829ea01303d40e447c390ee1f0a803c43f0af10a9e06181f7054d401618a8ffaa00703e4800c6f10a1d3ffe2bf86790e5d3ff617c8ffb84ee0fb41e74ff9833e15fc0d64ff79fc61f6a7fac3ef02223f227f9c57f0e593fc608c819c9fdf069409f81c89fdb1e8c7f5c86f0f5d1f863b687e09fd303cc0134fe7834a072a7f2c4ed0a1d3f8e43b88749fc31f647efc87f0f313f76442879f90561e7a43ec87f10f93f6e05882a49fb3109c1d983609faf0e3c7eac3e7084d3f4e1f682a09fa321f443f87d89f9f068c0628fcd87e206d23b5c76b0f2906ce0d1811303653f2e2ee85d5034a07240a0813f0e353f260d181b29f8f067c2be83d703593f160d0858707f606fa2d7c093033916b62d785670b59) (ReplayFast.packedGroup 6 0x193c2db864ca34f1824265519b80da21a28bfc5a1039937b66f68def0af10b3620982cca2d7167c0e347618ec21eda8aed0272239456e85c911ca24f16442b2512580ba0ab430d820aa23b17bc324511b8c6611ca82cd1372285017e02f9058a1ab1ee486750bb830e025a838c5ed0c9d41962b784d6a0b3433c31382ad0f713ffe3a7809e9f1b16547f347b98fea1ee41054f85849608c47c24f8b8b22136a7c4c635044121fe43f8f8d08ee3e2a43fc48b08fe3e2243bc59f083a3f9a004c77b001121b631d847290d318b4239486782ce457240ac16710292166037911c90a7186c88d48378912449241ac61b20c920ce2f5915a9063186c85d482b8c36466a3bfc0650efd20a603290d4903f076c82c481d8d8a45fa2dec0610b79206e0329126903301948b541d183a241c20d6c19f035906ee0d081ba838306840e041e583a207920f4c1d103d106be0cf81ae888710cc221444588661112225c433089506fe0d081be837b06840de420783a6081a231c43508c5082e0e9820a8413074c10447398e461ce239ac7230e691cce39187328fc71c847ff472d8e421cb2232c43508c91cbe390872e8e6f1c8c39b47a18fc61e823cbc7e30f2d1e2e3f1878a8fa720ac3e947d7905620a23c4c82b0f1109d63eb82748ec71f5c3b147758fae1dd23ddc81f0f751d8640f87608fe7207c3f947f790b21fda3e2c86d0f891f4643b87d08ebf21dc3af47f990fe1fe23e3c87f0f8d13ae42984ea85ef214c17b481790a621a23e0c8670f81172641b85c8900320d42e447fd906617223fdc8310b9115b640e856c8ff3205c2b647d3903615b23e8c8190ad913ae40084ea89831ff426047c18ff213023ddc7fb09810ebe3e983ae8ebf1f441d742f78f820bda13ac7bb04e900263af80088ec31d8400447638ec6002230fc05f0c3d163e2ab858e865f0644197514380ca450a1b3c43d06cd440e0ec9102a1b71c9c86d473f8e4a1cfa867c065219d42561229094a03b103480e507f8e4a41fa836c07120d93f360d18fcc81ef069c07b46ef8e4e1bba140c1dd05011d0e39287428e8b1c943a2422183b6088210fc1db043d06c60d181b0836f068c0db420183b208020ffc1d903fd07f60ec81fc843b076c10e46718e5219c2239c43d08e50c160ef830483f707640fd41c7834a071a0e6c1a5039907160d281c49fe70f947f9435d80ea0d728c1c59d230521c631b8870a0eb01d483a5089882e4222846c725211940e603c9038a2770f0c1de8360a0d704dc0135057892244ea81ac25720690aa629d906a841b186c0e9905704190a8e15183b50551469635686dc8b731a642dc8646a3471b2432350c3824642f600e80c6a0cb08d485e4ffd895610f429883668f5f18643d7906522091e562098ffc857b1e541d7882b0fa5088e12b806b03b6430c31a82b7057a088a8d0c06b04ae451a3dcc7d70f71460639d8718a2b7092c8c047ef8472456a3d7c1d3086a1ebc3f7820d08c60cc428a815a8447088c1a1c343079d42ee11a81d320e60abc85d47818dca148419d8780a17b074c15786c92179467e85c86488a8b18642a2519d8c321d7289dc03b2126409c224486b847244ea3c0c1350e0e21ac3c0519b8472189482bd0b90c950d760ed835d20ad46668988648a32f076c1a88639043d46562cf84d4a28f076c8a34449886617bc2245189886a46228c9c5ed0c9546460e9820ca2b7074c30d915a844b01d40ed835d0449463e30c8460a06b076c81a518d805a05c4042518b81aa009a8c4c51b08c544be0e9912ea06b0d3c81a51878bde18543648648a28f18e48a35185a04e44128c1c6bb20ed46063678648a2f7062c8bd511980ee446227ec4fd0af1133e267857890e310f403b853b08e520be34c85c9109a21c4417511180c2444283ec58520f9213e433884ea2ff0a3c2fa91568eff0cec290877f228545e6313806503a60abc8bc517d831a45ee020809aa2f3199c105869910af1ee43eb8856a2ef0c3c50048638f721bdc3eb8862a2eb1d248b9c5930b651f3e43f87cf075d45c6208874b085945be1f6832c8dcf1b9c38a50d58a3643528b6c7750fae1fd422fc43508bd435621a82370c4e43548b5c333228545a60c6886f8082025a407c7ef10de203c2aa513f80ca44fc8a1516783b640d28b2c181013545660329158a27f44fc3dc481581e204d42aa87810fae205286ad13708c51f9e3f3887100ca43528b1c62700ca15128b0c40b06be0ecc213515f8c5e096c8a4c4b32291457601d80f1089204d43f2877d90de1df22dec5bd0b6e456e199820ca2b3188c89b8624a2834504042462583a618928abc6670cf94556301865ea2a7145438c41c9839243b288cc62d087a12a488c51518bb2176c013514f868a0f3a893c4350676449c8a19137a26e1fca837c43d0c5612a4837461f8c3e11821adc14703350d5e1ab835b079d21ae3eb886aa29b21c441785c890cb076c111485b8e0e216c4378864a29718b425291498c06198286ac7f1219d189631290d4a28f0d4411150638306418a8a2c78f0f3542fe85f87e6a287074c313820ca0eb18bc83a51418eea44fe3eb87f5219d188e21a86230a32118a89ec41d0b42420a420c8410f7144ee199830f2122444a89cd0370fe115162a287b8a26f207c3db51358bba1af2297c52f0a5714ac2bc51338c96)) (q (ReplayFast.packedGroup 6 0x4cfe0d381a50a66055a325c6170c954cf60fb829ea6770c444975339846e05d40425151834e06a48a853378ae618a431684d4a66b17fc36a865c908f1b0432347eb908e1fac2234d3b81de03a469d53338b0e4c0a110c62f04414cc624d8e38a65f069c0d481fd03b217440134d0987f61082682cd05045208fc6844d059bca08cc682532d902620ec323532b825606f2407c519101e188a994c20f071a09b2993c67f0d0a179a992c57b20221cba991c7c90fb94c860ee81db05854c7e2be928e829f052c0a78026a63b13b42ac850ca63709f416453198876131298bc4150b36054484153158b06161465553138afa3e8a0e3c59b0282071a988c59b0282420a987c57d1f4640cc2d4530d8afa3e8c985d0330b554c2682685aca60f194423684b6a60b03040db530383824c0682685a8a5ff156c97752fd90fa3f7c20492d703821a3c06484dca21f165c26e4fb189da165c2338559221a14fc37f8125221d3e8e1f080b5035d2c8e2c2858716453b267d18ec908fa3ec297dc20f058d0b2e0398546858f0b2c1de82c6a5f3044c0d852f78d761d5a97ac20f06c94bce3a492e78d564b9a96cc71325b14bc6627836d18f14bbe089850ca5db083c975d13b05894ba620b871aa5cf106c3a252e58822109a971c4f501ed4b86206901aa5bf01c410e52dda2ce136296dc87110da0d8296cc14706c54b5e204858d0e6d4a8e07c92a2a5ab103480c51358bae44d2969c211042e0e6a968c34f00ea414a8b9c74d22e54b3e064905aa59b083c16252cb876a0ec41d9820f058a1cec1b052c98a6211ca963c211004d4b1610b90f8a5871c2c38886818d0e1a042f351e987fa1cd2403c40b23d114964038524a5830e2421352bf8d261cda95ec2f90651085610a835e9f9b3f347e480470172040c01352bb8f921e7210fc21f20721ad426c52b98c6a087a95bc6ab08360b1495ac07105914ace43e8736a5631ab416252af89e203da956c60b03fd4aae1f2857f0ce61cba954c11106514a9e1f49284a54b13b429f52a38de20ca2950c11906514a7e2b09096a53b01c4013529b90f21f5c2d252998e9e40ea94bc5951fdd4a56204873525273f740e052918e0a3362947c0fd03594a361e182a0a51710443a6842ca513047c7e452878fa62212942c40d08594a0e20682c8a50313ec2bc527f8e0a1cd293ec395013d201e4038884a4f71e3c3c2527988160e0c7ea4f11824a1bfc1b14eb9841e0b0a750c40b071610aa74fcf111d4201940318e9e9d433c4475c80611d413c4602a805700b23c4291cc5fd247149de0c090f6a4eb1814939c04303f949c68cd84ad028e026a8cdc4ad23353fa60378fe8a4df189c10551ed80e247b2936c61b0be249ae3698648a367145419891b29f1301c47c452698c36192a933c02d0926111a932c04903f9498e3f38446a49b013492652618bfa47d292fc59b1fcd497612a81fea4b708843ca8864a4b31b4c2db52578be248e292ac7db084119be3378280a4a71afc2db52218be2185436492212471494629685290af11dee3bd81e8a33318548cc521180a24842927c5fb2471484612a9210a25f1884897524d84be1814925c31b03fd1a76186924a8d37180432e45bf8d3616fc34e524b8bf607a2924c5fd088d491e17c83628ef71dec08052458c0612bc33052438c5a12a433052418c7608820fdc31903f548fe035809aa47b1b4c2408648a477061c85050bb80ce42ea91cc0350516079a91bc03b061607a291ac4b50086098489152338a2a1192918c06106664642917c60f03fd48b61f69012a457181425692298c5a1982913c13b01ed489603481850135488e130804300d6484285cc60503f9424e11a91b12172424a910c81310761922875c4ed21d5487e01e85fd088e0c2c90ec7ed0eca07a290dc0650c4e44ba90cd1bf0f45485e8e0864885330904248921683f70a640fd47b98f72118a773c6291dcd485e2fe921583ce484e8168446a42318bc302920f90ca08840ff879503f9483630881fea41718440fe5209a312146c407520780d2061404a5205808607ea901c59709b5480603684ad013147fe2cf90828ef71dec3d451fd808a12cc04c4b6b86d60d941998b6aa3f70fbc7e451f9807a17c48fbc649107640dc22351f5807a111a8adc61b22b547ce30d823b041547c63138065055e4352222c03b088947be34486dca30b17bc8c291b4a3db0afc31a90549f130afc7c451eb804e052406f515da2ba46d28c4c063231147a61c58426a3a30a5c33691d0a3cf102c21451e58b521f4441151e3849616da8f0c2f90649477e31c8220a3bb220439b51db84fe179a8ecc2c9078609f401380f723af15bc26d5027a04e16da8eac0f7004d474e2b984d6a27344e430f51d181560a028e7c41108594736207842ca39728e42a68cd8a39318a42ff86d50cbd471e3c78fc68c8b17b432251c58bd61b3432247ef80c21fba8e1c7f90f19456e89286d322b5466623086c72331470641c91bfa14a433a8dec6eb0e3544ce30c84610bde44ca8ddc5a11fcd46e62f7864aa36f043407b51b5806e42628d9d191226e118a8d8c2ad04152106420820aa35f18ac33051ad87d63f228d5c40f038946a6199913e9f0f1ab43314ee78db21972327c64f1dcd3e1612d806b01313e0e31586e68c9f039c78e464d9f0a3e1c11a8f828b6f) (ReplayFast.packedGroup 6 0x31c14188151a1e3562619cdd126d2130c6c0807d186642fc04c80971a7610f49b3935b04ce06146e68dad1a9e363c6e48db90c3601848494d3b9ba206a40d180c70506360403e88151c7a35946f98e411a1f17f46a94c33a6d237440d481a3018e1a2c69d476f8bfa00f4687407d9ba230cc21e876f26d201b4255936726964544693935d00fa19746cdc097013206441334d3b80fa1972619c0531a0230cc6e8936923a6349c2618d3b1a4e20546e88d811ac934ee69d8e4b08f638e2619cc331b991df62b9877d09a936060d181a9053a031a6acce351c0a017c6ac4d65834606a406382830ae615dc0d28d650bde354c6f68f1d0c3248f441c87e721da46fc9a784d49acb15cc0d28e351c7237ac30c86d30be2192441c87ed237e43b470282bf09a9357e71a830b1c0935762b985771bda3794185c0650615354e01e92149a1f17e4188921c9867014c61984b51a0130ce6e8909b26911fb671c80e71ab11f9e78e80e71aa51dbe0298d00878b00f42fe81e680fb068c0d48689018d014e6e88053078a11d484d807d26911d96039935a878b01f41e28dbe80fb01f421e93670eca4d6c3b7476580e61dba1e2ce531ba21d949ac8e5308b6374402985ff0ae619ac36a868d053a0f1426b877d01de38343f38d648efb06a40d282bf00e2037a3b7c0ef1ab90f160778f1c826b006c868407d80fa002c6938dd100a604d49a4430b8c4e435203ec00b1a4e012c0298dd107920efc316807d04060c2c837911909524cd416283c51b86123c6dc43c5878a0efc10183691baa376c6c7833b18050c2e023804b0fda0c2c0778d808617012c9a980570052205418587710ede40dc7f5912f088e01246e885fd026a37e2185d18d01de398209ac5ff0cd61b54061868c80fb3744029800b1a4e011c024807d1b5a04d42bb800b1a4e012c023850c826b002c2ff83b7078a41bc88c84a91abe0c9499880ef1b023c747378d9b1c4a0c2c19b8c3280fb014c0058d270092011c0258d0f091e37442ff88151c1a360403e8081091e11d4434851526a63c7483791190bfa39bc6cd80f11abe389491b83370f461df409a4d5f84b2490a687c00b1a4e012c3f6c0ef1c71014e03d8dd11ca6014c2618d0f1b9911260ec8049004d014e6e68e531ba203bc02980311ac9014e07780531abe394c02980ef089210f43f69367009638e23f6c05301de112470081a7035238248308f1d1cd238342f887ec9c134d6c0718d589c0301cc6ae47ed80ae20d2224c0ef00a6394c6af88151ba21fb4224883a9abf13446aec0e31abd112681b84488fdb461c73440539ca637449a480530ecb00c42618db880a720546e881a30352014c07780c708920a0c14e87ed0eca3c72224c4491ac9014e6e8800b00a640dc22480ef1ac9014e02987f1231e36fa029c1a9034a016402b80531c12357415f80de8ecb1d940e84d65898638e2697d03f0e5d3496818872e902b37441138815265e49246828d271c2601c49978815049a038c6b24815a66e20541138d051a4e002c85c85ff0d12197a682c0491a5d205640a82271a0a18bc70093551a49380640a8d05044e08fc3178e0126ab17fc9af52b587920efc8cb92b5228d4d4628e8c80a65f205468052499b52091c6e64d7583020252697c60b053a07f240acd751b5a01ac40a82271a4e4cbc6974d75902a08c46d94815844e15cc2bb924902c206440c2936b26a2076c8a38d430a824d5440a886d1c7a363c6df8dc91bb6018c407481583b606140c8818b034e06a423a808f22a2009c432843d0662363c6df8d7500c6372428d8814a6ab06442b981850aee451c2a0919b26a94d4692481850322089c2b9857726ae39d42ff84ad26a2466a9abd3571ce94dae113806700d601b473a857326d54cbe14e932ea6d7472426e5249a4924da6005803f1a4d4d2e0d381a92695492685f9248a3a7019c8e95249844e025285fc573213d1dee85f918c8bf717ec188877a8fcf1f9c9245367834e06a40ed8079004d4d960d181a9018e012c262535d834e06a49ae53638b1a0702695c5eb04761922075c0eb1a55495e2bf83e50e5d49067f08420a42701e49204e759b9a08d46d64e138466093470941018c36495a004c009020120a624388289ca7349c69580e101d2353c0338d009c9f00f42fe9213247138f671e8e5308f612447274e3d9c6a39042428e3c9ca739d4729534b8ba2174c0134e7588f239d269dc481091a38d2693cd3b1a4e076c9a55361887a1352997c043265d4d7e36d865e9a5f36a411e8db29a4f0f241df81a9034a349c69782c501bd34be6938d2f26bd37566d682af1ba94d7e2688dbe9a4f370c0768d26a697131c6a1c1a7035210ec02280269a6701142634d279b86039c6934d2fa696370c69d84cb01da116c2b98d331a5e131c9af8d430966426c26a535f84521204936d1c124d94d760ec8043004d4d6e1e483bf0352069406f84d105894d6622d9348a13717fc36a909aa6af089c2b99355a39213529a9d3531c7a123c73053538926126471c5351a35e1502998c3bf078a41bc88c8362a08f15cc26e4feda08e1a3268acfed225d343e68784952661343e68a848d1a1d495e99692569a7734ec680534f857e37929a6c34f04dd4d2e0d381a920c2131a9a4c57309a94d1e1209256a68b01642315343806211229a0c66b2191))) (q (q (ReplayFast.packedGroup 6 0x139c2df53c785ca2f9413b86650c724e4494ac65b25294f16644837514654f0e1e182c48ae74ec4676857318b14f0609f81cc8ae715cc9dfc2e517c94d7632d935ca77b195c36e53bb8cae4d7a9dcc6f121df0fbc877457385f21aac20d872504ee3fec332857300a6076c83b8673251e4c64358935ea7634ec49db481f829e420a112c225103e01c46b251bb903e01c48dd53b785b20bbc61053b5825a05ea9d9c0b11b994ec67098ceca75f33945f292a9158d476e1e183b50792476a514ca29026626fa9d6c3c3076a0c9a9d5c0d1004d4ea60828026a74f420c804815aa74b282c63e812b16251f7e1938329009a07f23c4c7890fbd4e7e5dc837513bd411620d9044a00b0bec01345678ace32ba3ffc3e30afe4b44811872e8acf33b462c90050ffe4e7c2b39394a7470fbc80a90aba00e42ac2f3539992fe260c99345678ce60dac94493a1070a0e4c0e583d9272e10843ec87db1fbe3f8c39785670afe4e64550535f8e224d7a9d0c2eb05ca2d429cfcced18b240142ce86a909aa1b7425284c4a7230b149c882c8a73b18dc38d539b8e4a41dc2bc86370dd614dc38d5365a6ca132a8edd01523b60f3a9ccc9af210e29429cbc3fb07ee2c4a9cac2d905ca2e729c9c04921fd4e2e1fc938aa28f01c48a3539180e22192961c6a90b3a105c9618746a71f418c19647ff995e1a243ff538da11e43b4806538b87ee301a821c41b20854e2617e83cea70f10ec21e84b6a70b033c0e041bb826606ea9c1c119065921562e785cb0e351ffe6ae86a90dba196c9be44e790aa1ffc2735381879e405413d85e6a6ff2e2c03f8a32a56f49048434d5d87da1c9420d86ab04ee199495b82a1062a35747fd85730e8d4df617582d916b140168028caea6f701ac10e5005a6f64de433983d906d61c9416c82ef26ce30841c2841b190e40141fb80b108421f6c3c78dcd26f9401613b83ed00a6401414f537d818a2b129bdd37326f10a060568280a6f30bbc1728be2a6ef11342b18512a6eb0c541e7537387da0b641779367184207b494653718162132a9b7c5a1083a1d1a9b6c6f710c21ff29b5c11f036d4da61f680c5036e0c6c151536785d60bbc5c4535f8e16179a9aec20f012609b29adc27b0ce14d661fb9010a6af1f84210535386a6420a9a7c6ab269d4bbe2b192eea69f196c36e534b8b16070299fc0c509954ce61f89337818a0a9299ac0cf266304a40dd46b18d6219c2564d2a915914cbe20a83cea6571134262528987de4a22992c1330b1606fa97fc3ed023e4b6606281b6a5a315fc7d152c985d60b641728b8f184e2fa40f682771fa54afe86a81fd008612fa954c7e30afe408c7d152a383ea179a94ec6a10d4a179a94ac0931b014a3e1f681f9251b09dc150527f8d461a9c2f3526389c6498a93bc477233941f6391907ca17f426c85f420d89020832695c61b1a5549d61ec9324a4df015c99c4299807a0a628ccc481233146162409184a47b186491e515d891a45728adc48d22b544ce23d9132a1f3101c95f4c33a1f230ca325c5ed0c95497620b92d8a49313b497f52378b164caa910c58d252948561f792a8a4170f7494751f3848248828d8c05d236113ae21c84ea85ef075c17b427583aa09d23e0c4370f81130621b84c08f7710dc3dd486b82ca21aa818c58d206139be2018e6e9b9b0f946e651d380ca49ba8d3c077267d00ee01d85f8a33f060c968518780d249da8bfc60524b907ee02481faa24b08d48925151881e3e3280bc1a3202d440e1f581b2839b167c0e64d5f8c16357a87cc43d26cd4356028920a90db098493a407980f221b2868c051220542fe2d0908d1bda3fbc318871aa12710247ef887d2125426e2079310a127163481881bf0dfe04942a0507f88361adc1098664a08f3f240da80a9209540fe08e81b6a063102439a4fcd87ca15fc3c78fe3035a4a8c7f94eb9841e43e2737c58924fd39a60df83370e69073620c80dd0399398626a85791c9718dc29b84729c8316142d44e3da34e131a71cc3f11f9938d610986a70cc938963a5907e9c271d6c7bf4d418b0615f42d44d3f9a8234fc2bc403387620a82004c0a300660022706c58b025606fa704c5870e4616ac83e88210d1e3f7c87280c9038138162ca874f0b6538062d48df9a0f61cd26f9c4131d7137b62d0841d0e8537ae09f841506bd3796354908c9bab0b1416480a9253937461f6928d064d37362bf81ae9b730ef41d88689054936b626d90ed00e613523a0c41b0d561d026c0c1ed04dd359620e917e9abf012414e82009abb09448a34d5980ae47ca14dc60b053607f26a9d03724c134ee875919a9867129403c8b73a1d621a240ac06901e606040ad47ed825604b458a47e796ba0b645b94449834e06a4224477d8a621c62327c6372591083603291988417467c105415f8666083203ec06f02bd014e0298d0126d220546e881a7034606a403e84750c9e349c0638d8109860a0c3f681db004e10f43be87e68fdb4da40d481a30c9e349c06382831ba2130c6c0807d08ea20540d287ed21da4d6c1558d5d1a1e357a3f6c64f1a4e4da46e88d8100fa11d426181a90346031c14188150fcf1fb468787e68c9f01f423a93691ba201b403580671ca636042618d3b0c9d01f6729936900fa37446c084c318664544036806b00ce193c69d8e3d0c52411a69dc1a90346) (ReplayFast.packedGroup 6 0x19c9c6431b8ea2027a084d2c907da10b47fd94272852076ca07827707da507c92e85d90c6a04246ea829f063606da92ed4272866503a7fdd42f284e0e3c1c89429281e09dc67594350c7218d410d862f21ca4cf406491831716497403f8d011ff549764df925d146d50d61f6940f284e10b4a19c383071e50a413b9391285a50c63568750821304248fd542f8396503a7fdcd031d623fec12083151d454cf61f6941d2679497620493630f364974563542d8d76460c31c9390a8530fb4a14842ca85711ec7615429a81e1994356940f0cca1aec3a84fdd88123f7292ec3e524b94cf699e8094a84f4074a07542585f20d7aa07c225281e32baa11c295079d5086841806f1fcd507e1f6811b017e06daa07d40f1845504e2b79082a81f503c1c79412a83b00fc04a541b869a0712686cd0d0496346aa0cd4131845505e3158746a82b423c87682a4a8270b5c5c5541188ce502aa07c22507da109c657540d807e025aa05c59709a9502603393e10129501e3158716a7e3019c04c93e1801a037a9eac55b032d321e6438c06a77f162c2048e6f02664efa643cc871626323478cc40520a1090e9ea8243046e3c629eacea504563a8a9e8d3d1047208dc75853d19e5a093c75246c19ed63db43608f68a6fb18ac38d85cf0cbd4dce2cf834d09b54b7e2cf908327e23f9a964c225195d4ae6034815aa51f1bfc39c4fdd84ee0b0c33280c90d1e3f749b14ce7a0a2339a92ac06b23bd443e0358864a0a31a4c8358fdd9fba4b5a10ac14d0429089620f82249abb162487c4b7784ee2dda343c687251d2dde20c905096db02fc14f434182520d02425c1252105210e4258842844b4a241124ac58b2e105c38994029417163484349afa57240e496f910e89cf01fc0408b76844b0bbc11293b726ce4dcc6738ac504ee403433983d927a90896175822509ce2e2c209827707da07b41c2820f0542199436a826689cf0be416c83ed26fa309454281ed070a0f6419383250de203e42738ff8844b0bac730827727a2398413b83ed014a0f6411283fd0d120a840f693e114164952112c0a505d639844d78307044a1a2413b82eb07da4b241508d5d03da2db29e9c3f706ea10825b6ca0b16ee02740408ea6935f0f6413b83ed135e272c2bf81ed201a0a84058867327a5282e505837f06ea2db2505ca0b06e6272a50fc07f0106287a8ddc5a1083a46eaa02c3d90e59500e3548746a80328cc1bf8b8aa7ff43a46f153fd984641ac59c50518d5a41429fdc3bb05f64fe61a68fe6a7ef451483553f58cfe19c29f9c11906554fc609b834ca7df1a2415153ed8c160cb29f5c27f0ce14fa623384b8a7cf308c59c8aa119a54f968c193910c720b129f1c1f306491ade20d86b7058a18e49b753c58d524f129e8c3ed27a22e32052cceb014a0e4c1758b8aa7c30f6417593a124ba29929efc68926e133a62ce86a91b592cde59b8af095932b246744b37966e4aa452853dda6ae221a9ecc46709b14f5e81893bf9fba06fa788d0311e2206fa967c59f0d5a4b3a052c0a5277d4e5608c82fb278d4b3e06e84daa00b077c802446b8d564232052d395014a398413b83d927ad02962358e6105d64e541fe83ed07b2029417c92cf03da083c75c832503020992967c41304ee299492e88810f364f0456f8e69a5ae4b3c9b140a58d7e09dc1f693d107fa0aac1ec8a6516da029492e842111021e6c7378b7f27b22b7c2c68e68a7b305040e6446b88d64f641778ce8a7b737846f18794a7b339842358e12a7af0bbc9b39373158a403433993d58afe02c49e9c72f2047408c6e653498eb6378292ecfe30f1e15fc6e6872f016219cc91650458d764112235c30708d6497434492c8a4bb39849e986ab0836199439282f924ba1e5403c9348a7a71aac20d866504ee0fb48c1863927224f460f693ab8d120a829cac3ed27554e16394827b079d41ae2c6938484eb04f483540a58afe0fb414187db272a1e3c7f18dcd1fe61cbc05285f304e94f3e0338098a79b2e749548a84a797046419242b385662ee29e3c137255d0d3606c834ca78b16743a253b1818a0a7a885c55b09da442a9d5c11125b1398616c8c229093136c06c8e608cd315fc39742758cd209d4424867ca72b1f6c3ec8721033e3f3417987cea71710140e0534b9fc61cba8c5c0db23154cc60d382fb1ff54c162bf83e509ce06b206bc0d727554a5608d93049b63044490a83250c1e07f402481b69543033c202934a8acf11ac657421fa5be087a273d0231fe511ae2b38c592762139c94a822485674b44550422589ce33b462c8567276211ac9c583d9044a4f1479a84210fb23f7c9c582d901ce2bf44f89331180d08962738ced18b2159c9d8846b27160f6439085a1083a1aa49b786ff044a4f1421087d91b620acc179939527160f6421087db07da3f3416c8a849b631aa49b7841d0b42069439284d50c6e119c6d8871aa747119c26a4db18b9e17749d142b38f8e420c79e8db11e4e04943e783410566301a94ad395252a4df29ccc5a11fdd11ae20b86a9273216743a3936108d64f1c9ca446b8352135426d846b01bd4e669b787110e164e6499553c7882e0be439283ed202a0f3c961827b277a4d7a2b9c1090236009a273d3b10ace3164676841b0d5615cc8c193c709cd4f260d1859d27361352273c2ab0d7e11d49e28f3d1e6a)) (q (ReplayFast.packedGroup 6 0x52b617f8eb88cdf13c4277830485730ae433753afa75e1d427ecc20f081e3f62a55c0c91be5220e2018705110639ba3b1c0fb01fe1d8aa54ca3306e23222a53c1cb17ca52961698c2288d71d2c2354fed8c0e3fb29d7c74b275d527e305949ea947085c16154a18c0a07faa4fc04303fd52767ef887d1e220f0c734549b84ee4084440879b1cd1525e3c68fdf27f9524e300865f0bae1bf29f3d0eb27cd0c261f2857f033e1c843cd879f1fc61cbc7f9867306120a9413883aea92319cc2645481828e44b62cb912ca8bb1a2426554378f1e3f8c7fc830f1fe5506635686dea8030c447f953f78fb64fd61fb8420a0430f942bf878f1fc64082734c4091cd14f260208122a64b1004992539f8b961bf29b1c3e50afe1e3443990219b9a4084397531b8f1e06b2906c051241948be3c887c506253176020801702450ffe13983e325a20ffc39093f497f7029462d8a9317f62c1c5d58c5d167a4fda159c2b3180d445e30086fca1ef10342144f99801e005c04a4db1809248ba636c43f0876142a5b8c049008e0c92589cc8919da26fe3828cd2929f1c647cc494d8042004c06345678b1a10240df44e788124d8a18dc65108d212ea052d43703960294675410996262f0a052d39f222e4e7c4df8109014a0e145b840a5a73e50dc4df841305f20c1c052831b0e621aac2b384e7041e3ae41b082c528ee4c6c38983b504fe055c87b802528ba4d7a273c09d2802139a18dd39f137e04244a6831b18da2bc218dd4370826083c18d8cec929b4e7ca4b40a5a73e50dc4df841305f202944a7894d163636c43559497041e3ae41b082c502721c2c38883b504fe4aec2f3811528b936c6052943708260be40848cb127922aac1f78db1041e0c6a9e4c0a5196204245e1943708260be49688f110f194e7e93c89bea22f04249bc49bf937e0424656d49b17c931b61728b1a937f26fc1c7810929012f3e5558b13a55232b24dfd3c9162626fc39883070ace0424636810929362f3a273c4e71d4d2f3e9cf89df15e22f3c0948ea71e0a445c85053c9962650625f4c6bb27912c4e4df83e7286e106c21349bfa922524c5f48b13163626fc1ba949497d3524c0848c6d2922524c0848be929370b946574c6d97720b946364be988022f0c9cf89df17d20f64a4cc4211fc2282aa4bc10916e152563aa8f42a92750dc869c3e721a55246a0c9019286e1034a0c548f8d5a136aa46c0dd09ad522e2d080dd0d76136aa44c27d017602baa43c6050c020caa564cac917d14e8686a84c8979f2f3c4ef533d81ba4cf29bcd37917860ba46564b71a7422dc45e15485825a04a459652dd8d1e032416345dda5ba0b1a2eac5dd0baa1c6aa41c7870f3952065c582e117c951fe2ac84ed28fb1134286547b8c0e1a325b8c2e116e151e631c871aa7bb4f7439b54718e7651c2a3bc1dd03b60b1298dc217258a01bc16352bba3164c6a932c3ef26d6047c932433da5760cf2949d2d70812163494952c7a3160b0c05792c6a8eb182c346547384260b1aa38c2b706c11ace35986b90bcd2e265c490fea8df13b42ac946d889a142aa35c5d50d1951a643e94690d1e4b5aa34c723080206847ef887d26c60ce406487cf04e20b22a33c14d0292009a98dc2c72636085c0134339880616348188339037d4e2639393889713011c024832a943f287c5a882e91711287e17082ed17c5139e50f84e7139519be056866ea8cb507401f8015018d4a561f7929490934dbc2d0872510914fe63c78fa2a7c713d42bc411b87de046c9f1539fa73e2f0a803c59f200e4fe2a31c78702f551860d19006a4cb5174932832499cf2cf4673545f81921a3c90153fda7fa33b2788c58d08123f7c43e8f10a8bb0c943078328a8b710541b053fb8b3e4feaa2cc07702b5085620a8214a65f0be499752a3823e43bc19582fd254550eea1d8b9c82ef1e743c38176a8af41ac99a8c8ca8ab033c91054538ce6132a0aac06f02a9322e2088c8aa0ab0994137862f20a9514602590fea79b30949e68c20a86f50dc611544f8e461c84677543785a650daa26d0ed001643faa25c41d0b42420c2d086a926de21c426a54498192511e2ce86a909b53fde7fb8ff2a88b103c7f34bcf81022f3aa21c59f09b53f562078fd4a88318dc38b543f87fe101c646543d8b3e3fba673ccef19ce2ceaa1dcbe915e23c645f1543985ba0b4c5f1543782122f92a1ac40f20312cde59b8b3aa7ef4fdc9684b3d880a101c59e542f882250baa19c281079d4fd60cf82bc8d3f1a7c9fa542f8e9610aaa14c5750a19322e3a593c48567322c1598c8d16261e34a13c4071fbe41aa9e8d3d11d4e3c9c11d8f38a84704940bd54178c52505a9b3d00f084149ee93d817ea2d74d9c5b882ed195904f609e916aa83f3a9c0778f34a8330294657540f82864b12a00d401195d414682889bea7af0fb418a942296db0fb40fb8b6ca71b18d435e47458b3a1d143a186af26bd0c6e2c6840905f20d84a1282258dfe04949eb4109844a042418d840d195d4cf635682c686370894084831b082232ba7fdc34d22d52a161f28ff886370894657831b071e506218dcffb063529465428f1914a13fee084840b267a40e420783bd07da50640f682a1013e1b6c36b826f1ff6136299ec109077a0fb418d941903da0a8413386db013d4b2634486dea4bb1a0433885e69ff7) (q (ReplayFast.packedGroup 6 0x161c1fd904d8b5641340e053a595b60b84575539d86e62c525cccb990aa2274a9c7d24103814dfe2029332a6f350449ce84d4a607161c1fd9302a6c71be4288533d945a152c51153398fae16b28e7c2e505b20bac5a44c5b85d61f9a24fc5510102138424f46698a9a329a215c3e50f1e3f8c6e6866901624f9a012c02508563dfc62d83eb239d28a651493a48f9310043e453238c1e1bf2583d06d06ad1e9604287a503cd04d658381350bcd4b6603393e1012d4b1e30584c480fb42b403e4155a15a0552514d48514514b0605f810f036d4ae61a983988f5b0d4c0a793fb0f5a4e3a903c185210545ae7cc92b8a25b010c04a50ad803a005c06f4135826a008406f503f89a212da7c0c26704ca024c32e4f75872607cc0468264860b1bb4182402599ca0bb40124ea181b60b1a673c10f2159321e09c94ac9097167c425481f8b36207a528c3f125b110ae2158cec943f0fa4206949a885702942158c5893e30de4657492d87e202fc81f442b885624b48b5442b93e2440c50f92a713e2339450f83e90856339c1c5840f1f023222215c02508563a847a1840f06de321a4f8ca5113e1339e6118f19167129467e78a1e93e3287c9538ce51eea339c6f18de114a2308c2bf8407225a482c4f84f75804a287c1f4892d014a103c2158f7526fe3ada7bac39b23fe0d3c9038f310082010c77d8f25045e3dd2835c40720d5287e4968a1ea39b104ca4e4f75a9263dd20bbc177037d24b6113892d05de3392849c597212542b606081b082a305440e6505187b21cba673cce7184904f61a6813d004d2f3e31b90ac925b24b45e78cae991b083c99e470d8e1a151a374c59f0dd24a723e4c79d0f920d025e7c02507d64a145e74c0f880210246464bcfa89e009418483eb184202945e7809f072a308c5198c59181e2ce40d094570f36322417a90510d122f92828c27307b61d7a607c09f294a2f94371825f018a0a8a51bc68926710d0617a8371068124b6012892d146e32ba112c413041e10242c68eb9044a0d8251bcc0f254e4ff24f8ca3720a227c2607c02507d64a14607943a984f409433593c2925b3f3c9bc830987d64732084c59f0346405480b9009200d00965c58309125a106c0128109014a4b1c61393af0eb61aac3328203195e029496091830dfe316419f8c88984f1aeca53433f85ea0fdc9fa9323067d07be0f78c26a58f24b47bf8308a5830f4c1eb8a928b5f158c2d74deb841e0e346f5507fa86e1e6a7fcd4011ff1316e9db8cae986f1aa49b7492d9cc224b2583c01f0032037a496c025195d24ae20887c4804b042418494b3296a2e2c56393cd08220fa4052802518b624b44958b07186e4d8c7ef932503e2314c8c186bb0e1243949608664804b4f3420883e919d607c483f82770e4a02949b18fdf296e21e43b58dcd0162394c809829f202a0f3c34181ef004a4b1c2f354b787ba19a43398b39130625fc64486b1264a179c669870923054f3620893cca96b0424a599045061152ce184810907d245c49fecc2305ba33929f3c673054548be1ee80fd245e482a0a1c14306c544b63c68fdf27cd309e061829e86130c246764b3d824a44b2184cb8b02120c2459e93fd014a2ce4a548c59014a4ebc59c84090eaa37849ff8caf07a610843ec887d184d4ebe65793af191152662049498a9630c041b054a9841e104c7ee54a7841e104c33246eb8e321bac29f53dd87fa4f7227bc4f70ddd3e067c093110e31525e2bf9468937f26fc64454719d6e03bc7b34f81a62226fc7c052c786064b1a9fec1cb06114b0613b8213057e179c341867086071c9c18183ce804b178c0128304967b0c240848b3d25822b1a734cfdf10fa39a2960c3e9081a33aca4d8b38967b042418492cf166f1d44953479188164b02184c7910212308c59b82d9158e33ac65783e907ba2cf4a4b8dcd1ff202c418493fc9b7302c46dc4c27991239bc61347918f22308c16c8caea8d30dec9b3920aa6af50dc9ab543f83b2076c13347918f222e2aa1cc1ef01860a8a3c8c0a518b21e4456353c38b961af23c8c109278650e41f4901b29521e443a8501b881e406a441c12d110550e6084840f279b0fa496053c382124eae20787c587d210b23c8c3dd033e2f3c08483e919d6322451987210afe0bd407e920b0f1a1e443e787c504e20c4c0f093aaa75f0db462c4761886a1d82975c7132305335e01f81989963196c3714cad8b16335a613d0eb19a5308620583890851303e174943918412fee31685e6979f50fc6038403184d2cde0528c58859b083c1664109821233aa58dc20f1be60b1c1e194708ec301943b091d2821304245634ac98826083c1c48ac90f3e221481892d70dfe1a3c9754ac9871210242c684e7037e032409283ff966e37ca159c1bd024a4bd475c873b278504265f282e5294e042415983ff191632ba1ffc2b3179e52949d78f7e856732b496882b3167210343c683e5191251a467642b397f60acc17a83ff184504265c58ac902122c6c6574b3787863ae258dc3890e96027a084c10907124ebc04f4ac9a5a21e347ef94a717162b2459b8b1b1962139c06480cf181e4bee35692fa966f2e2ca5392d10f1a102c1c48b3719da527459c4b37a5a2308c59e9496959350e459b93cd02120e24209949d1591518ea318790a187011c861543787ca50daa57c0b128a5) (ReplayFast.packedGroup 6 0x14cc26a525b8b3e420c94480d90ab2056c00790ff21152d7e2df80dd071e496c36d937315ee2d7c57c525b8b7e0e3c913c59f20da1b728dec1a5265d34366868249049a38aa837c5731f913abe3b684e69c0307741504ad7a74a0bac56b47df8ce6014a27ac4f50fbd29fe53f8a7305b229b253fc2e505a629fa674c63b264d2e6620493329713051ca124b5f85ae0b845cc4af79eb603bc7574ae58e0a329a42bcb5f26fe2b92424c5851c024884203840315ed1d9605687548e7b1614700464f866a2dba27bc4f70bcd16fe05685a30ea902b62ce86a9015a136a2d7c4c528a2132a29bc393023216ba056c0ad25121aa42ce85bf09aa01cc29b873d0eca193c8c147658d52167426a80730e4a36b4a4d84c709f24f8239ec59d0d524d8426a865b21164ef436e8ce90ce619fc20d918328ee014c5e745378d52167426a80730e4a06949b78849250214dc837908b23de0e145c4467183b246f22dfc0ad0d5216749b0922709aa01cca0085bf289633a499f91830792014c33886730db916fe354859d09aa01cc91380ad044e1c9439886bf098e4ff469391010eca41dc3a390eb29360eec1d8832d06520e4c12e835d1eda3cac1578eaf1eda3cac02b85bf10ae44ba338c6a90db61964338873ca44f02b494486a90cb647bc84590ff236f00fc9b950b985f2105c1af506d898a452c26a4ef185f646da534c57b0afa29a2504c60b24e51f7e17d92268ecb13fc26744558b0e4c040de40ad815a511a154c0e301ce3ab20fec6fb064d02b62ce86a926c20aa439280ad0836460c06d947703fa1b7422a863910ca1c2c99344558ce6014ca3b9361058a0f0c1da866d09aa13f494093ed179d07f635480db2306167483784d4815b167435480ad09a9043637c90da815b1aa422a810d1fde1d2c2ce80731b5a037c05681fd20162d2a0fec6dd0c1647bc0fe44558d52087c22a82a8843f01c410f44558b3a1aa426a86a90b3a1c94039862d0eca12a487593cc86bb4cf42a6855119810aa69a980db055228248c1874b021a1aa439287df0ce61b6c0298455228e18e41ae925b032e3bc44f182e1139d115620d94772306167433282c507860ed433684d50ce6014c2ce9361257e11545e74a098232048404a47df8d52106ca3b80d501b6460c2ce93610dba4faca0b87df228e21949dd935f2752521a3efc41b0b3a1aa436e941727d651dc06a80db26c21994162886d07860ed450486570fbe42e49fd4a098cc24ea422ac6fb06590aa6086935301b60aa406a91830836167435486dd28ee19cc0298a0920da18e41ae939105f213542ce86a926c21c949ba84bf08aa4404957802694131aa42ce84d50e9604349a980db05521aa436e841b0cca0b143369373230616749b092bf280221c4504811928ad4dce22684bea57f182c95f873c8553106c2ce86a90e961b6ca0b82a910ca2b149dd886909a90aa6354859d0552135285cc6f927050aa62ce86a926c2106ca0b947727d6199485c82c5076a0f0c8c1937302323fc40ca82a906594dce354841b058a1674a0b87df280219841ce86fb27591f7e354841b058a0ed41e1866527d651dc2ce941726c2195c9dd85e7073a1be43ef50b98c0a42e486a85e702421be428953538e96043467484cb0d122d2a98ecce909953fbe006800b01bd043620e859d1fce1aa4086859d1fde1352961cc1d05b2329a7f7c6a908a716749b7841d10e2420a086c6a901b203742ce936126de10743a5810d08a64e549888fef011e4dcc2f285db0e35114e04a812108aa4c74841912d012a45ac09082f926a60c941f68b4a821b10742ce908301b2034c354936f0e964e0408684bb097a140c22984550ac6156428292c3073a056c19582fb29394b0e9a9814920c20caa086d3810b3a1aa49b0936f083a04342b18fef097e4de422a85e525bd04362339381083a1674944908301b21aa49b7874b25864de442a839d02b60bf437c800f021a0caca4ec32907da07f2961c6a926de18dc0d2870b0b3a1aa49b086dd2586422c993801121fd4b0e1f692c2a703167435493610e96135432b8651083a167484180d901ba1aa49b78467229612a49c093790df2144c08c810d02b54e0620e81a50e4a0be43858b4b07da4e02121c2431d4e08fc78d549ba80240e28dec1db04c9087e2ce821f23be105c3a34537899e18dc29b91bca5871c9420b901525854ea602093a90135524e1b58420a73b2c7c9ce8ae0a90b105c38594b0a6eb4dd48b343d587ae0f541ec8a78a8af065450451d5831606148ea544f80da50ee0218098a6eb2b1403c4f018b0e4c040df4ed9a6be1d1a18cc31926e9282604e839d1e022be47b48f5b1e163cac7578f3709360ccc0b48a08953b2ed49878a9c822b0454082834c95f3273c2a88b7a95cf2b9c57c4e939d263b640748eac9d2703b40778e928e7b01cc39e863727f61c2423954018d521674562841708e61c443a353bd8d0a4ef29fec0730c6e349c29b8472a7f7179ca3b8134a7c31d9426745378a6e133a9e6c47309a94f0e037807128492b5e1728ad6a7771aa420b94770b3a1d1c9b086dd27d64eea8e7c2d318192d2e8e78b4aa67f16749cd8dac96ab1f5c2d54af995d60b4c57c4b4b96aa0b5c1698b4a96ab2e5c1708b5495b71a2499f4ad995b60b641758ad895b72be416b8ada95cf0b9416c8ae6a76f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6d78db5066a3772003c253044e4fac7f5905728ae0ac489282af1ad618cc8dc80071ab50ac66aa82b11c3218cc8dc80071c0d515e11382091aaa039c707505784a6089c9f58feb20ae08246d7505784a636bc113825304ba0abc1e383c106c221642ba9457094e443426888151cf6391482b8d86a8af094c12e83c707820d8463c4859895614cc0c38858a7d720e412e825304c2089c4298dcea3731ca439381d9087618442f3513f8be6110a601c2ad09a2359a4f5ce15066a0f2c1e08633058a3a0c1578c0308da024c2558c0513d639dc28e81731b3e20546c15071887a3854715872907961c9c1e6857107820f1c0ec8611094e2f3c2f38e8506c218cc19a82c51d060abc60148538e521c9c0ec8853087a41c430885e70c6650a2838d0711c06388430d9073a8ae4472838c43d0e521c9c0ec90710bce184c31991b920e63912838c60b0c1e44fc30d8e171c361b3c838513f9066464c7444853a852214c929913f05564fac1858e37223a1b4c726513fa27e388c71085ef247a389a929c6190c36382a89fc7290e4a44fc31892530d7944fe9f5913f1c9239742f7923d1ce144fe19a92690bde44fc71b53eb9c164fac70348538e521c9c0ec843b0c22179c309863110a616dc3698e0e90a7214ca4385b70da639c48ac8e4ca90f16dca2bc6d31c4d214ea2b806510a638a471985030c9638c2429d193290e398c73f86d310a5521e2818e8f10a61b4c73654579ca2464c2818e5aa85341cc92c8e6aa80317bc2f68e46a7fb01ac12b8098841708d4032820aa7f70a340f353ed80ba08d4156820aa7d717bc23d9104a7c30fac0db446580c61484232420b8c36082a8b2c69320f93f0627280cf1f8142461f186791a5d3f062c3857b20993b662c38d2e9b630fa4810481188263b623e6c595081e420a0f5c5fd03d51e96146823f0f491f2e18e8db08b83482428d85c10aaa1bdc42e88108b7b01a4020916487030ccc1c087cb0f9a3fac2de47cd8f9a1f2c42e8feb27c13ed62e086f69f5b42448a14f9f9f5a3ecc7cf848b1f693eb69f58fad08ee3f029f5c45b08fe4faa866c067012d207631390cc8fd700dc3f5881ca7d73e9423c8fb2a7c31bdc2e092309e070c4478144f789ee47a2269c3b1076621c403c835e8897161426941eb83d6112a4e6c9cd16f140b6816844a939b02044e6481f881e207a9e6c12908023c027f2c5571fc94f1e0589490a77b2a148a281bea777482c8a28e0c91070bd444153ad88221d42950c2f9070e4a829d4c3e9100d4e960d290eaa72b4b5c83d85aca7170f740d65383880e1cf27ecc3891fb14d761c6935ca2b708d48ad41bb880206ea643c38d190d1ac608393c684ff09fc358531f87ba4c7a9c0c3c900a619cc1db82a4a3b34c848ec47af80ca1eba704c4091c113756a3b8dd4a5fb163497e4b6b824a2daa8f5c06f23d516e630a85b88f0301943c048678866219a697c57b1a5d4b6e03b92da89eb0f5c27a4303834e0c0a9bfd38112464dfc4755381826a102420388d2826b161409a85a8a6f314cc5aa4ce9887a076c6745375884e4dce1df83c121d54dae4f1854d17b94d9e1f1872ca6a70f840d7534b87b24d2a99fcc790e0a330227ad367035d041608284f4a67b12bc262532f8af64c062be8ad0a57f16142c38583166949762818328a3df033c9bf50db87f63832853c78f1b9a02c41f682a507863f327edcfcd1b9a0f0c7ed500587f6429a774c0cf27153a5e33886609bf315c426d4dd1904616aa6c0c5970a7d2d5603b847295ef005400580c694d318ec2f348498b0e1e343c78fdf10461eb60e080e70b551ba652085511999043608682a985523a5c0778ee88b7f179c13d925c89ef2d5444244d39bf216aa09ad2b31041043605680c9021a1b5c36c86ad09a21a9435084d315ee0fb427b941523de01bc03885bf1b0237449e881f9026a0bf486d90ef14d21ba2375cdc301de3402374c6ff0b461d5493c86eb0a9221222dfc6d90dae4a241f6941500e201bc8f780c90b461d541c1838f098a115c09a872705fa13bc86d85790dfe1bac73a854914d2212227bcaf707da16fc20784270b7e103c06c80d3034a043436b8af707da380426986a5015a0e0c84184c508ae4c643748459253a401427b87ad21b538060ec8e0095ef043436b8af6a3df1bec37c813496bf12ec21d844f0bcd2bde94485ae90af0ff483e48499092215a086c10d0b4647bc0568755203a47bc34491ef0b460fb45af810d282a01bc26284cb1b5a11342cb8af70aca14140c94af79fe22bda939c57109a947be8f7810d015a168c8698754a3df4a245af944d1d253f562cb936096bf04347ea85be86370fbc9b5410da4e647bc5af85a3015a16fc1c8842307060e3c93992bf0dba19cc02992890d0a19fc08685650b2e43ac9b084d50e4e11bc9fd410da11611342ac944d129a0c6c38c939127f60f0c08652bfa3de1b74339805325124dcc74990ff008e130ca1490eb15ed4a0624d91f2a4e716fc1c783910b461b6c93984c520da12bc2cb8564a4e71314836844d0b2e2bde1ae8af69de313c47784b5f815a168c5af83910ea913de0fc84f6a4b702040be522785fa04325afc5a3015a2d7c3aa838f0d12489a27bc3ed01a606940ec81f7062a0c740a7834d270a1c6427b4b5f8b3e168c2df84230706420c5af925b0aca) (ReplayFast.packedGroup 6 0x342c1e583c1078e18ac31483611a460b146b58d1e97f724ec6898d0b0e521c9c39285e717f6348c61a82070a6a1c5261ac62700ca089c39387250e2a46cc38b4bfb9a16258e1e083c70dfe0cd41b0894292771ca4393843d17f521ae003863d04d9218e2688d1e90a7122402c919c908f10f45e7475d8eba464a3f7c65b12cd16e639487250d7a0aac1854465a14a463a158c5eb108d08061e383c106be001c11383cb0ae215d413682010562184c32986290c5a0b142a384651c6638746d38e8b0666355a232ce9f07820f1c1af85b908ca1ed61e583c1058a382c6b58e5888cb0f2c1e082c50e4a11946c98e19066e14846048c850d2631fa232c625066a1edc3f984651aae368a2dcc3cb07820b141e3835f1c0636547118e2f067614846b642b183b20f1c1e0835f000e09b430282010e521c9c8dc85e704da10f41e383c106be16e415887b50fde348c72e847d1c911fbe4a18335067636523dacd0b1c1611f470345b9887a0f1c1e0835f044e11d432d85b90bf2387c7488781866a250a2fcc3b907821c9421387528b73380c6ca8e23103638ca158c5710aea10f42a383c707820d7c392893b12c625b43828e331c3a0ccc6d34207840e3464728847d1c7d081e1038d11090e38da103c4790926344a100c7270e4a501a003c2270e4e0f0439283c704a6097400382070b720d7c100944105620f1c1e0835f0ae21c942ba853f0e31118e71484851c450ac67fe85f92372140c28282b11c46382c6ce8d9885633ff42fc85050a06120429d8631078e0f041af87250e323f942ad92530e4a0ac47f588390c8e1afc3a8846285630ee41e3832905621e046c98d791c3605948bb42b19c0638bc158912e8f03019440c912f1b4517e61e383c106be17e423d8d971c0e38841998e0707961c9c1e08725203e0b146ab8e448bf3494c1e383c106be388c7058d991c6e1fbc2f78feb1072191c39386c91cbe438472c42018b72081c003825d04a6089c2fc8853180615c42ba854700860ee41e386110a061414194820114a21e047198e1d1b4e362c4358e8e8f030ee41e3832924a60f041af87b51c0636547118d7b1c620cec29080f10f0230d407e8a9e8f6b494c3da8d931c1635e470d83370a420c3c61a47b5866a1ed46d28d711b3217b418786e510c6450a3dac7ef0f6a205c6c485211b3b396c4358d7e9b130cd48888c83186a1c1c3798d8890a715c42ba8547078e0f041af88531ca2388c7058d991cba0ccc9a845f984a609742dc800708ea15c42ba806d0bf2150488d83cb07820b142b885750a820f1c1af8dcb1b6a37746c88daf1bae0cd428e8d6d855e301242ccdcb092e37122fcc5b9040e001c12e8253044e37146da8ddd1b2236bc24686d30c2e1fbc6dd8feb0a0620e46ec85ed0c8d16e6003847504ba094c1e083c700d217e443883610b7214cc42c911b1bf116e600382070b721ece3d98491092e38ea3d9ce3f091a398a2dcc25304ba001c23a85f910e2081c11391b90c2618cc6b68e111c5239fc73d83350d920abc10487b31fd6213c41c85b89adb094c2fc91b90c66001c23a825d10e2081c24b83cb07820b141e383611ce2383c7138e6b1ad70cd46abc2af181117e600385f9040d300e6018481091a38da601ce4d08f638ea38fc4811cc517e62fc871e93d727ac23d84851c7d27ae72884911c6d1c7e38f8853890a372a38fce51092e39322fcc475008648ea29dc5ed1cd9118e3648e8c840f09846e7400784ba094c130822707820f1c9f58feb000e38ac70a84631b3e14ec72a82071ffa12ac742836113d64de229dc00704c24fac12991bf1c29081e0038261044e4fac7f5825d1c56094c70a84631b3e1c9c39285f91ace0ab402e91b1040e189430983310a763a122fcc26104a609740039071087a089c9f58feb1c56385439483cd0ae207642688e830c420abc10485f9066a2f3c74245f98aea183c285446380c22064199912f1caa081c6018e82800f4fac8528feb04ba094c11383c1078e214c41d9037000e0d7c6b5861b224a118c2fc8061246244bc6ab8e2f1c5246242688e228bf31c9c2b887250aea36546a685f91b4e35b46cc853f00ca1c7c89786311b4535b639483cd0ae2076421e8637179e46e4305860f1b2e368489f8da48bf3367419a91591ad9118e892861b08c636546a685f91b4e0cd48a18d6d8412366415784d11b4517e67fe90cf1b31118e30d9231225238cc7fe90cf1c45001e113825304ba214c41d9037000e184c30d85f924a5001e11393eb1fd61c9c39280071ad644948c883311ada118c31b853b8a761c7a231d0a5044e3fac897919106621c9c39284630e3e18c48678e5888c714542318dc09adb089c9f58feb225e09746b68d571c5e13448df8e229adb089c9f58feb225e42943128d6f1d1613448678e5c9ad7094c6d745f9878e0f04129825d0bf20d8421e87290e4e15d40ec91b90bce381c3078e1b007635e440a85330a1517e621e8729079a15c40ec8637179e46e4305860f1c0e385c89f8e1a800f089c130825304ba4fac429883b206e3fac3948727079a15c439281d90002001c6b5843d0c6e3ff429d8871179e46e438f860f066235b470385f91c3535b68928209055e40fc6ad85f91ad940fe81f8dd69ad7094c6b5400784a6001c6b5cdc100ca36ba158ce2300ca380a003c25304ba)) (q (ReplayFast.packedGroup 6 0x396474585191cf500160a38655000a12cc6e74005828e151407b86552372001c90690d500a208ec1e083c70bd6001472b8e551c461a24314862b0c5e396472e83611c161b2c19a8c76800b15c400281190a75001618383b90ae20f1c2ba83290a061b3431586630a7a1a243ae8e2d1b0a001473c46cd9c56360c73b86cd1c2a18e40028e848d9b08c48ac91f11d0a18c474145eb8caa051c2a280070c2201442b88575085e188c28781910a7742c404d414781de001c07b8d1d1a0a03b467c41158b461d4207bc6552372184c308823b000e15c40ec867301de051c07b8d1b0d9a17ac08a8d1309aa18d46858235242d045668d83cb07820c8c3198d0b0dba347c162853a81ef001c32a90d50ce60f2c1dc82a516b629a432a91b9000e4834028843b0ae20f1c2ba81d909ae1ae403380a901be0254830811504ea03da5e7cd551a9a0cec6b74b5ba4e629a60038655094e513a0a3c655028e46e23bec63124e5051e0a3877c90d7188c28748638c7649ca361c6c322ad21762b890b090a701b42558ffd0136448c0c883629067064404d480fa27e40dc41d91c48f6b01a46ba4781846a36ba3bec62924e51d8636c92728ebb1c947408f831ef100160b98519000a203a38fcdaf047236d2327c16d241105be02c802d02de02121a8c7270e4a18e41a887168c470134925423b8c9e11d40038571047643548dc86290cc61a24836423b8c4608ec6e086c79a0611f46dd4655800e131c68284c48c9f373c11d86230c7d190639287508c7f42dc68b84891c99188e31180670ae208ec26b41d383a61d82311c475000e50ea2dcce510e3e39da11dc4750476188c31f453b846a0abc5ad423b8476051c2dc423b8caa126c24e853b0c8208ec71d81d90c220c8c707464183b238ec30891b9064618cc7078e6b2372184c8d1805710723fac22d87ee8a77195421e8729079a15c40ec85e90c820c8c5e78e0f1c76001c1e083c7241a14ec18e850306c238a43278e7e8c7f19540a380071a36344486a86c70c8217ac31f8d1d0d122e42363c1d90caa344430883231a1646e43198d1f0ae210f439483cd179e348c0a38d1b1a2e46e43098007241a0c1c24b86c71a32140c69086e50dee217441d82350c8d19562a2848d092a11d468b8623800e513a2e4c7630b9115166e7814783b2181449d40078c46001c0a381d9258e0c8a003c007028e07642a24623800e37022a2c6111b820c8e3948727087a29a2003c0070646340a283c50524b90c8e191814704aa373a230d16d01090c8e0a382270e521c9c244832308761844864885328510c8e2448619028e094411383231c4221ac839432380b2089c89985451c8e0c8c0ba816f1c7e141c6be43238a8a391c244861900b2089c23087f50fe61dd441f808501d220cc0168d391c8635f41918d5e8a8b089c244861900b21d721a9c7270e4a18e438a42078e4e1c942a241479b5e089c00386550c36081c0a3878110723fac8928cfb0efa0cc4852883b0f6a34842f683531a32188c6898863092e345a431d03710c646e42218d1090c70cc45fd8d2307960f0431982c51a3e218c157846d182d2fee39387252881188e3928065090a188c40e91531a450d4e32a8007040e051c113861b0f0220e47f5912519f61df4852883b10ba0d4c691912919fe2fec68980652466344c03781890f6a348437285ed06620ee4392906319fa3f2461a881d0e0a290456980fd0ded30d685b8d1697f714cc268886387960f0439282c51a3e0abc616870518391df61049143055e218c68943538efa0cc41a9911319fd1df639387250efa407c689921b1a3d1e061038007028e195430d82270f02191c2f687b51a41258e68b84971a311e063698d168a8b18dc2988714840f195410387810912015c2a24781840e3fac41c87b1206e195430d8147044e1c9c4b1878123722fec29d849b24b1258e3da896297f72fec24d926a97f7393431991a31cd5258ea0089630936125471d49638c3619249a186d31c75081e02b8655044e081c24d84890fdf44948978e6b1c9a13446b04207828e1c9c3c08655040e1fbc4b18057044e19541038839225e44947228d5b09a246fc71b49638caa081c3f7886b907640dc9a147efa802089c93447b58e4e1e02103c057044e44bc10380ef1cd5081e32a91b9044e051c393863101d21fbc10387b50c9621ac4b18d5f2646352a4b1c72726463a22435c31d1d12130c6a542078caa015c8ce82068fdf03bc7384207a37218cc10347b58d9e34aa3c0c31d264519560a3825f1b9d16e60778e6484031c9c39287150e2e14541988962828f21ac6e78bfb1b6a0ee42b883c1078e15d40ec86051276051c329862b0caa18a41b082010b7214f42fc84290ab6288c63c8375193d16e62fc872518f2333466087051d2114d69788c9e84030f1c1e0836103b2181449d82010f6a3972100c4830bf239ca0a3c1d90c0a24ec5fd8db50402001c39487272372179c0a3820781de39320a3c20708fa051c29a83c707820d843c087ef0bf2387a29ac2271c3a259c32d85b923e23a2a0a3c20708fa089c39387250e2a1c5c28a8535028e0cc44b18e1102ea228a4b1d0591039081e11387270e4a381c31389631c921c5438b85150a6a0cc41039143226e4d124b1c9631c0d2fee4358db50402001c0ec8d1b0c0a30d48dc8bfa986b) (ReplayFast.packedGroup 6 0x174635f85df0ba210ec3dc400792ce23244c184e1000e25ba3b3c7670e5d234e1f588068fd717d43f5442da70e1b6c21648d1800a0a3478e48cb879638b2464c1e91a2911964a1899b0e0a25d20f4c465130607a498c86d7207522d636c842c91670e2c80e48b187ce35d225bccfd263d119625b81e90d7e10f421d8da5098a131c36b8fa51f663f0c6e586190bde189478e84651a0919b61468d0e88cb089c88e91f71072000423246258bde00f412091f6896f10ec262866d03d21b5434486731b261a3c21e843b1162267c2bd84e112da12dc35685490c4a4dfa458c1e9116222143cf88b311ce41ac3568920916722c4442879f11023f8c0f4857b0e5e0f8c468906b0d5a23e2458c58503d21a3c96b8737080e1ab4469466d83d219cc344866d11621b5c18488b511662454172895c916715ec459872e916b07a433986890cda22c436b83091b2621cc43e88b5122e258416892cf124522d60f4868f0b0a1cdc1fe84070d5a2462459c3d907c62412458c1e91b261a3c46588c9116616142bd83e30d5a1cbc45a8873080e4aca336c1e90daa1a2433681e91b26267c48a8585087a10ec270896b096e152498741e983d236743928da2857f0fa494541e9931217642ef86bd131e174421e81e90b224c6426b82c1057e1a346c588b11fba386a0f4c5d90bbe1af44c781e90a921a3c4c1899b09ca39149ca8e329c8b16b4410887d25ae22c2719cd8b05d22342716c0050541372e21e843b1f4a3ecc23d8fc29163372c4584e2b8ea24a1270fc3e1051e06ba70dc99f0cda232a708c00507960ee415044b9887a10ec25c4d8b88760314263498f887a167ca4641e983d2177c2e8843b1f9e1ee634684c483d307a484b89830ea21ee47b348bb87d6109a0f4c8bb03d20b744c448bba12e260c392859d28c21ee645d866d131d12e670884b883d307a44b38f5b087a3d4484b898303d217642e8843b097212dc708865f1b16089c12d85151e52189c03287b89c2317642e8843d087612dc049865e9c17436c7f08d0899ff04ac787496f99fe10f421d8f4712de3d423bec77d0b59380e2ce843d0036008485784d49b9719b447348bb89ca22ea6d3c4891d7d369621d86d50989368e2ce94609afb106c6be4da1a10a10826cfc0ad278936764618d998cda26526cbc4052775365617a922e9b2710f42ce875c9b17228c2a689749b1300149074d85882a04fc9234d838ba2178c37e4d7d8d560b226bcc43b087e14326bac38323cd35c61f38d4c9adf10749884d6d88fa3ac23acc759004935ae1c8809e9aab403c0d64d4d85f20e0c1944d2b87b24f4a691c1ed065533f681985ac91d713942d5487f8b0a47a22d2d07b0b4918ae13081fe8c4b23ac06789228927103c92f4479881a42d21e2c5f727f507a60f483c5087a11e42458f50878b10f421d81e91e8e11fc7a241e9892610f421d8d55044e35ac695825b03d23e4467e8f9f0d7e34ac36c86db1a4645e47d441e9887635ac69584750bb2174432e8d6b08ee0f147dc84931aaa10ec695825b1f260194130887f007a17f41318d4d044e178c36a8d23225e1ec4409869d03d23ef41839116878b35ac2498d55087634ac12d84771f2601941318d4d04c221fc11384750bb2178c1e287a31fd644bc8a186251f760cc47df862b0d521c5a6a6cf9508ee3e5a1e2c28d078933f66a68cfd1ed135366b5843b1a992c6e20b8b1a9ad710f47a94d55887a3d4c23a85d90ba219846aa487f887a10ec43f8f1c9ab70fa48b84d55887634aa6a6c47b1e9134ae6958fa108f63eda695c48108ee3e9a691cfbb08ee3eaa690c5990af1124e2498d2083d700f40f54d21887a10ec6908ec11d8a11dc7634d21887a10ec6908483091e3e72690c43d08763e8423e8fae9a3346a47a0498f89ca263a68ac59126c134462c8857892df11ec7ae4007887a3d447b3896f08fa11d42ec85d10cc2197477382270db63d847568f5f04c6098412d85f51e6a3c74794803d00ca34540034cff887a10ec67f8f4509023d2a67fc477091a3d5267ec4750c5717642e8865c8927124c21e843b0c5533ee24a942a8c5718ac75e847f1d7d18ae24584791d85124e249862a98ef162c1fd81be97130e1c5c44c3583aa075c3af4b5b880a3f02534c74b1e2925be21d8f468efb1df42d4486387fa10823d2c78f1fc637349e392568efb16142c18581087a25f426a86a909ca25ba3aec6a909a91b3637880f9260919b621d9319098e19cc32ac0b10c6b408c92b462b887a10ec24c84871f350d262fb87a486870d241a145458cd619b4164453b80d645ea28dc5f10c9114661f186790af61cba236c3eb208d051e0a38f691eb612047a941e783ce2b8211dc23b1e0e14747ab423b8a36146478641e78c862cfa0a3c1471eba12147a84147892e11fc7aa40f78be2090491e4007851a08f40f340059b8a1954003920d07720f1c0a380050962140c282832903220272002c6552372001431b877c800b19548dc8007047615c42ba80f7000a2e0c5bd846d0a79001632a80050a8a46e429d88630e3d17ae1f2901124ad14ee2a280050caa18ac8dc40f78a8a001432a91b90bd618ac29d85eb0a8a001432a861103b203dc191871e8c5718d438f45eb800e195411d844d16f515160a386550c22001c2ba842f10d514ee29d8a69028d14ee347927281ef))) (q (q (ReplayFast.packedGroup 6 0xa2c01a82af225e2e8c10482f100060fdc2f580b6820300147418dfb1c3209042f8810084d3126431281470986378c39488530c121a3436b820b9192375c6e791f31a59051e31281d1008a177c10593fd028d082e02285710782481c04b4147828e126431288c910a60f2c1e0872504d20aac16282c30d1e032426886c70c8e0a347408e571c2e17c4369820a84d3126431281d11192177c0a3804510a61ca4392826906a237e4156868f0c6617c435e86bf0c2e0a346b493ed1c2d185e2f8872517ae2bb496b88850f3e139c9f68dae84d3051c2ef862503a2011442985710e4a135426b868f019209a430b86c797ae4a4c57645df90ba0742103c241045238520a3c1d10ae2427c6f184990c4a074410385df04ae051c02280051b35051e10381468bbf011404d8191028d081e0228727077215c43928575040e489404d81910b62177c3638df92236150480f880721d1177e2b885752342150403c42079192214c1e583c104ae081c7328e811c2a0a3436882ad09a21b7474182c50bbd0ab673280e71acd081e12b8daf1192095c022885307960f041e386c7058637e488d875317420ab46b084971ac6081c2998369179e2eea3a9c28d1ba51b1e1e583c109a20b141a8c4cb04d315c41e0875283a3189424c8de3000a09a41a886c703a23c740778d0683a3219431f82410fde20ec41c8813214a0744000802f231e344a3f7c2410fde399c72686cf0c32146a3f7c24124b11b1e42987290c121a3436b927286a300141a884c311c60a2c4618d3c86a3191c07787ee84d3189424c8de304d20d4436387ef800a341c1468d1c8d8f378c24c862504d20d44077864791a2399a1a8c26908b6001443286471e3a399c68b82410be200bc367835103a1191e0778d028c2f001430b86c71bed185e146828b1a8d0d463d188131fd620ec3f783510c2e191a3f7c0570fdd09a642980050e521c9c30484c30d1a1b5c674826910ca22b468b80e91a7922b61e583c1058a232c11a88ac919700146858de71c324a0469a48ad800a22b446588e39a0e03a469848cb8516230e0778cf8915b2d345a4849b055e347a432ce6501de346a429c00507960ee414f84c31195192e36b8c268c4b12646e784c51bc600144618f1d1c7609043258e6b0c2a1b2431280051e3a09043258e6b0d92185471d8c030f66125468b806d0322214c9a3940d1a79214e0028f1d0bfa4cb2325ce3b000a3c7439487250dae214c68b849510ca0a0c613947b055639b493087e5206e3fac41d8d590c95219624a80051a1e3c72325c64b06a1214e26383c1115a214c2e99321204a13441418c031a1d214e42e83cb0ae20f041e38575007e22b447190f5058618ec03c8257234240d443288530a81238e003803f078e15d405491d5012d2176036885c918713146dd88c3119300146d548c39bc612343698cc50da6123436b8dd70c2a1892456c03f0e5215c41e087250d7a18cc26b80670ea7025c90390ec86a339c41a88e0e8933001c6f187290e4e12640ed862f04b2179c9aa88c88d8f0a3c69844999bc61ca41e583c10e4a1b1c24c862d09a21b6416186bc893318b424c914b0bc74d542624499918600141e583b90ae20f0439282630bc60b1415088e31a3e39ec7358e870ea612643688907115a2f42471c8f5000a3c747078e67051a0abc36288e291eb001436580ef1a16341c68e82af051a238e5cf88f71159232630184c491870f2c1e08207058a0f1c1e0911906d236bc46488c31bb9232688c8d909187375c19d8d56915b196449d46c79bc61df43b08263044e370439485710e4a135477386290c061af436382ab061636ba3bec7610cc51d4e0028dfb051a3a1a2f1c6db0b621d422efc2af173d0cd619a8c3a8bb3172c38a452b8a56420a25cc3fb07ae15f442481ae88cb0dec7054449a202131a21ec1e9054110ee003841304ee0be43ca933103524e045b880272786528a166c7250ea507a600384491a4d003e00791148037006c75882331e59006e12682351d49001e456801b1b26262400382db123d001e464801b1b26001c709401b8efa10ec471899b003610f4910401b92ea11942ec85e30e2a006c464898312ce152c00d8967115a266c464898303d213842d688211fbe3f14273906b024a032448f82cd1185006e45685df0972006c461c2eb11e912e62ef85630971228e20a813f070e491a2efc5df1192260a2efcd991186177c2a48c6d0bbe15246c1811f1af1177e00389591146168c4cd85df1c05228e451899503d215ec720882d05b20bac17287e1123e23d44898d2b294e250a473c57d1c82421432648ad800e2562454d1c710451ee61e9837b08411df60f48fd48c9b0f5c43145df83d2364c84680070eb517462048e0d0a9a4c22003c0071f9e3672216c40b085913662c290f888ab101c8b2443f881a199221ec0c903d210f426c443b83d210f48ca442d8706491a049c4091c1900869fc88228027193411e824104523e3a003c43b000e25342634007800e004c21d843f25dd006e21e843b0cb6024c25d4013922610ec26381e9087a10ec262867309b2032426a859d232a001ca0885d11192260c00d80130042031c06f83eb081a2624216854908aa239c2bd83e31a4a1df222ac5490f72115445685df11511ee64bc897d0bbf15ec5cc44558256152422a857b1329) (ReplayFast.packedGroup 6 0x1cb23bbc3fd0e791d9e35a86af041502260478089004d070e119912e80fb13fc03e81c30af11d860548047000d1d4e9d0832a806709dc0198664888f058c22346338cd618cc10540e59eca3bac0728eb480132a140048dcc8d8f163436347458f1a21cc368471f8afe13d4a5785ea88a3114406084c68da33734a5792568d8f10247ef887d09ce1cdc064868f1f15001e0038fe888db001c23646b3800e2042340c007103d191e003906e8b7f001c2df4573800e15ca31fc00728cd04f6003813c84eb001c13a462b800e3fea312c0072575187e00386b28c2f001c951460d800e4a72304c007283517e600392de8bd3001c3a245e7800e462a1a6c0070699035e00380d68bbf001c8ed45b9800e4d7a2a9c007208d14c60038dd48923001c9a04463800e38e21e3c0070d010cd6003927e829f001c0a74323800e4122188c007264d0bc6003904a859b001c8ec42b1800e47aa135c00721b1083600390c88417001c2f34027800e009a100c7510049074603684a721d611ca0e4c5ed1f6a464a0a3c0430c5504063bd926680bb189c032926324ee146a001c05d039204041668003000a0ee41e083c71b5e36ac6da82b11b8a126c2468d031b76140c7fe832706220d8419a8ddc80bb072408082cd0c7a000c002820b03a209ac38f80051b8a36bc6d58db51aa217c402e882b1bba3ff46e0820d028e0802105c003059a072438f863d000a082c1358b7a843b15ec2c287668417000c16681c90e3e040431e80050e4e0ee41e3806704ce45f41928b6305e2140c37e86070989074600182cd0d8e0726231853100d6118c2488de300060b3408081d107820f1c105821d044e07240028dc11b56375c6e28d910be2018c8cc41c9878215c403584911bc6000c166810103a20f3426b81c91bc61c943948491271a1b5c265420b83a21ca42b8872504164e3436b84d70b72132a105c06b03a2076c10582270aa60c8c36485b71076232440985b923e634dc84a8d291aa6141469c45b9807e42ea191c0051cb237ec71785f1220a20ec4099347212a35246c3803f0645154e6eb86c90b6e370441c90a50c3e3542105c63d224600fc10544639bc6000c1668463020112466f18003059a04040e884910c7e1244298c2cd0c7a000c002826f1a1a2dea248cde30006040416681d1000a0ee41e083c700d6118c21390e922d20c942b0806b013a025c113820f008a00fc29a8e211c46389c8c28d3688c70744158cdc1090237120e8c1d1000e18ec31e81db05621c9c99385f885631b742fc41d1878e01e429883c10c764de41b190390d5a17e2080c1010006001439383b9078e074400182b0843b477c1b1821c85630ac400283c707720c9c62783111b55111e01780550109040615882cd000600140808df11c5238fc1228447107649647314447800a37c401e90372132398a080c2b1059a000c08088c91b7636d46e0824506a317c4882883b206e47d2080c10111910c8e00383cd078202a47f481c88203040415882cd0006378c39487250646388422383510d7e1b249c68e2e86a3388423183510dae13121a8c24106a1118e12087290e4a4e341a8444784820ee41e087251c4e1b4c1a886ad0c490d462488e2e86470b3415880030202076c191835108c601e42238de2892318548fc4447807a091428a85e90e4a111c3f49037101620ec2a985b70b461afc3a84463800a0f2c1dc8e470c0e1d4c14682a117a50d4600283b9078e1bc41868327189d0ac616687b300060b3408082b10de200141e383b9064e076c2488df106a216e419186091cf2214c23145b98c7a16e2248c485092e393424b82b10de200141e383b9064e076c19186090c8e3c742ef8853175d118e1468bae8563076c1588e2908c638c424883230c1a3882158c1db0c2e121424b84910da20ac47368753064639323a9c60d0c0e390a368c497090a076c36880070e521c9c4f58e5b1cb2183486442b18c2e121400286150ea627ac72d8def0a1209146bf82b120be42523a9c617092e076c368c3231cda18343d946179cfa1ecc0ed863d0c1a0c8c2dc4101859a185c08082cd0c7a000c002861704d61b1e38f8b7a8c2f0b3442c83c100060014166863d04ce1c7c1e386170b7a0d7c5b48d911b5e0ccc6da4617800600141dc83c7064a2d8c30b82f08ca70db49fa4625884e425c3ab46178e4e15d437e860d0a19180e5fd85408bbf0d4424b85de86a338a41868e7c86230c446da42cd9b9e0b341a845df9c4e0c3473643519bc6000c1a884998c0617fc2624351800e0014394872706a224ec2f3862f0932099433144998ca61df21a8c5db1d2d0b366e78de300060b32196c37529310b361e083b9084e0b3439287550ec2163c8cd4311861a3762178c00505e237a46fe830f1aed0bc6859830d062235ea134c5ff04d10ab6035825b22f909a636d868c83a3142430683250df9051e3188dd68203258c24d849d1cc502de12b8832800712646f187290e4e15c41e085750c4a214c0e88045028e19cc30484c30d1a1afc36b82690006095c035853b013606442d8850f0dfa40648744003800a0f2c1dc857107820f1c2ba82c5000635146988d351a7a352415784971a7e140c282832d1a9634a41888bfc80070f2c1e082c5000a04046d58207000603b4732400386d636bc9a387a70f7e1ddc3d18feb0c2a)) (q (ReplayFast.packedGroup 6 0x15d41f484791c22000c14f84750986134410381db03b200641858de71a1e381a00ccdef1a1e38da008c90f03ba076401985db00220dac0ee81d900463f4c0e78018804724bc1bd889e8023179400883b107ea380433985eb00331a2433c40118bca076c0ee81d9058a1ab433c857f002219cc92b88790ed63734058829f07da24bc90582ef113500460ee81db058a06ac20f80190022008c0ec82a31fa602c4091892f1b9a1e5c43d8ff30de24bdc77d45e583ba07642edc5e5117d174e9a587da806700cc48741df88360f3a019c2eb03be07643388033117e0f5c33c842b0fb6174c1b5895d05de258c4778deb1279174e17785db0ba6076c0ec8f8111dd19e6177898a8067076c0ec8689006519c60ee81d90bcb0fc49d845c9a236135a121c1db03ba090a2bac40d12d513d608680a4859f13948b2428f80322552121c41b059d081e1f4822703b610fc2068e0112d6472410340a38a96350200cc58f0032264405188bf04861d242ed85e50e7e4ba49e2424384861c7c1fd83f711be4a5c49f424386d625c44c282e7121e073c497943706da1e6c49f9297129a237c0928c76839f0fb40e74019917e028c4c880190cf20bbc4c240198032164c44f857f03ba07644b888df1236436c6cb879b125e1e3c6e680b105a2402c4874019804600640ab841f051e13d41b5894d048513d62bf83d711be227c1fd8e0b28d224a2147c1dd03b20a3c5428dcd01f202c42ba86f11fe621ec3f084f52016172227ac0230032055c0ed836b2172073c1f684f51a5624fa147c0230032055c20f81db0f2e21ec92b867106d642e40e783ed051d19c63cb887b24ae19cc0ee81d91fa617222bac1d9065615d41b585c987ae13d44b88e0b11ba0b9c466457583be07648b744f5911a0b9c44d4327870a24820e7c1df03b204c619386cd0649028e45f83d70bb6073c2f287150f02265c1fe8889132225c42c487d50146227c3be864d0bd615d43ec85f310fa1cdc8f486670e061c049b640a38b1226442bf888907fa0f5c0e7929711be342448985eb0aea1ecc27a87d9024a04c42f98fdf10fa19c40e0903125ae24bc05187030e02199c2e447d59322076c0ef836b06ca0d840928967076210543ea88df125e41fc0df47d583be07649e54781917e265c0ec899112e224fc73787051102249c3c792d1121d19e63a48de48b27164c97940338d5a00ca338c1db03be07641c3942507624f2a147c28f11f60dd4452429985160a6232fc587210d17862bd94048aeb3fdc21043c189ce4b7496b42cf8d560b12121c88f04850a3e480888d06ea23f2121c925126e0dec448401f803e090c206828f071e246c48782cf11e10a3e0ec801f0762090c0ef832501f20c9c378811f13224c1445f4243803e243c20784110816264446f893f0486265a139c4f90af1090e1f1840d034224bc48d82730e420fd41e083bf05ea1f544438e6f21d625c200fc991003e090c2e985e50dfa243c392828f12fe000c2ba83e3132e1784339908b0986142c2a4821c8bc3007c9958002851f007c0018571220d090e7eb82430bb6174c32f801f11e2243c1dc81db03ba0b3c48d88b50589090e1478243003d0a3e1c7943e848723c4103c1db03b21e041038df4803f174c2f285e10486007c48788c507ce0fac21288f70dfa0a3c339889f0ce219e44c286e30bb6174c1318661229212d428948f78486007c46283eb07ce0a3c2ed85d303b617940ec8191072a1bf447885132292428a462c90f0bc207740ef83cf03b20a346d4428f8022008c0c58122803f243c121842707d6178414781d903b6004c11385db229219cc008801f018e1322338c1d9126619c4462428f8bc20f9c1f588f10bca50fc88b88bf125e00440ec801f018e0a3c05a88f691f7251433c893c851f0a3c1468ee28487178412188fa8ce303f433848fb83b2243c1468f248ce30a3477942438bc207740ef8243079e07644ac8da88487109433881d903b6090a338c4250ce223c22f0c053202a17841f58011003e23b60638e928bc323b41f58011003e031c1f385d3004617940ec85e1287e435c37e893b1d9a3b7c99d8ece8bc30fac008801f018e0f9c2f08263013e09a42f281d91dba3cec790890b222e23ec1868f7692d707740ef83e91c021f7c1e7496783b6006401181df02ae516c0ad49639a120bbc46e49618f1e3f8ca1b8ff91e35257621593f68da31e3c7f186d0924f16248f4842b110122561ee9468911f223c1b8836d1129223e4478375124d2566146890e929b176c0ed85e503be0d7c1b284170e2923de767830d1da523b64a688f711d9253617088f09287440426648a5913619e4452490b851e0a2c79048f783b6077417582d705da240447b890b081a4ac249dc8bf016a243a491c6ab0e8d24861079066923f15ec56649199b62208a48bc2c928ee035a48ac59708ce135a489d241037d241e17c92c4920b10647c648f98a9623d627085ac91c704ac2a68f0091a3025c75348cb8d764392464c40d1fad230e2a685a8915b0fac0da882b1f9121962cf885d9fce50842a948598e1e1c2410548538a9a3502415c7cd0ec2454240fc5871dd120462338d808fdf09dc05c80d5015d1fa62c9874d08221d0a3dfc6bb20851ece1eb8d550c991e260bf878908411e9e7ef8fc48efb0ff41e994968ef71e3c7f18a852006) (q (ReplayFast.packedGroup 6 0x76407b850504ba09447b78eb51e5e127402b9269106a20e441e8f7b1fd6202c89280e91dd63b84268876111ba08ec2aa40559e8200b402f8f2f0a0a074c12b8eb5005e01940168ddb1bba3dbc0c18f0d00aa05ac074834911ed060e079919f030601d41a7815b0b364402032c1d301fe095c03241d383a63ad4462807d16f5074e016853b01ff017c797407d805a089c03e8f4101ee3c8c123822f1d6a14ec79740f78c22188a03ec227005a013c127824504723ad47918f2f1136184408c81fe80cb231475a4051892e3d92016c02d1ee603dc79186cb04523d5c30c80650a2a01447b784851eca1b4c22e87f3107e19147be842f23c63d02028c0650a2a08a47ab88fd1dd61b2c03380f71e4601440168f730962140c2ad80fb1efa026c2f682531eca3cbc240923d22622072032c2291eae00b47b98f650da612040168f7301ee3c8c02886cb11fa3bac0338065096203ec2818f7d0bda08a47ab861900fa192207dc2270496129203ec0f71e461b2c03284b111fa3bac03380511072026436580f71e4608a403e8f5680cb113403240a1a19e3cba03ec253237e3cba032c2291eae00b47b98f6f090a186436580f71e46184402881d911fa3bac77f8ddb1bba0f14287886b1e82092c0b9864f1e1a2dec1298f2f00ca20c47bd82c121a23f3c0338a23156e313c07d80ff00fa0aac80e81d30a6a0284643802680fb305c03e82d92752327a160cb7b060e07b419083171f5a0ae41e78331058201f21e2c0f71e4608a47ab802d1ee63dbc24288fd1dd61b2c033861100a23bfc27884ff20c23df405485ed1dc206c41e2825d244a07fc04d8f0d060e05842e043c59ee63df47a0824b061e2dec55b8c4f03da02d45e942298d9603dc791805103b223f4775802d1ee6376c6ee84d1094e07447bd863b1e5e0abc7b282291ede125c26784f10bce305a114cddd1bb608a207bc8fd1dd600b47b98eff0072217c1e28f7901ee20ec409934709863b8207bcf73088e3d5c07b8f64888f3ad47b98241118a134441943c59d6a017c7978f73048200e40f086cf078a1eac40987731076231428d84470c2a3c347bd8f89269a47b2462c49b1ec9217e7b9885f102620ec02f8f2f048217c46ed8ddd1eca48f47ab863b03a1217e12088fa90673dec30a86c90a351ed63698f648f6343ac03c402d9eca00b44784621908a217a016c02d00ce1b2a016c6211e4600b413086cb8f463ad2016c6211e4601440168f6f095e13e46ed87b51bba05c47ab94a10f623d9479786cb1ef6376c6ee8d1110651b2e11882330d9520ce8f884e101491ec631492448d973ad4252c8331e8100b66ee8ddb02e200b47ab4171894a2dca016c6211e461b2c75a8ddb0f6a3cbc1198eff02e200b402b848722811b2e028826109664f3a310cf6500be3cbc8af88c484cf011404c422989f2133a02fc2291e9a1e8c75a805f1eae23f477584d11ef63d946ee8ddb1a763dcc02284a700da07841018d9b04ce125c7b74529851a3de2114cf6511fa3bac02f8f5712021e8c75a805f1eae08a431086cb0a52393c770803f23f23dcc25687b08a5323f4775805f1eae1e8c75a8ddb1bba12342458f731ede466c29484ce920313447bd48fd81ce3d9247dd347078a23de77084c31ef123be0718eea865f123c7b2405f80be0cbc75a84831ec90cbe02f832f0d373d3423fc4771ec90cbe34d805f08ea01141148f6508fe3dbc91d832f0a0614147868f411efa3bfc01c87e581e205942fd405f8f463ad402f8f648f4703bc7b2469b9ee61a6c7b984811ec91a6e2f8822921e1017e114805f24da3dca2fbd1c12479017e114805f1dd6019c34d8ee1237e1e8c3f292611e9a130c8fe8f7904c617dc1e2828d1e8200e40f28eff061a14247be469b845247c47bd8e4f1e9a12cc90c80350c520f149278f791efa1b5434d47b184521ec447b80690132025c131818111de3d0247bcf57045223dc131832f1ede150c11d8b7491ef3c341148d188f631ec47bd84d11eca23c60738eea8f633d9411491f11eae03bc75a806d0d9618840768ee1007e099c7a691f91ee612b4900809704c63d044788f0d2462354c3d848f1830223be90f8efe84cf01b40f082031bb6377469d84a71ee6026404b85f1106a099c0c280611e19237e86381c291bb05c40b58eff0ec23c32466c4b5118b03bc75a48b589de15e2452c1a3113f16643bc489b808648fa435c42f04ba21aa448d31f2066214a447c2a3241a1322446c63f0399222637888732809059e1eb87d90fb63f7c3c78fc502ce06b219fc3d3067d057e030815e8c4b104c312446587a61192443c48d19f5220e245913e8fab0dc444147b5800a48420e1c05703851ece02087b48f03106c49142ad896a0ab229dc2570a75180630090fc8aeb0ef42ba473f800a488a0a3c605028d1b36341935a8cf300146ff4671a8424e9a323c1a5200d0cfe1b6833e82bf08e40af4625a8ee18922f5c41b285917a61018b6a8bcb0fbc32345bf8c1a16fa2efc00527ad0c660028318868310041a045db882e17a22bac3cb0bbd081e22c84c683bb13842728b78839f13b42ac8810806709dc51b40238af62e4a00ccda10b510046487801107d207740ec829f018a26440ee81d907d20a7c0588e010ce618d445f40118022255416c891a802300444aa82ab121e076c0ee81d9087e) (ReplayFast.packedGroup 6 0x3dcc2f780371dc200f479182531a0a3de43678649107640dc221403b80763ad40168f73009e01347bc80511e5e089c0168f731bb63774682860b0086282477081ff05360a541258f410bbe0d0c070937b05763baa028c02d046a3dca026c227005a3dcc0158f4d049a08d4120824b1d6a3cbc7918f41009a3b8407087eb1dd63e247bd404d885e3df40168f7300563d346ed8ddd03f6088c7bd8615101e3d9201dc02d049a3dca017c6cb005e01345bd402f809a00b47b9803b1eae00bc797802b1e9a094c1a88f22809b00b47b9804d009f0904791404d805e3cbc035802d1ee600ac021824b01f63d04217853b0a2500ee01d802f1e5e01e46ed8ddd24a100ee0158f4d0076089c0178f2f04a63c8c0168f731aa620ec3da85b680773dbc01a802f1e5e01e403591672902026a01ac02d1ee600ac7a6803f00863b8414c8f22805f00b47b98235005e3d5c7b28031805a3dcc0158f4d0bde17da017c031005e3baa018c02b1e9a00b47b9915b1ec900be0168f730c3600ac7a685ef09a23dec41a86c9000247da016c02d1e5e03dc0188035005e3ad40158f4d0c0a010c9158f57009a3dbc25a804f1dfe01440c8842f013619847be80670c5200ec77591391ef501460178eb5009a3dbc91a8f0d096a00c40168f2f1e820d941998c78809f00bc75a804d1ede48d478684b5006200d40168f2f249a3d041b2833304622da2026c02f1d6a00d49158549009e3bfc926804d0f66150a027c02f1d6a00d49158f57006200b4797802b1e9a433c3f89037088901367a0802d1e5e00bc75a803524563d5c313886d028e0fb40188ddd0c9e3c3440a9187227646f2018c03500563d340188f6f09163d9201ac02f1d6a00b40278f2e806311d40188f230c0a00d49148f56806b00ac34d4031806a3d0423a802b1e9a00c40158f4d007a00b4797822b005e3ad4036862d223245f48908f0d1dfe1f947be4035805a3cbc07b802f1d6a098c0158f4d0c0a490c018c47f1ead00be0158f4d065e00b47978233005e3d040158f4d005a3cbc01880511dfe0154791825f006a015c08085f50099015602b85fd045a0402028c02f1e8200b4797924d01ed01368e48f78806b00b479782331ef600c40178f41005a3cbc02b80551e46493477f88df231900c60168f2f01ee00d4786802f1e8200b4797805700563d34018924d04be3bfc0b18233010a1dc481b803b1efa1f2c0284035805e3d047b7802d1e5e00d402a8f230c0a097c0e18f7b0c5219844668f64806b3dbc88c8f57005a458c797402f805a3cbc02b802b1e9a00c411b8035005e1edc3b987f324de02147b781691e1a446402c402f91de00bc7ab802d1e5e13440e18f7a805f015479181d9005a3cbc11b805700563d34018881923a6450c78682ab0662018c3fa8775005e021477f8161009a03cc477834d02a9018e01680a080b3433c7ab4055805a03fa01ac02b065e3d32016c02d04b61b2a017c47d02dd00b6365802d1dc203b47b2402d80563d346ed873f1e4617f403582210c5e443c2098331005a3bfc01f802f1f120ad429892011f0a02547ab8475096a04e47b78f0d00c60152017ceeb007e01ac110862f221e104c0168f65006a00bc7ab84ad1f0e0b32017cf0d00b600ac7a68ddb0e7e3c8c2fe862f221e0cc4035802d1dfe116c23b80551ede12d405b802f0135015611d8866805f376c39f8f23005a3bfc3178f41032e00bc25a91211ef900d601f802b1e9a376c39f8f230c5e443c035802d1dfe41d47a092711eae11dc0158f4d047a487a017c02b1e9a11dc11e876e805b00b428a87a31d6a0ab48cd8f6f0f6608ea016c02b1e9a00b49268f2320ea3c343d18eb50a7611d42568f5700c6117c6a987f0805b1b2c3d9806b044218bc88784131bb61cfc79180411e82076c0158f4d06c60bfc013802d08ea3d940738eeb01523b8411e8e4e805b01047c2402b805e3ad401a8f730056457c797402b805600b401a8f730a0a3dbc0178eb5096601542de823b0a863c3402f8f23249a3d0411885e880ab00d47b9802f1d6a013e13080f6805700bc75a8ddb1bba34ec253802b1ee500be016802f1e46013c78681d901c63bac3b0805181d23b82027c02d006a3dcc2828f6f005e3c8c9268f4102ea01ec092819b009e3d5c2a1823b10523cbc12a82491391013e01680351ee614140178f23249a01ec092819b1ede3d040ba804f1bb637740b88c330a12005c7978f7d046e0e0418390d11f9e048a017c02d009e00d47b98ddd005e3d5c61980fe805f08fc01685051ede121c02c845b005e0144786823b02d61182028c05f1e5e00b403d8f6501ca076c3b08e94806b1134015c02b006a3c8a015c0511d6a01940ed802d0a123df402a807d0bda013c6ed8ddd0a0a1ec47b78f57093a05d430c9209106e288c786802b020e046403a8ee1004e02f4868405180ca00b4027806b006a3c8c308825303fe046404d403582be3dbc02a807d005a14247be85ed061a00d43d4881310c220ec02881c8806b00b42848f7d061a1a740f280351dc2130c294415f8a0a00b2032c02d0a0a019207bc05f1e4501967b7805100aa18f401685091e5e186c7be807d0bda376c6ee919302be20e47868feb01e6019475a806903021ebc7ab8501224a133c775406586d62dec03d826c80ab01f401685091efa17b47a080551e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47943aa8dde874b43ac39380032656015c2ac844d260d0e062cd8433086a124c20793e10152420c0c0804b1e9214cc7a2435582f60d54460435983fe420a1aac973059e26621a8c1a321d50d363a187470d521d6a199c7810eb5071621c84370342161c8f2417b918205ec0e48583038a264c0d08332869325440448948838b071447282c18366339c1d880d6838b413c88181c90b061c842bd81c511aa0b9446741c5834606cc67392f907620ee405d8101210607142b782c0866b103c06b4333886e10e4390857b23c9066e20c8085038905ee450817b0256066c457812d116e0c8620a884a848b10e421b85a9048a20841d283a30ff1066e0bd812d025607242c1819b0642264c2198439086e1c842bd83d923ca09146db8dc702ca14146b94321824a235449c841523fd0b0621c8435086e47942678dbc84b7096c2bc42bb87a60dec122c439086e00641d483ab23c9066e1f58fc90256238409291ab033601cc21984351e8a14147a9417b839223040bd84350872160c2918769104a16a42bd824511ca091c4ad4245839210d421c85830a461da441285ad0b5215ec46081a302f620243fb8433048a1c9447285a1093e13944b4898d0d5215e426d845104b713c404a42458392160c21a84390a461da441285a90af6230440687e1133a0ff43dc9289126909062bd85a882f710d421c85830a4620343c587a1034209140df83ab048215ec46381bf07ea256c8d680f902f60dac45d405580aa06c2124c6ab294d091e1f5840f0021074e1f5840f03a507264c080ab8156255c0e49173133107262c7897306420b0412d82490392092c88189650576238412388a085830924460425b8492096c19041c98b1e16242c688b90392236a124d29f0642067c391858f049625944b988a10582162412488e10f9a04944c9857f04810cbe363874486472a142bf91c2864302ac4ab4241887210d412042cf8e4a2292146c87709a2114a0dcd0eb09da06a40d381b9028a11c495241b980b2009c22c850c8157264c19085950b660f642c789730496259419085950372425c2a482cf0e92000c4cc83fd051a1624460856125122284498808101561f543c493dd128203e4347841503623e2c80480c101290c8684b8557212e15244b988e1048a1584450431784ae0c4628e903085e31fe43a242cf85de261a166c1a50b22073406e8f8b09ae1ae45aa8539000615e2160c9730577153c450429b8e620cc414d42b18e320002156c06d012d09162c582450862436a09ec10302790a6e38c870500010a663c793b2851f4cac339865521150a362bf83fd05ca067c1ec8721087210dc2c487f90f1a1f644398a851b9a108416c872d20a202c4187891d0ce62444916893081570dfc1ba837b11e62384460893101562502120c241100a148a145c24f0e5d09d63a787c484b707244604257834210e421b856d0f4206fa129c0bb018201b4013424f8ce64caa126d4110e764432125c55f212d09262c58247848a20343d08092848b10e421a812b0a45074631b81d0842b1674a0140ab8636047c17c83ef070a046c1928005237a02ac10a81471de1085617c838502360854013424384ee0ecc17f82a1202601240134241886e10e43e8423d88264bb211dc3e51a5d0226226856325de4cac26384f109de015c05d80890ca212fa11cc3d926b2501211bc23706e20dd4623423794020db450c422d80e621a2115c595028e420a01dc03d007508a6344902a844715ec1ae85a884431394986401180222192105c011111907fe00887608113004404441fb802218ca0f2c0110ecd076e008885883b3004441541d3802221720e4c0111159070e008843a800f0044003419b802211b20c1c0110d650606008868082e300442df416f80222d7a0b1c0112155057e0088572829f00444234147802218fa09ec01102790406008827481ff004431540fb8022187a07bc0110c2d03ce008860c81cb004430440d7802217e205bc0110c8d028600885da813700442f3409580220d32042c01101ad01f600885b880eb00442a9406b80220f1a032c0110669018e0088d4280bf00440a7405980220c8a02bc0110621015600882f080a30044231404f80220ac2021c0110415009e0088026807749842fe921c803f141426440118022007c01d8954803f3f3c00f40118022013c00f4011917e2554147804300a2004416887550486246a028c1d900a9010e4aa828f03b21d6c7928043002201444c5405593223c94008805185160a3431a404f85060042026c0ad1bc9010e173801080770b9400840378b0a00c201ac407059d00c62729090805f0844750402d8c86020c250402b86b20d541e74001805a3dcc0158f4d000212347b240018d963d940008f79005e3cbc02f8f23008607640168f730c3600ec0158f4d0da64574018915b1dc23d5c77580a91abe0a7403685e521fd00060168f73005e3cbc30d803b00563d342f786cf0c924fb441d88391dd640dc8df8f571eca42640008835120100be01d802f005a3dcc0158f4d1bb601ac01b86130c323d5c2558f651ede1b4c01a804d1ef219b479182531b12183c7be9027110501360168f731eca1b4c01d802b1e9a16dc41d9037236a3b8402692611e4501361298d04806f00b47b987b5006e00ec0158f4d005a3dcc2f791f6806f00ec0158f4d005a) (ReplayFast.packedGroup 6 0x178482887b925ae1b942f991570c421bda242c3d9065a09dc2bd85ab104239a42098c8088ff11fc1728be088ff15ec1fd83d9065a11fc27082e5179a0a3c9958a750ce64a2418b8ba888ff15ec9db885705ca0bac064868f058e2edc1078b4e88db0f14653446181560f8c204857b0b5641f4410882310fa3f8c81893670e5e1b9430e85f30cea20ba22fccdf1662117c230846385b23072230c57b181a033c20286692665117e50a82d913dd117625c845381c203b49db444385ca473a1e2ccd3078a2cc42218c8b08a63f3c66f858719b200c45ee44538b0e114c1f48cdf0af6117427285ab1046408455f445d8af62af48e590212151110e1e28b31088611741f58e2a88bb2cdc229c58708a6161c21acbdd00622af498687ff09c210d2229cac119b608845ef4443945a110c0198443081a22ec1f5858719be15ec6708bdd07c64a2487390291f92011c229882110e60a2c11144539fbe21f473483c104fa4b4c01344438886337c6708a1f157d110e2218587157e111e5ee84458ffe4c3c339932b06b9110e5608ce317be4c4c3c68fdf1416320c56482e1170910de8108822878b10dc66f8b31078a110c60d8fcf0889110e7e78b5b05a62f6a1e2c4430b0e15ec2238c1b150613941f285ab1042208c7ef878f1fc6421c0d6920b1fe6301407c83c517f1111e2bd8b5b019e10142234437991610dc56d842e886f2cc421b8a2f135a27bc518906b0da21e6a21bcb31257e337c670843708723f7c4108223051e2afa21bd279086e1e6c3c78c57263e2afa228c0c520550ace1078b1b01920aca223d1cb266511162c38b5b00622e6a221c9ef16b628aa21dcb5b183910e68358a0b180910de8358c1c886b093c65f443397ba0b845c1442f983a0b4c5ee4137883224148418137010908ae20a822b01523e32121c06b048510b6205838911750eae3e4908682630fb40f682f902610ce699c8878865708ec3628856864b031484543238e9a3dfa17dc4090e4606847ef887d06721f3a112c2f9070a0892178c27708261e547ee93891c22086403542bb8afe1e344398e1f24ad042e085947c83930fc40f6928d04ee2db4806811107260cac19283bb05f60bf43038fdd092214c20e2c79b110240c42b386ff024a10b2055c1c5034a02ac15d8432815707244b98583132602ac1f28721039215f40cf8439086e10d212bc4170e260d320e2c1c511c10746411878f1fc610ba0e2c0ab039215f40e88257038907460e882578e42264a0e8c0ab033e10dc21c81c90afa161c3e9887904ae07443788ff31325095e0e4858701f20c8c4c941d1815607242be8587086e10e40cf856d0f42152417887250a260eac1d083d707ba0f9412b895b126a04946b88947210e4c944538977072213b42cc912b033214fc036806303a10eae1d580ab033e10dc21c81c90afa161c3e988790ce6495c4c943ab815607242be8587086e10e40cf856d0f2e4dc40d742f18392161c1d580ab0afa067c21c8437133a1c8417844358ada1f4c3cb8879085d10ce4cc83ab83921614055857d087210dc391819f0fa621e41d58797132610c61f2842f9b9a0f46a57872e878f4b5ca2f84e68773195c37143ab815607242be819f087210dc39185850ad90ea62769092864702ac0cf8439086e0c8a1d1c3d70266162c48941b98ab606e21c0c7130f01035e22b845903ca096c26d40ab8156035c4c043598eb600921a6c59d06990d56207859b06b2124a1a4c08d190e021c01343178ba61ee20ffc4ed122a51f40ff908a81af035c460424581760304013417b88e2360206bc99302f6091406b81a3114215344cc897305771c9444f41018b0e15ec1fd87ac81af05ec122904f220606cc1dc80d712be240c452894b0b06152c018834881af06cc1e881130af61c842a48439086e035c0d0858707f6095c3fc81250fb2524c0cb40d783660ec406b9311059e23a206bc1b3076204042c188db19ce035a080c1130af6152415d81b307624be467380bb089a0c5c46d897b0b42040484143178a96259215dc721086610e421b8db70a261fe4444424582f609144b9854b0a9a0c5c15d835507010aee4b9854b05763f3c2198db7089a0b9448443178e4215ec2c28973062e152c2a6843311ae222c881844d11aa36dc15d4317887210dc0d09287062d0e0681481b10226225a1aac355048e225a1aac0bb0182152408091030366044c4a483b1282651f219bc46900ad0c5e204831685770f641fe85850af60bbc39084390b8616ec2e284370ff21f44439888105b21cbc39b82e50d32210c8ab4245848a068c0d983b921d509160bd88a10aa21cc4055928912ca3ec4470859b262e074c4a0875512ae0e641ba8f4282f705ec46083550e4607244c9857b12e60aec1c08245038a222a122c3810af6166c98b8893048a074c44b4245880616143918439086a10dc8f2873d048a371c6de83370a6636321c0c57b0b0a1cc439180ab087210dc1c088e121360eaa1c0c57b0e46071215dc9730af616143918439086e071415d91e507460e0447043a3886636dc2828dc685771c8c2bd89730b0a10cc21c8435086e47942d483a31046209c7f187f70e5a1bc415d946f093e252215dc57b087210dc391858523ca0e8c2d488231fc61cb441687e107521cf42e385c30b760aec695885b0ded0f163788d708757)) (q (ReplayFast.packedGroup 6 0x2e0a101c2770a1101462c480510406329c1728a7515de0d5c5ec433f87b250dc68442038b1201442428ca705de0bac1018cd115762dfc59680a50d5a529c1fd8c5318fa0db438f42038af6080c2808b311092114c24e42038af6125c35682eb08361efc8c18d9f0cca032437f8203067e0fec9db884901da12766e68abe867f2b745828249067e2c4224bc2ef157a11745974485994e0b645418c1915f60d5e2bf845c80a3014411cc485194d0146961803300a107261ab86ed28f101462c480ab00a212fc2aa8497194e0f6417782eb19a22cbc5c0857b07f6161c7098cdd039252a462a8c8f06da08e42109275093a1f622dac1111a45154e2f985528b1750dc326458983964b0a2aac2e505d2329224bc497178112fe02884bf1819014616c82dd194900be0288555002e1ab406d802f0c4a17722c0c3dd035d15ce1f4901a805f00bc028456d8ac216c224ec87d0be621fc39b86e50c3a199c34c884d10a2127440b81d511b20bec38343498cb20d24994455587e24b022a9c4b522ad035e39285a1116a035a29dc245205114e62bd81cb0a6a16ac411878f157e4b445ee422984ee0fa434482290542030c35691a522fe10fa29ac581257e14a63a592e6886b072c21a8587165e2bbc9548a4e888f111c2bd8abf2042208c2d585871661142635d85eb087d12a63dd84a88a07106c6cf44a58f1e3f6a227c40f117510ee21d8b30865b451498941638c6206942d087250d5e058c191c457098902ae66f8a2d014202ac24242cd8d32213c25640ab821202840558509059a0c8c1ec832d0d5a140a196c5011f9e529c19687450e3e0dfc252432384ee4b3c06e8df306450cb61758a6286470bbc1758b80859b042405080ab0a120c8c1968109015616540d282cd01ba073426b945901ea15e439380fb0d16113c262432d8142042405585090a520c8e1ec8fcf065a14d4191871e865b2b0c1968a4e8a53042429480aa8a6b0ff41fb8c848a6717cc37b8861087114a606e8f8a8a3b1c9c83445098b2613f2282c1ed1fa50cb61968a9e8a070bbc1758cdd165e2e0419694a9191d14061fe83fb166913fe3838817087113f61778cd8897f0bbc60d44b98cfa12d642284ac8157307416c80a0801302ac00444b381561d8a256c0ab0ff512a60558800893b02ac8a6443981561ff2191c375190102865168109093a329c050874f064610e435685b521c612a437044a78d12506221cc0a102120c8c3a78438894342f40ab44398b221282191c109014210e4191842e8873042455f80a1085e38143a783e90d121b7c371862919162cc426584c50162115c6e686610f1a30847ef843886471d3c34486e3267a16d2050c109157e02840e583230955129656e86c7170d127e20683e904ee453c80e40a182122afc24f84ab02122afc24f84ad0e4a42043f486b50d5e129c59884a50142113c262868b19b2307416a8bdc894b164442a81631ca602c46e6878d1fbe30742528c80894f04248408abf093e12b42c88b310966028471e8457098a1a2c25344b3a1021abc35a87e90e4a164442a81631ca602c46e6878d1fbe12cc60d84a518fd12ce16e8c1c895b1d34255c74516621b1c670449fa2a2165484b84ab016218d433984c5009643fc883849e8957425c2ca81a5098e09cc8838002894f513457b85c8887310e46428c1f094b100499a44a18d5a523c370822d21c5127e2ca81a5000615e412d84f90186131a20cc419034a1a241f682770d0e48b49c48e11018601949988916893b329c084824ba35a068c12580030b22121e27e909688c7105c3a493c4878b475c278809a865715fc90541098212334a008c3f1002104261e2810906560b942438462891709dc20c81a50e4a16843c086ab0d6e0f3c33286ed06ae1c6a243cb7717b90cae084832b090e13942708cbf064a0b945ed448782120b940848cdf078a121c20c80dd2916122c24bc2ef17b5122e2bd827705de337482d8856890f0bbc16c8c1a82130424653444381820152195c3c5039630741e2810919be110c195848705b221dc2d08725034a32949548bc104b6030c103448795520bbc55e432b839615ec245848705b2307c60d858509ca0caa243ccab181a00d4652444382120f142218a1505b2072c4f7444399be04241e28443092e2afc822857b194e121c44a83f91839121e20e8486892f122c0e5846307ca4c5424b93df1b99125e2bd878f0f2e208c43d85a90aa20a2c64d448b95520b640e58a828887072c2218bc105b22e6a084ccd30212072c1e24223a052405c87380bb028e066a084ccdf078a088c392840f09160fac084448b99162afc223846d08aa16b2223c4e519b1088e66f83c504461d441848ce10af6161422384e523962af423fc5a908ab1b4441144478af6336422a8c1c8447091c6708585088e2afc344847f0f1e208c147822288ff4dc46e6446d851e0d72223cabf0b0a111a22fc57d15810f1666983c508be11fc598846d0916384a248c375256d122e51686ab07f6161c20d8485208603240e08fdf0fb21ee4243cd9f18ad12161728bdc88ff337c1e2845f257e2cc423682ef08fe337451582e5090a2f6a23fc46d078a117c23f86ad05ca121c4ee447f99be0f1422f8b3108da11fc35684878eaa4b22242c28305de121407383fb0af6139c910879b1fbe1e7c7f187d9110a) (ReplayFast.packedGroup 6 0xdac0b84303860630441748b9686070b741698bc4815f3f9c1de80ae85470bbc16c82e5173d09460748ea683f717340fd407184ee01c20b8cfe302e106064d785972426465c1a7854682e34aac252409987d21e4200dc17100364a9c04c415584ee08642e383428133055400d817107d209449d5809900ce50240c094151ad6527a04cc91502aa0264128c01b28e105560b88155003649f20aac2a302e20fa400d8c21044e094423a941108ce47b49d5815512560c0c3448cb0860744d480f80011e623c3c40d8f5885472454128c01b09f9090e2a88c16846714342a1421f8cd618a436a86bc8303423c0c041f1a0f2496a0f7c30d1e0505be13b81f103de084c181809a80e3085c0b781e9079d006e0b8801b0b4601c40f38e1121d6079c81580c304ee10340d394310a61079e344875082df0c0410c8242811f085c23c407182e2006c1f492eb23061aec10187090e1e10fc80e8251088e4a3202fc7251a41006e038805f02e2142c00d808f00ce08cca0e912d27dd023e0b8801b00be142c0f3807107d2168c27a8e93043e43b403784670b2e1a24a0886a10db21a9425d84bd02de16f42ae84f30e1a0e6a00dc05f0a16079c03881710b46006c033808f283a44b418590a305464724a08408f80ce0fa484d808f218243b4a0a829f255a4eb480c430b80be2e4416e8b5c803705c41f485a30036052e9d684268037168c3a881710846017c28581e700e211d4233830b0036165c0a59417095e178a185c5d31ea23ca418582dd1721079e2cb81e68ba713945c8450b922a01c2119c59707d2426c9d186d72829052e2338597097a4fa4a0b915480e3052c2cb817100be17942ed83e90b461d4427a82331d26087c8768fef00e2142c2708b7a8a17006c36d86d9294236b415142338b4605c402f85e50bb6052c3a884f507d23a4c756821f0ba643b411980711e51087e207909b262e0e6c21341e7a4263e2426a414b82e2017c2f285db00be179410f81710e96198c0a5801b03b9052e02f85e5043e05c43a586631d5a3d7400d80230296079c2ef414b8822426c0a5828d139a142c2ee421f9f12087a2f2c05f055202662cb8ecb007e427404c45df96f2177616e8b5681c73bbc0718eba8bb74fc484d809c8ba7008c5ae823915c1079e0f3823916b9172687380b88b3715ec2be8a8a80bf05c41f4805f26e914362798716892713b4249826d012d124e02280410a1909b6034806d254906e62cb81b884cb09b413286051dcd017e02f81710ab2000c27683950b2e4e9424992d90dd615e2249c3951d960aa401f909d012d0afe2618f46830343b414f405f89da05c42118389072a060402f85c912290606001818109da05c41c483950b2e4e940aa92d91b023a4c2688dac830313b40b883951d960aa4061809700d201b46c0414b8b2e420c0a5809480bf0fa42cd84932106052c02f84931d2602a40c0804b27d1017e048825d057e017c054829e8b93055440842359ed208d479545c78e4e111c70845c5888e4caa2e1d2570e5e0f7c54a45c180e2019c136452b881e166c0d2852a86070c0c02145bfa822000a2dec3e9084e09b41de920d054116ee1ef83dd156116e6608881f16390a9e1f682a68a7b0274086442f8df610ba03bc4ed0a7a01dc89545b78eaa37822c9c755283116262d18e12870316641c0445d8afa11722aac57b0afa2ac227bc4590186132225fc58509ed05c60b881ff8ab213b40ff881082e305c42d180030eaa12fa0b8c5890a1205c4344931c82e32b14354859704ee1e0420d87090e1e4e440b8806b0aa9162600193a48aab196436e433f904620b43f0833e8a73030ca1c888e8a173d447ae847b09123d1c0228eac8a1321d4280cde3097d13f600184bf9bc243aa255c4ab097e11ec6b644bf9eaa125475544ab9e8a3d2c2448ea886af02541ab449d834e4f8a1abc357017a009a0efc72504ee077a224c44914a1125e2c3904c8893068c062844888a70b6417789f2846f114c11b8c70890b0bbc16c8c2888a708dc507837b18750da67c482f906d1111e345868300850d5e1ab8026886b0ff43dc44339d92221c6d38f9a885f115c285435784d602ba080c87310f23f7c3eb810082770f4c32940bf828a04ea05cc0b9017d0afe1de942104d504ee09d802684eb04ec081819681ff4c441dd81410d6203fa11cc5870eda207a085c6ff1fb1017603286de807b00f42fe805c817f02fc01340ab89e2042a028c07f06fa05f2017ccdf01560144017823904ea3ffc1ca843284eb00bc5ee82e919b108a620992cc805f0144055802f07d20afc403871906ae10349708275000208a41768b8286af0144055802f085e1d3c93e8356885f0afc1f488070e32000460e82dd045333749488c7e805f01449618229005e162455f8593095500be9618229005e02aa114c4fd194d038632d822c80a3334c0558051045210bc21a84470396322c29c84e1157e114c0708ce088a70a3c592444787d64b84219443580a202ac114842f081a111c1ca88bb0869111e2238b4f05d22e02223c2ed05c22f6a114c22919a510ee3cd878f1b723732114cfcf00a202ac21d92d5039608a41f4844688773f3c02880ab0876322c2298b3119c2038455f443b88a6121421d8c1a890b0b7466c40e18b0e15ec20488491b9a03b40708eae88a715cc1abcc1d05ae))) (q (q (ReplayFast.packedGroup 6 0x19cc33542b994de00c454a419f821a0ae47e7819f0b8a319a0cfcfcf088e319c50086bf0a9a31940cf8a968b8b317c321803486d304342158c46857304340a38a0118ce0ae42a88c65189e0a3c54b42b98b0a0a042bd85a90c7e208a140ca99261e2ec20a3c42b021a091c6234013802648149e8412190ee168420e828105723f2c9b7410d8242043420e90190cb2043409083690232051c6b785c4828f0fb41c381468b8b168c3ad908d083a0d342d081a510aa12940f24369809a0432090c10d0b8a196443b80d3227a19b41b48121009d096e0d2825a8cdb168420e801b0e4a19c214cc57b09ca08ec2d5867310460a642664659821a013432c466b81ae13320fec1f503f919a651c89e3255226c2330c54928da0d7232cc2d305ba2faa2e2c10d0cb2006c02685a1034a168c3ad908d0c4e1ad425285c48cb30134151465589be42422f3c54d14310746653854b193d0436086842b286a32ec0e884070caa006c22386590dfe228c2f346598afa1cf42a58657993e0a3c65c4655880e074425c8b4b0726195437f8d850bcd19562c2873511021e3c9898bc6833f101c2be873d026a1c043818695033d0746a1a8ff5155d04360e8842b0219194e14d8c94821b04349448aae86ab0254a214309806a32ca086c10d251226c2086c30906aa19242078fd724f2167c086916b2105154e07984d486ab4a2418483550b46154c32481088aa714944588aa286130d540d285a30ea20c242d18553090a04222a9c5850a9a154c44287d70ca316b4272891f0b51154e26c8aca86ab4a2456941b5a35a0d540da45338a322832275cfe30f1e0f946e68a850e5e02c407c86730ea510e67378a06833f1614987819e886310e425684eb0f8247920cfc5850afa16a44118fe3026a1c8c0cf83e5043a1cb461a855283a3074425c85330afa12e4328802f1a82208c3c78fe3086233da328c02f0a9a19345214533880e1614391857d033e00bc3288135270616a434a86970d261c044118fe319e20f9410e872d186a14ca328c02f0a9a152c2be803514760a3c51044b9834a1216875844583fe000a0e8c57d0c92111401784b90ca20f9424281d11a8119462cf81a517ea1a24327c0f32656136c26a822d0db912e620387230d7e15f40cf802f0ca20f942428d41026a4e0c10e88230d2a1a5c38084b8890b15342a584850d12167c0d280f3051e13dc32784da8ca3167c0d280f309b62fc4344932b09ee193a1e8cd4110461e3c7f183d126a519362a6854b051e289a222c02f0b061114326464f8006096a326c02f0c9a153451f464d8b064c3a324c1a50b3e191e87580f30b7d12e67f18c350e5a17cc25c432389c24c32079c6a5094a03cc02b8322828f051c8f046458af6152c14589aa890b0a3c4ed442b85b22ff4215804d090910ae16c8c2b083e168c3aa8c2d05de30a42158a8915b60b945d0442b87fa16141778c29083e0b945d082eb0fce4b240f6868f08564772321c57b0afa2a6231fc78f175e31949688a968c7b00fc87f463b8eaa253a319c823014518c6344932b199518be5f8931315a118ae7f1828a8c5328fc2928c948c4f168c1ae85651ee1189656a931317e9188e2be92ff136500662c183f707b215ec1ba80188c43154447a461f8e221c2c30cc05709950cf63c7832a8377132c87984c6826704cc19e81ba8c2f002c09143bd877a0f0c1c6835e820f0bfc08392ae8c2b33b438c89bf0001184e2c68cac8c23107c62c89f11715075e3cc932483ab07540eb87ce8c1f1c14507460d87be0f944d242f187da0bc2305c3e50ef5182616e845388a627b2302c0f10011077e0d183f103bd17f652193bf142117de1b885f7241517ee2bd90508ad30e2413c45258a9a161420187050a4a15a439e45f98f0e0142292ce6f025a14922fbc0fd28c5149e3568624882f160c461436987d2051c1c191e0856720847ef932518e109e620882b321ed07e622d852683ef434c1c78202828f07b439283ed237a09e420b82f9034a4e140fc81f700fa051c9b783691ac917d613e84fc8033153400c4423810a108a2f7c32715c110561e183b506510bde17b84388023105400845e9825605f2292c7050a49179e5728c708bcb102447145e39cde2c522efc40511c5177684483810eb5059e1fd849082cb0f5c2be858707f6059c2d4801902ca3c021bbc07f06ee05f2010c0210b59176e84889e28ba71a9ca3944fd8826432a108c7551ecd05ce35384fc82db08441634071800a01c20b3c3d702e6059c684878d02da1e9a0b9cfc707ae059c0b98d08873b0e749ce8f42861b04a4200830c8b9b166429445c98706434a2d2c5850b4a1cca2dec3e722e10af60cf8fa307c20af219cc4e5067214622ddcc8b15a516d6a088b288abb119c27a450d991630b2285cb290aa2270a121c24313e913f632886e089eb165c97e43a385a60b745f7416582ca22a2181c401074504f6087813c805b138c01641678afa059a151c2a3060507ee89a81fa897b0fc42e440d7834a035a257c3930b690a6e28a829a894b1c9c45a447987a616ea223c01b005d108e13b8df2864f104c19343c787ca258201cc0390bf5070e1f681c2873715ec1ec8018869f15f41eb8018868722043cd83c686171024185430d81fa4ef2185c4670b2e3f7c43e81c1037e032409293d920ca1a3c947854682e3) (ReplayFast.packedGroup 6 0xb0e568857d058504a6183834f1192434c0f9831f058615f4011812915490c7e2a88cca8587161c9e6930f154908fe2868b42825304a432f948306ed08d63cd865e822b0834516403b822a0c1c1a78f7f00750456183834f0b4600ec9448235047e1d6c4648114847f00bc9b591cb0b061534272930d136108d62d1875b00760c1c1a788c9047e49e41618dc90b3a1aec8c184a51eda4e6c2ea885526fa1c6c7a9868d0c721b047b5823522f23caa161d279007608fc183834f0b4615948c1932b0baa2154346423f8b461d6c183834f119200ec08ac11521a507cea37831f28fd045620d84850d76460c1e492b5058900ee08a85010c4e11347a7847525121434183834f047e089c01d8f2503e616dc209908b265643fc16145b7805e056410687ed1e1d08fe18381150a02189c2268f4f08ea4a24845932b28ca341475b8f25047e00ea163c15919fe083210dd283058e086c2ba4545a636208a21cc9d71cde279a1dcc43914390b0e2a29474841b145438c800102e7183c52040f78ba60fbc0fe82c305921a8c10686fb01ed01760b98057077201720fec3c303fa15d229fc38507fd08ce119853e8a1b0c1c0e5834e885719344da434f869e49e421544df8af615f44d9442b8092013421584df1386142650793bf14811326264850889bf0d3c645842b009a084402492891386207c7ef882109be14242bd86228a13160c28a85a9075f0ebc51f44df8cd228fa264c57b147d10ae026834f0422012421544938e4a16742bc442b892610aa257c62919ed124e2ef857d0af611b69448ad088bf1394648442ba4f210ac6458453962a14945a2442b968615ec20b882308564bfc3688a54885715ec20b88231fc62cfc28c8af2869f084416c834e875f11b44d8434f94320134108804905b22c7c2ef92890aa90d2e1478a1285270a4c5998a4f046211fa026c04d005d08c61ae828f19bd013611882db009908c6118804d223e168c215418184862b32026c34b0462084402483af009903ae2cb84d51b5a11bc30c404d809a168c1a7404d8b324a24026857b090a07fc8f7801b0a92124c06782391a02353ca2680ea809b4a24276848503fe01341c781812602198c8f78e7515f110ae3a88d6a85030a04529434b842201241d7834a877f1524070850a875f006c2cb864706e71f7c9b2434f8ea214021a5c01b15e60b5459f42f387ca161c9998f010b5240cc0f64231846200ba16dc5970c8e0f340dc42318462168c2cb8647077e367c2db42958af615f452b42938af6117a140ca450a32295a121c4e5047108c62848cd90422142416d8ca6842300ac5fe41718af6146426f929a805700ac0b88c2b00922bfc1c883e722062a241218ba1088e084405182308487161c98684e104630a3c60b42119042208c7ef8fcd264a0be4604417180922bfc609802b18563fd45448171051e000c60b854b037230720b8c3d907f6161c0d0857b0e4216a41cd88230fae1e3c7f185e10bf61bc41088a8902e2387c5d0421186d60fbc0889215257a0bcc60483af06e60a1c5ae84af174105c61f683fb0b0e15ec2d4834f02e2208a0f6c05b0c0a06b2026c3e725c900ae5fe8049005627d40f68aff0b0e08c41088c2b15122e84026930e846307b457f83e7185615ec1188ba1088e1a249b4942f0bca30b2118cc2b0af60f8c1188c0905f20e0c121887327724d9a121c40b1e221432118c57b0cbe4f343cd862b0485084600d8d5b24f20da20f6c3e703da2bfc6148c2b1512161c27280310af616ac5d088211046111c7ef878f1fc64c945428ff3181203e43788d4c83db2bfc6148c2b0b0e00c497f8ba0815b068c242404d851e090a015c04900560134344801b015a4cac31340ad8b461d94015404d815a1524121804d005e0386226946f260e1be402b84c4815b168c9ff928903da02b43aa8f711bc212142b2908b289a039c77640ad8b3a367c05686a9288e13541df86e10ef203845a541ed8b4608440568f6683d71484000402b8b4601249ff82a3088e0fb400d82830eb6189c6f08453089a3d3c0f58f2503da2b640958f0f02b20be4140802b079e3cc41fa834b11c63d0c118802285030a5414984c8809b15344fa4049885601240268bfd286a304a084d43d06d101360248bfd050201340248108806f2a345438a6d006e2a2a084c9f5021212e432485d71f9e111c32483e70c7e208c6168a890a4a302417c83831f9a30aa324c54d1839175e25c92890c7e208c3c785d7151118fe2d684e5150e214c60d410993ea168c25c8109048e30ac2bd841710461e3c7f1863f1511175e9898ba0809b175c64585d7009210ac0268bf686d30da460e45d780920a042eb89e917fe15ec1238a7b0c922fe422a84168baf30ac4fa857b0b4612e40849289082e208c2eb86891512429c1c183688baf15342c18a89261e2e821b4c719000230b43828c08850301242158c12833f175c9cf41478e3200043828c3a821b139462f4049828e0da419a943d001604341ca808d1d26012482a410d821a0b5c5b34147821a28040a3810d033e3f3c63284470502208c7f1878f0c7e2a5a140c41710a615ec54c4147821a28040a3810d033e1c940d285a30cd643ac08485830a9a1964140466b833e10ac0868c8b188d0ae615c8a988cb3160c2bd841710461e3c7f182b90c7f373492b80b10b8b)) (q (ReplayFast.packedGroup 6 0xc7622f8c8f25522a8a149c1f70076168c149855527fe14dc2d481b903a10c6615382898b5613945f54279807607dc1c98587023220844118fdf04f20fec7e281c1024a065c064855b0a7e00bc992831d177509e64118fe310423f7c01d81f70726161c15a8289044a09e4149831885130ad44108fdf104600ec0fb83930b0e046418e8401264a0a240df431d9fc61e3c9898aa50a32323a13cc17307ce09e20fec1fd0df210520dbc54b156d05966498221154d046e1c983ef05f2321c0b2940f0236009a0ccc5871042208c7ef8fe3264a0c641128c730062323a088c10502220fbc94a81b70176091405f808703310c6e659803119710c6665b851919790bce20982f282db0f9c1c8816c862b165c1a184d708ce328a17bc6ad0b690bce1078b8885bf4c9464742b7a64a2eea0fbd28903ed0906881808903a107de12081f7056e0a4c01d85a327fe06e40e88cb9155e0b1e12787fe856f07dc15ac293178d075e53b8bf11776075c7f942a78af615f453c4241a51207dc0e5824105274b5401d4289805e04949ea427f83962bca120c55515ae161c13f82410b0e16a44118fe3060e00ec0b088ff14e60bcc7f984010de22a741c384ea84ff2ac49878bc884834c3c557423f839600ec96a8b1e83ef07dc118cff50075080e0dc802e83ef07dc22e82eb05ca296a0fbc41f03962b5a0edc5a327fe06e20e2c2e515e505ce2d185031c2505b63a590f682cb06a42fa415f830e44f2094c5a1066637b208fc45f261a2ef201dc03b060e0d3c2d1811f27fe04a43ca8de110ea140c3aa41298076111c0708307069e083428180e10076111c1068307069e3dfc43a811f8076111c0708307069e434c2e4838f04060832070c307069e0384281803b060e0d3c07087250b46047c3ca85c92691047e183834f01c2168c709803b01c20c1c0fb834e81c300ec1f68307069e09dc28685a301c21a24223801b0a0a0a9c8098fd31c22047c3aa8de109fa0b1c1ce411f8d0e09dc20690d30b924cc418c831d062a1c6429885770dde0192070c03b07da0c1c1a782770a1a168c3a892a701c2111c00d93ff058e378427e40e18b460c1c1a7850d00761d4495383ed04ee111c9ff8de109fa114a053c173145901760d085a910423f7c4118409026a1cf42738567186a199c30e87010a3e12b48f280a70f8100ee0af812925120ebc0af854900760c1c1a784ed01c210bc02e86e90d56166483b87090e1e076c2ba869e80bb057c2a4812900ba4a2450c83d5023d01760af803b060e0d3c0b286ab0b9a38943a5835d0ade017437c866082cb057c2a481290a1a270c51f89e3148215ec1f1811f06ba28b414593bf1fc60714507411f947e15ec28689c309da0d0c7f1860b0e5a26c4378811f0a1d057e094830702be059494484df143228fc44e816d136107ce355859920ee1c24387805704fe076c37d8457205d059601d85bd02be04a418381652512137c0f98409147e227417989b083e7137c5218a1d115626d40b6c3fb05e505960af812902da05942848a2c82cb28fc520857b02c905b6183834f05f20e0c0b6857b09be290c564926482db0e0c17c8307069e0f9c2c385a91042208c8e68fe31486279c9b38fcd0de243bc4da415f8252057a0b2c307069e161c2d4882110fa3f7c2068e6907820adc15a920282bf14344e14129a51205b40af812900760f542d1850d0aa21534183834f0462161c0b283fb09222a8c55f8ab705120e043aa81f306fe3d0a118c3bf166105b6944812902be154432b8aae82bf00ec183834f046206842c3823f02ca0fec14987210af60f64120839b279a4c0c4718f0110460dac1bf80c9024a3f8c61a85fb0bc20b7c14491fb2912057c4838c9716de1aac0b642df8be61ddc09a861d0dca199c27f428995460a241128a66852708c411f816508d90a265518ad307022afa11fc12900760c1c1a7823f0a0632ea11fc2310b0e0a242bd85a9104620847ef93cd034204a420481350e7a159c09392891fc61e3c1838aaf047e2f1a144c129197108fe17b8dcd0512495a118c03b060e0d3c281850d168a08fc094857b0b0a16a441687e10a1a0c1c1a78b1f15e61ddc69582df0dfe17bc58a4129846204a411ac54d043702b40174129a4f204a42bd82350b0e16a44118fe310423f7c11881a300760c1c1a7850d0b460c6c08f8485005e056447192371de20e8406482450e5e1cb433986f126561594287851309de115c032821a846b49e401d8307069e103428682351b3e2d1211ac231034614343988453090a2cc2118d27906ee154414981290af608c453b8aa3156e0f8c32f8799051508c62a8854d0a9215ec11884ed051e182c11a8c7886ef49e401d83e722e20c1c1a7840d02520a4c1bb85870af616a441193cd0da22a9a1bbc5870af616a4410887d1fbe208c9e681a108121794734856709ce0f0496b903104e2049c06482b705ee480c54f42f78c3a3f8c7f986e51fc61c841f292571fe630d43e785f30cce0bda149d27900760f9c8b8803b060e0d3c28683770a6a114c149437780760c1c1a783e71192434c94281f30a7904a601d823f025249e41bb44af8d5a50421bbc307069e14342d183770e9614a42e6856f005e05642a6812b1e2e1594226805d023e4d8a1bbc1a3095e0b0e242802e825349e411f8ad117e204a4161854d0461) (q (ReplayFast.packedGroup 6 0x5960eb8cd882c7152c662828f19e1057e0048c5e8283004c5794121987e31041858c4a822f004c58f40ff9fbe21f4069c3110acd023605885808027016420e85a10e4a0694004808d2732522c06b8493094a322c19a81210cde045c85f83cf084a004c289819d1fda00fc2664013811a01640d285a1094a322ca4590bf083a1c940049399092619bc09083cf084a0cd408b91bb009221dc06b909b005e0b042a4815f0ac60a3426a8583001206ec0f28265098a4e4c2ff80130ce6077478e843303de2df43958a60811b0b040d2848500b210742d08725034a00242d1948b01ae124c25284f107e6034c1a6808d0eb6423435a8163098e1c6c8e8813f068e07b2046c725288e0234262871100ad034ea45856328960a8a046c5d5060a50ca02cc16500b2426c017405982ca00bc2ad84ed028205ec00481c701a6016498b8195032e03fc046839682cb0b040b2823f048209542708173034a07dc5ea427997ea0a3c5eb4255848215f411f8583001216ac410882310fa1e3c7f1825504f216040588bf31cde2fc492b867317760e2c26690d1078d09e60fa816484ab09042be85830b5620b43f0882110fa08fc0048baf07ba2fcc7378bc7177612fc16c8863027e1bfc1758ba106d64bd45a9424194ee08fe2c1823f04824c3498984e10f1a21f47378255051e50f463c4255a87a3252120c23f287a145409782b0847f160c569930d09c2084e66681fd851e33da0fbc59f094a03cc26a8337265507d6967804883e7069c55141ed81ca045c22c8cd7098d07ae22a80a282cb0b040f585830a2a07b42be81cb287a05941b48035191d07b60f5943d14e20ba464741eb853633cc1748bf283b72b2c16e8a8883af152c66241718a9605c20dfce6f192906f67378aa2834f39bc7e8813a832704bc569416d99521464652412f8e0a2a8a08cc821104621f47f184391cde14cc5084111834e13c42494105997a4efc639405b843a19ec02e40098462016c1838009009a01240828a550b0604ba082c3070222016e118932f060e0024026819302da00ac02d851502320b44082411985a232e202dc307001201340c9854b0056101401d81190b0605840df805a832700ec7fa819282db0c1c01d9103001201340de932f07ce00ac20281190b0605840eb92a10de2016c0b68ad126ce1e64550405b97e229dc1f2805b1fe5075e88181d702da2a8c56893bf16b616ec56541d78a96075c0dfcbd30de24dda0dec03b2206064e9978307001247bc015416582ca2eea0b6c32d15410446004804915e50026004803b03963fd452a811102da0f5c2be80090396064c5a18b3102360f420c9c03b02da107c0ed416d801208fa097d30f0237152c5a1828f16510446004827e80b721cc43c8fdf0ed6016a082c1d1051e2aba07bc28f03a1016e0df8fdf0e4206840e081d503d9002601d8111001204bc017805b01ee04142bd82e517e104162c385a90a960b940448bd281ef016c1fd8009025e00bc01d811903ee046c1f781110726161c41088231fbe3f8c99281c10192174c0fe8d7d0e32489c07b83bb242a1bc42f082e51779016e004812f0076440c088858700b604142bd8cb8820b09042d4405b801204bc017803b023207dc08d91030565002608881f70b0e00ec004853700b61e6c7ef878f025e00bc08282e5054d041641085a90a9618bc5e982bb156d016e01d853707f6107c1c985870232168c7e2805b038204940648ef1032e064c2e9855b011a021c239802f004e09f46be87550e3207ac7ac400983ee161c01d8105025e00242aa853703a216a2004c12f005e04440fb803b02da00242bd857d15aa08949df8aa4801300ec088816d081a0f9c097802f001207dc1c98587023206f43c688730c5e4d9c1f186f10e5e4fcc19484150ce607d417e80650dba095416241bd872604647ef81f300b64c9464b4105801207dc2c3803b1042208c7ef878f1fc60414017932500b631c40fb811100760e4c08c816d03e606f4109405b8726016a109c1f7022200ec1c9811907ce05b40f9862526ce1bc49509313154d0416411878f10423f7c00481f7022200ec1c98587023204140b681f3042606f62bd8624820b0bcc082855b072604640cb8ff1024a051404681bf037a159c0138401019231d413e8d7c842713b401d855b10463f8c3c7882103ee04441c9811902da07cc312900126cd07ce20683e710fa3f7c73483c1042607f2004c587054e00242d4812f005e152c5f88a7702e70a3c5e9412f82220b6c01d400983ee00ec1c9858710423f7c004802f056e016e17c8413041e321ca07835f1eea009c092827d295606f2004c11103ee0c1c01d811902c2156c1798bf103e6208c3c788211fbe161c02d8401037e070453b890d0011016e1d48bbe8013016c0978008822309e4088817305ca04442c38289033315ec5f841738076440c2c3831b17922f142bd88ea8223208414982e510420a4c01d81f704f2440c088802f02e60662088c11100750a4e7ef803b023207dc13c811b056a0444017932505de323a088c3930ab6044208dc3ef0726046c00291e084f30c1c01d81f70726089c2c381610b4609e4149841f0eb64ffc29b8f43063206e4017831d06620be4209820f064e0d7c79888711f5a3d62149c2790b0e0a4a18ed32f0b0e16ac18e93250f361e3c98984e51595) (ReplayFast.packedGroup 6 0xf7c05c81a314a203140eb84e503de34ba0a1c01b005e153467884e50b5a20847ef8b43103e30aa087c07d19161c9408781a30286075c0d78339040b153416141d78af6068c0b08c29167e47bc87591ca82872fc41698c2a821f043c0a181af255207b452a41af95e62d6c5d0414389ca2d0c99782391855043e6458beb05a630a205cc57b1122081203ec0b91f9e02e400d810f00fa050c27284df005e160c02489b107ba16ac411878f035e02c451f85c50475050e081810f991602e403e8573021e2d741768c28821f01f464580b90ae60b7416b8b9080fb01f44fa80b90286006c0178583034601f40698c8b0e4a075c0878b5b09ca26e41ef8d2f14a203140f7c6730b3a250a087c57b13fe0f7c08741d78172050c00d802f00fa27145508fdf1042031447c81ee828701f40eb89f4821f270411c881f09c21e6c3158a2080fb02e47e780b9021e075c544801b005e160c2bd821107be0fa4645841115fe30a427285ab1db2208441186731fbe1e3c9928dcd181202c4266838b020e116422b82a5078609ec135807d0285075e08781d7191629545ad8aca83af043c05c801b005e322c09e8b3f0b0615ec27285ab10461e3c6e680b128a608ea09ec57b16b647bc14781d6821f30ac16e8c8b19e1040e6458a388173322c00989f50026278c16a8a38815f20847ef82de812b15342f4401594a2040c09e8095002a02e204ac59f021e040c09e8095015d07c62a681f10b0613842a585a684b72a343ea8a7c84ab4cac55c424186f60fe41cd423f81c2319210ac0e10bca2c2a102ca550bbe2a22101ca5501262b4a0fbca5508ca2aba0f7d08b1449016e2bd87210b06016a0f5c3fd147e13240eec3dd10464d5c41641c9963e162c5a14133840a04ca0e3c387038504ce17a836f080204ca0ddc6bf0c11028e1a980a28373167c12d41b587d606d209cc5870c250086141802081c3058407040d3860e0d3a026c307009900ae183802a81470f0c0e44013802600bc044c4450371004e0098587014604e42be8089004200240698c8b17a6422c058828f17622fb40dd858081a7004c2c380a3027215f4010800901a6422c058828f04f22ec42c0878d0f1e03fc85440d38b0e15f45eb8bd508aa16a436888810f36034a0d6c44d2716160407c80b103ba4ddc30384cc8027028c09c801300422bd41478aec8147028c23a8003004206e45ee40a38272008405188230da22fc209cc0210112440c53b4021804204e41f0857d03d6022400481c726561a1414781dd01f205740d6878d19160b6c01780ff19ed07762b1937728fa13bc37e41c7804204e40f58587051e0884678413983de0224881813903d607bc0e383e30af60a2c439887d1fbe0224881932b0ce60084569821d01a607720f7c08922062b2c0e3802103db161c01841eb8042161c044800303d607b41109313261e1e340f78c8b199a03fc0ee41ef837205920f6c0210b0e0c8c0f5c08922062adc0e3857b03d60084044910309c222f407585ba83d700842c380892206071c0f681c7011200842c3910303d507b60188ab483d7195456541c78112440c568402180420224881801316860a3c52a40218112440c00981c70042322c04441c794aa2ca40e38b4483bb0b6c01740218112440c009802103ba294c1638b4080430224881801300060a540ee8a53164e1384010854b040507760449103002629549548b42838f13842c2930c83832d142c2822114a905c62c1817083771394985419d989a00c4628417b801231920aec5870a8a16a20a0cb450bc62cc209cc7310b75045e064868f250503ae2c3803104721182044c139178e057408b81a30026050407581170282022409c817a8283045c0d18485011204e408b8009005e160c47c811302824ddc7f6932a828332740188ca08113057408b81a30026067404480eb89261aa456280ea811306744108fdf02ba045c0d1802f0b0605042ce8493288e1aa426a80c900e607041fa82150112392a0cec8231fc620847ef815d0272004c2d18e130b721464590881f1829066658e8031164105760ae8139178d057608b81a3090a004c08b813902ba05ec35f8b2310423f7c65d8b1f1dd2022464f895319721384230417b8112327c0e888f482bb004c09c8b23063505060098b1f0273045c17281410272161c0ae83fb0b0e20847ef81c10192511c0bd4141822e0b94009814115e6161c0aec17b01122f4c27081990b55050617281170346004c0048821105a3f7c3f08af3103e05742428141005d05ee1778bea828334241b58fdf264a2eec5f991cd174103ae2798be901d5045e08b81c70afa06ec0ee80c9002605ec16d819d0b3a1aa426a807303d6513406f908b099638f40d4867f029e08541fa814083d71aa42ce84d500e604447bf9183013618dc22c8473098e13142b191b70cfe09a20cec117002607740dd81c702f60b6c2be80c9178e4fe43cd84e7033a0a3c65e417b96420a3c0bd414183a24cca09cc2e50281041e09c810683bb06ec0ee8bc683cb22043cd882301a616a20eec0130376045ca238b23038e15f458f8fa3261e4c343c6878f09c23f7c43e8315005e034c65d411783762f1c0e381bb022e161c1108cb2822f06ec08b41c7955e06ee0dd801305ca117457941bb85ca29da0ceccbd194607ac655417b962e0b6c36886331631))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfa010c021001200ac026807d25fe33c409e8aca80fb0084015804d103e3c641218b5b09ca3f7c2be882101ed00860108c290042006403e8447005e02342be80ac811b13942c380190b56208c3c7808d015b02b401b408d8026084498f822113a501f6272807d0e46008410885870ba202344fb857b07be3b642d58677104203fc02e408d8206166c27284090e4608442c381a10b56112c24b907d1042208c06680cb0d223f7c2b3851f0ff21304544878f07ba4e2c61a84b280fb028c010c17b1e32008403bc57b19e1008640f879f110a05ec96b868f019e488437f8f190f3647bc11c84e1004215248e58597090a480c03b81a901bd008634a86970e4600840098103088e1c0462f8fe30f1e10140d0808d07be1cb42e18c3500f902366638181011a422a0bdc81f1fbe208400c817b18c6060c2be8acf020628f43108cc9064a0e8a0c1c81f0f361e3c00c91ef0472138466481ff21163374058854d0b0228f40818ace82f7207c7ef882104862d6c272857d01ee111c009821b02bf00644da8ac30c4207fc55c40f78b5a00642a68a430032040c56940a3803230b203ec6f5096a1b0a00cc17b0032028c00483ed003601f4245804880fb028c0bd850300fa006416c821080fb006410880a3001201f400d8fcf02be2c7c07b8aae81470064051948b0091028e00c8b0b03060784051817b003201f42c383fb038a00bc22383811e3e08dca24938e838b0fec00c845d038a077c1728bb0838b0fec00c81c503bf15ec4718a00838b05ec00c80331531028e00c81830146071458540a383c2004c0bd801b03460fc405181de83c3006410882d90305076e35d841b27c905ee0bd807d0b11071622e8a96830701f400c8c4682f7006410882d90032012403e8b1f02f615f400c821100fa090c659417b80fa2abc00c807d0462311a0b7c58308ca1534523824114ad059e1778b408253208c22687a4818b15ec2c183d306f6153420b8a51018a0e6c41180f9074e1f0c7f183130e5e07849f34015802a004a081cfcf0025035e0ff8ab681ab0bbc17289e0815f004c4db409b8026276498789a880330064056809b015e03541ef857b005e105c4118fe30e5e19cc06b84c48137006405680af01aa006404d802f08ca3f3c0e2409b8af601f42d18ca7163e177c04d8c1281ab03545a18103291630aa081c07d05b232e206ac0af00fa32e41e985a30b0e11940b38cdf04ae325204dc59d0222384ca4780d50136036c2214019803202bc0b0816f02f60dec1838102803302bc0b7817b06f615ec03e85a3005e160c2a68891003207dc20b8241154644f44128a8905de04943c38129159607c4028870b0e22015c55b934f14cd05ee03e8aaf263e1e3c14788230c42327a0b7c0af00fa168c0af932f15a2224444a8cdf07f20fdc61585dd1929040e03e85a304ae12141cc8db2815f02bc7e7810302de02bc183807d0b46111c4d88a1908ba0b644e189f5099244f4094882303ba4ae4a1b83f71e860bac507875b0492273a051c41b0d56199405191828207040c03e80af0b4609dc0888f7f0eb61a246be84f70135040e0578183002a060c20e810302de01f4057801b005e160c2d182d91512076c1fb8c0901ae0d3414c817b1851076e17781dd185223e4344932b182d060e057904f02060b6457f845d1511040e03e80af1826040c8278aae820701f40b780af003600bc2c180f7163e035c14c8cb30d12040a0bdc5a1034a129406b841d027e041c07280c3099a1c4403540f78af603dc8f7416f815e28fc0af816f05b24114615416f82be2d0c22e904f15a1057e03e8cb8823f413c2aa4103a656512a057c01300fa02bc1728a18815f004c4f1407d815e01f48228103015f047c00480af02f6057c5d781ed1615057e0578c8b02bd050e0098009140627544ff81ed137102be057811f839601f2057c0af020702e403e40af815e00bc167811e815f02bc272811f07d6040c03e85830a9a16b441088251fbe1e1c0a1909115e604ac32f8051177615a45a94143815e1394081854d0b5a20943c388211fbe047c5a181030a9a160c1f5807d0256197c0288c950ad22e4a057c11f020601f464580af005e2cfc2c3918325d61bfc1d58c8e815f068c03e8c8b015e105c310857b198e422c35d849301820f12057cc8b167e04ac2a6858307d601f44108825015e3f7c3c3856900a22e4208fc1031916047c2728182823f040c0b0807d191605bc017818323061aec97586ff2822047c28584b714a9047e2c381430756047c55241d787124b2c3c84143a122050c53b418399e2050c565416f820601f46458583112215342d6882110463f7c4018fe3050204ac91b80c90b3a460c35d86ff03f21372081c1031f9e040c03e816f030600ba0d7c0130bb5060e9758be882df004c6458a3902de28fa0b9c9e505c627420b7c583002600c44f1410380fa02e40b78c8b020627144d089c1255226da081c16f0206161c4f181ed044226ca0b7c07d002602e613b83e908221c942ce88cb23061aec06d843f0d9a05bc2f58183160e1a2c21e407d8172069403e82c282874c7c3c78797104621ec31081430fc605ca0a1c28f198901f603e80b90092091c645889103b5043e0ff831e817302e4108807d02c2034c6458c650af62c2c1218c5e8173043c00d802f0b0601f464587250286) (ReplayFast.packedGroup 6 0x68c00880a3141a072c4e093bf0585028e7e780730b0a13940d7810300e213947e781a313ca28441ed82f5058601cc03881031422100c2c28fcf01460fac008840d0e4600ec0d18019023217f43828e6f11f216ac2d689c5110228942b585490ebe074c055800104e215c438e4071820601c47e780d481a700ec17789fe80e3040c038810300e616147e780a30022034c51d889913c215ec07589c101bf0fac11140d3820601cc2c28fcf014600642d18751035e0fac61081728147286c50b803113b101f60e5814280ef0b944f1407189ca28e2035c1031431016600c820c80af072c008404b85362c52024c3f103461fbc356827708261474332821900e201ac15040378032319a010c5972406036c03e4015888e004a008c015002200840d28035874a00ba00ac035002a028a01ac0350042069400c8037088e121402c89ee806f00d428a89f5006a034c0104015802200842cf81a501e6129402b4011804200d40d2804b0b0a00442428015088e306c541822117350056010859f0096161400a8019002201dc207803500920694448825b150e139401b8a8b07be34bc339932b000615e427882ed14ba50e4072814d06ad028e01a8021009222445444011802a012c0108049034a091c242802f0faa0a8c0108247034a121401780350092004460080c51815005601a89f5004200d40258585002a028c00d80d380320422051c01900b2274c4f98221134501de01a807705de30a203bc0351825005601a8021002a27cc1238021002a06ea025c0a3006b00d40258021009206942cf8077048e034c24280f3005e136c448854d016619cc34480df07be087206fc2d314f1034e01a8021034a1214069854d005d034e069802100ee091c02585850b5216b42be80de81a7008401a8077048e012c0248821104621f43c784d9263e2b2a03bc0210b3e00d40258049034a01dc242802f1122153406980f309b602cc3448a7e81a71614069865081bf15ec2728acc81a72084411882d10fa1e3c3f084d9263e10d455640778042167c0d284a500ee03cc02b4077804200d406981a5090a00bc2a685ad09ca01dc20b40d3806a00842cf804b080e161402481a5104220b443e87e10e6e10d434784a501a6015e26d84d50166015c23480030372030410340b3898a4cac22c80b281a71364659407d89aa16fc24e846f0af209142798618806b00d403e8021034a12144d8802f0992115451f403581a6004c010909b00fa012ca1e8335088e006414d8719000204bc2be8035191e030ca2e40d385b201f40698021034a26a450d80df0da2208c47c834a81a70b6408d80130042167c02581a501a615ec184411b85b2004c010859f009606940698013023e00d465a40df890a2852069c68901e64cac27b94430167000c0dc407d8042091c010801505b22862025c021034a0b0c00c807d0042167c0598049015e0f7c2bd81a51122105c4118fe30e5e19cc99580030af213c416e8acf01e6132c262804b06a902ce010824700420124057801900fa0694242802f0b0615341208cba815f006467b407d815a01f401080130ae6006416b8b9480fb0b640264073820602b2015c01915a500860158aff00560084059811b01a601f42bd815f083e29540b78585080e037c22380a1051e02bc039920b26262ba2039c5850f1a21f439b868f00e502be05783231379037e015807d0166037a0b7c019138e2c3c98f878f10460a3c3108b2a82bf046c069802b02be05bc2238ae682df0b6409e415f80fa15ec08d80d3016600ac00c8a59149a26845248407062e05bc3398447005e4d94242413d93762244580411b816600ac009844700fa037e52a857b0b06046c23f40b380563f3c1698af280fb2d0c015c02100fa02cc01580df027a00bc2238019074a01cc6f0864b26c904f62bd813d019a179436889a2827b084400c8a8d112227e206fc21100322a2c61789f7263e22443c78343183900ae03e80b30b0e0084202881f0f3e221409e87370d1e00ac0178073874a480ca0581a900e6037a015c02100fa02cc09e881f0f3e22142c384050e6e1a5406792210c3a1c8c3cd8fe301a60684380815f0af647bc2f285170c1a1f44015864482bf01f4059881f1fbe20840af88530991057e03e8ad0827b207c7ef88210f361e3c00c813d088e00bc31284ed0af647bc0af85490c1504f640f8fdf1042006447c813d0af647bc2ef842a827b207c3cd878f003204f431240b380fa008435f8013088e05ec10880a3081230ac2bd83df019a02cc7f188f905161b44540417b8026111c03e858703420084202881f019e1e6c7ef879f1042221447c817b0e46488439b87030e021a540c0857b23de145c3e8802b0d124cac0db402b9fc61e3c1f28dcd1fe6495c61a802a830318c4009417b903e3f7c41088f90f36004c00c813d0d121b4412a413d8032333c07bc689265503362c381e480fb068c03e81030586028c4fa85e50af630aa059c3df0e46161c0d08821104621f407f81d51fc61cdc39a821d0e5a1c0c38086670dea0b3203ec1a300fa0b0a056c019148101f67e78013001201f40568a0118ca15ec10a40ad903e3f7c41088f90f363f8c009808d0bbe15ec1698bf0811b28fc511857b07be0a2a03ec013003229042ef857b19ed013600c8cba805702cc2f984a88043008459f802105ba)) (q (ReplayFast.packedGroup 6 0x8c02b858500b215ec2d4882307be3f8c39684470de61bd4410821d002200c40108aa3136201ac02840578046016c02c857b0b0a16a4410887d0062008473789a70bca015c525405b804600c401580730afa004400c8a43193217dc9e68125039a2d1a018c0110032168c0098015006215f46a088230f1e16040588071002a00c46a0882110fa016c7378823011a50dc4738c70811b00540188d41104221f40df805b806215f400a8d4110461e3c2c080b10026004400c85a300b601c681581e7254d016e01880151a8220b43f08019192e04ec65d4031802a160c010802b00620054010829b154900c62bd85a9104221f40de40238062008c038805a810b004422383e9086e3502038c3dd0afa004403880730b0a08742d4867310461e3c98f8581016240ac03ed30f13c501ce00c828f015a12dc2708ccc80e315f400880710b0a16a4411878f263e28fa038c3dd0afa0064521889101fa00bc0ae8151168d016e02c857b0062008c01585850b52208c7f1802113620f7c10e867310423f7c02d8a7706722b2c008872d0dea1bcc035d2cf0b0a16a44108fdf00420064101806b14a9016e00c80210022111c7088027040501660108ad0806f0fa40aa901c8047008c018c0110062161402c80370afa16a4411878f263e016c1fe88e70eee077409a836b06f21bfc347823d13a1016e2be85850b52208c3c7931f1fc6008439184790022286c04d821d1fe6111c37a805d039604f202cc031006e00546a0857d002201641fe88e70eee077409a82eb06d61bfc347823d1725016601b80310afa00546a08823105a1f847f180110b0a1c8c0108479197208747f986f500ba4f040e44037806216140108011009a0ff4568932f07361ddc09a82eb06d61bfc347823d14cd00c600c802b00b200dc223802f00624c5c22e816f168d00de00c803680b300ac00a8d411046004c0088019197633dc19f9021168a0bac1d98deb1729014600c8fdf0cbe2b2c53b8abf09720702026c021155d00de4488a40805700840154027834a104c13b83e920560f3c06180bd05fe02140478026806b00844d84031804200645598bcb261e004400c81cb1645008e00888b30025008602b802100b20384585801100b200d40188023004208fc02c40238af6008a01ac03103460b0c02c80e100422c2c010805901c204342e84031804201640708036804300440268035002201c4010805900a20ff42c2803106f615341cd8b4280a300640188b44809b4b3c01ac1a3090a0164010837b005e160c2a6804d07fa0e6c01a8cf0809b01640108019006a33d406282e517dd00d6177802080630164010846504350086008803100e2014401a804d00b200842bd805b002215343ea8417104a1e1c58a83eb235a113c80b90e701f20daca11819a80a300d402d8011006200cc03980df00a20b845704051885a016a01ac021009a01642bd80110062008e2f2807080430044018802100b2013401787d5192a016c0118011006200cc06f842d15ea0b84571402380b60164018804d034600d4008854d0faa024c2f2812b0f3a1e1c028802315923252038c02f0043068c010403180b208d40d18031058501ae2c285a9104221f47ef872303421024273856725ae40c40ea80cb024e18743338430806301ac008805900b601c41ef804d043a19cc22885850faa323c0188bba80d701c41ef804d0022016c10e867308a216142bd85a91042016403e85e500d600ba03ec01100e600c406f8b3e80e7037c579407180b2068c102804d00b2068c0388073191e1494161407383461214008805900b6037c038804d005e2cfc0498ac902561e742fc8b9080e301c40d18485009a016401787d5192901c60d184850022016402d80df09ca013401785d1168501ae2cb855d09ea000c238849d0a75016e02c81a300b601ac2a6803480d7016c0268cb9002200cc5e392cf12a615ec58f840901d6039c999405b80b2068c1028cb907be01342bd8585034600442d4821d104619cc7f1806b00e2121402d4071809a161465c805900220f7c10e86730af616a4035882110061f542f2807103464cac00180dd0b3e0734a448579094a0494274852308b6137407d8457099a03041058c6b18de05c45da407183322baa035c3f104ee4cda02dc16d1781013602c8161015e016c026806b0142068c1d2406b87be01642bd80190a9a105c4108823104a21f47f187870e5a1cbc339807100d601cc8d6844f192e03e41b593b480e7145400c814080d7105c41287870a9a006403593cd01024cac63d407180b2105c412878710423f7c2a680110032037c5a2812b246e014406492fb172901ae2a6812b00d6025202dc0af00b205840d1804d00b60f7c02c857b0032160c20b88231fc61cbc3398071006233ca038c011003211445f9406b861e05e202dc48501410166081803b140201c40d1801100b200bc010c6ad0041016602d810300b1016e081807d00ee01f4038807302060044051805b005e01ac0da808d09c212bc511408d8af6278c44e80aa80b7028c1ef807d00e6040c00880d309c201ac4f180df011a270c43980ff00b5034e051857b00fa01cc081801100d6278c44e80df015703ac4e140a3820628fa03ec011009201c6039810300e201f406980a3034e111c06a40a385de283203ec0111f9e01f4081807300e2) (ReplayFast.packedGroup 6 0x2cea046c00919dd021611986a52815010e3938729008501f61288ed280e71a24a1c4071a75240f4208805126e640f2035c009158d017600d802f00ba01ac0c281910316442c0d992f924920ecc87d92e304a6150a035c01b005e044c2ad8ce7032a06c405d80be80bb006c017811325f2156c13a8197028a0912012c0090049016e07180e701de3a6202cc0091985015e2ca813680374a7c881801a80a3002430a404d80122e2a019c0091911006e00d80270066012e008803b85ca00de0048be4806b1aac20d820f071a08f4a4282c50e2209f41a485748063002459c402d80120292015c00918b1009e004835880374a7c00d80238012398200dd29f0036004400483eb0a2a234c8b8861480430024589401ba53e002401291030eb500660048c22802b00246764013801233aa008ccaf001300440e5801300760054004801107da006c00c802b0042008c81088810bc5008e01880218026002401d8011004200ac00c857b003600541f693bf019a408455140198036004c01d801500460064013804b0057004c004803b00224b542d193ff038d009e009803b002a002400892d5277e009c22e8c70804f0bc41e681c68033004c01d801125aa00640b38b208033004c01d801125aa009c00d801500324efc64782ef0209009e0088013001209dc01d92d507da00642d187571bc2378c27e4023803600840118a5700260024008803b002a00849df86891c22071c55240238042295c00d8013001200ec00892d50042168c00a8019277e1d5c9ed8aa48037004c01d8015002200241f6801b0046408441180591a81008e00d801300760044004827725aa008400c8a59156604042fd86730a0a0bac535401b8056004c01d801125aa00645a3845d1979004e008802d259e015c0268585004e0c8c00d8035083e004c02880a1005a008c0088037095e2c0a01bc04d00ae009c989878f003600d420f801300a20d0c05040278036015c01b802700460a3c5d384550c41014602b804d0b0a00dc2be8027005a008c2f2854d261e016a01bc04d00ae006c2c280270026008c4ea83230ffe093c4fe4027806a004c0118447006e009c042805d0a960a3c4fe402780a200840118035005a004432184470026280c2f285250d122c340138c3c80a300dc01a801300460064502805d18d100de0108023006a00b40088643088e004c00c8a9b134a1794292868914922a3c013ce11004d00d6009802d004601442c28057006a00dc0358019004600445d2930f26260c8c967854d0f1a0484580406b88ba0b9402dc1f515d100de4fd82e513a9006e0118c648027008c00c8013002a006c01b83e900fa00dc0098057004600646348059010900de0098035805a1a2400880190b46164a016c02300d601c42c28037005a00d45d68323051e067201ac02d006e01ac01192a9175d00b6038803700d6016c0168447006a021201bc0710b0a016c016806b0af6008c0108011152a0ae44d284e5088e38242a6852514922a3c0d2803680e3016c016806b0046008400c8a9b18c628149548bb300bb111c2a6808480b70064011802d002a004c00d83e900fa00542c1802d0022004c1f4806b0af6008c01080191536318c81084e51ba100b6035857b0e42008c008802d00a2161404683e500e601c422380350b5208744118fe31fe617cc02e81cb027a0bbc58440518042006401180111536312c22e81cb161d00b60118c5f00a2023403583e5002a160c009857b0e42008c00884e505de34bc2d586730cee2084411882710fa1e3c7f187f71cde2a146e68ff300b603e405886f1020e4ddc2668c3f088211642a5802d00ba2d842118b00811b008c0108a9505de2a42028c02300320144631406b8046004402b857d00d601342c28c6109ca08845d88e0903962c3203ec807028d01ce2c282e504423112038cba505de2eb2035c02318c20bbc6244037806e10fc34782ed0b4a042c52f405b98620bbc61c40578042008c54b405185de312a026c0190046319a01ac54b0a9a15f42c28011051e288417784e5142624642d5402380461524008804d006a15f4028858500ae00bc276805b051e182c41185ab09c213946628343259e0bda02dc10f147d015e01085150a9a0d7451f81290991014601a801903fa1ba201ac02100ae00d4017404d809a008c01080110026005400d83e90b06152c997805100b2016c50f90211102208c73785ab09ca0a3c0018165165231e4344802680b7332c0d6878d10fa39bc4038c9480b300542a58019042501460108015265e160c0098019036e2b4c02885ab09ca4cac3448aca80a30fa4410887d1cde201c551404d804600642d18755009a01646f08051058600842a681eb0bcd014602882c280b3168c00c87550022004c2538023002a004c00d804d02c600542c1857d00460bbc27281d10b5640cc0d6404d804600840268057088e0164017404d8046013400c8021002200540db8ad305de07cc565935d05d6299a02bc54d136100d602b803480b3008c010804d00ee015e2a880d680a300642a68a408063008452a4023804600c402d858500a215f42d488230f1e4c7c02b8059010a01f202cc5850afa16a4410887d14224c3c737844713c9015e2c2857d0b52208c3c7931f104221f4010801900ae50dc473809b0772111a02bca1b14220db4473405180b6))) (q (q (ReplayFast.packedGroup 6 0x306028874b23060302043c039013e1584038808700a21d2c074c09505d200da043c5610072027c00d802d00e2201c26980e9015e02543a58141027e46bc043818d030e458431c871509de495410b82670a2103a601c8807076a0ecc04f80e9041e3ae4114818704c903a601c856100e2040c0608101013e1bfc3a5801528aa0062030c20f00c1021e74982a928a2033a00dc01b005d007e7ae801f1e8d0186749944d055100e62b0802701f6089c04386bf0012000ca0f838d031203a46808e9d00723aac0c88eb101e23a94030861b0ab6014408d8eb30bda004416c8840823713ec267944681e3156c03c403983123a740c78e9b005a058401c8eb102de3ab201cc0f1044e096412f8ea51d461dfc000860100723aca074c0fb010e00b4004941f031e0624113816101d203bc0ce811b04b2097c7848ef91ea23ca478e80f10efe000430080391ec5046e0b581950986046a0cec0ef010e06441548e931eba134400f82bf0db9064604382a90ab608b207dc56101d5021e2b080eb0ac2156c0048191031a3bd40c38f0501e21584016808702c200bc0cf80010a42067403c911b06ca3c9c79e805106760abc8c180fa833f089c1b38f33033e3ce41308f1b0072180479f419f82de3cd20cec56103220024799419b8396316c0e58c1303960b5c3f34103820616542b641038396040c038819980320b6400841038396051a060c09501820ba408141978ca633da0cac1951e9605b47aa419582e6007c7a2416b9dae05cc76d40eb809a0bac1708089002103367538f3702d63c12064c00f15ee1282062c0c5019a03ac064830314ed062e1f283e314ed061680287db09da057200fc495003d020e041801e8307138c00f4181891e007a0bdc48d003d05d62a7801e82e7122400f41718906007a0b7c481003d05b623e801e82cf11ec00f416588ee007a0b1c49b003d057e12380268173411405c403d890200f20aec57f0c1500f6117803c802f005c30b415580de0b2a040c081003d04d60d58134815f0ba417680ae82a30134170803681430fa40a880311ab61e440098015009a287c05041518d1204de0d284b90b3e193a099c07f009904c662e886e824f482c07e927a81cb00cc06983710055035e010863a819f12ec255801e816304dc02640ad89f2131202cc3850261015e2d784cb024e3e2a00fc01f193e015c1778cc480af02b455b80cf199a016402b8b29065e332a02bc01f193e02c400f8c9f015a2adc02b82d9182d015e02c8ccb0d12007c64f80cf199a106462785390efa015c51140ad815a331400f8c9f15b602c61728bd2815b01642c8801f193e000c22480b0803f016400f92991989007e66580cf199a000c02c80d7165206942ca87cd0b62007c439887d0396305c6ae852f005d007e02c80d7165216540678247156e16c49548bd30f9a0694001801f093e14ac056401f80b2035c59480cf199a091c55b85950b62495c339801f1fe61bc43e681a50006305c2978cc1015a357494b8d711102288c19e8c4e803f076400f40d7819e333478c8c1701ae287c7e78ab681af01642c8800317a64aa455b81a3090e46b2067c05922e601648ba8cc505de327a058c2e717a502b638c8001267e333204dc74b006e0fa43c8809505da0132044c03700e33f3c044809b00e20554018407180e2028616b801881134ea404d8071005a028400c8031019e022407240a1844e09dc0ed409ba13601c406b83e9100e01443a582ed012901c6099815100e202847e7809b015a02c4835815d0f3502c60588a1f01550576368801282ab004c00a8a1f00d5054609980b901ae1d2c0a6c09505ba0062099c573009903960198019006200ac09980e481af009406b92a70031035e9d58d5b01ae004c00a803120d610ec3e240d79f9e01aa052c3310d7e0aac23a82270cb6083c76d8ed10c3608247f588390a36447476790d11da9028e05280d707ae028a052c3d307ba0292080c0c905a604020a3c01905a600da0a2c4b900a1050e10783890826027c3c881d7076a4ac43a841418b9e176209fc19f0dcd04f601580d306fa0132032c2d300c904ee0ba8f0a826f00dc0f1802a826b00c4123806a825f3bd47538f99279104a62c890c503f6136a093caf722364312092c591220e425c262800304e502ce2c8910721c62d5405981218b9651aa06dc0db021307a4068c3c9076e014c33982a126c9030616e82d30181019616b80ae8077048406940098242034c0168027007601940088009006a008a01dc03b00cb00b4084403b8242034c008802d002a002401d810f06d60b6400c8065295200c2032c413041e04fc6f583ff077a0c0406892cd06920192090c01106f6047e016802a820f041c084842082371b7486f86e2801300243084119801226fa089c0090401043e0048758821b0024514410b8012303a084c009275d041e0049396820b00244ef410380122e72080c00915f903fe0048c2481f7002460340eb80122f62072c00919a5038e0048cd481c300245d540df8012314a06bc009188503560048a3481a7002451940cd80122ee2065c00917cd03260048af0818b00245e140c180122f8a05fc009139502f60048b64816300245ac40af80122d42056c00915bd02ae0048b8c814b002455540a380122a4a050c009171d026e0048a64812b0024672408f8012) (ReplayFast.packedGroup 6 0xbc09c812b21ce46b407c811d02ee149c2028018801b003402740178036001c1f59171034601442cb801708e2154a00bc3eb21ce14ea006c0d30016006c016800707d645c400680e500a200ac276801b000e0fac8b880510b2e40a449684bd08e2005c042826d00de0aa200bc007235a03e400d83eb22e201442388597000a15242ac817f0f061f1c00b86ff068200ca00bc1550a8e48ec154400d800e006c0248019085a0b5c026400b826a001a004c00d001600fc02a4007800e3f3c0254007802e0aa400b805d005a002400d80d300420224003839f004a048c00e8399215a1ab4a5388ec802f017401680090036034c0108089000e0e7c0128123003a005c1cc806b10de009c85686ad294e031c01b80b50149009e00d805d01a600840448007005a0e7c0048025002e21bc76580f72185009601280811d36433477280e71df1009632d8ef901de3a6c04580ed01ce3b34772863d21da1a248d2400980ba00b4003839f01a60224004802501223be40778e9a804b0174069802d000e0e7c00480290016089c04480811d360974131940d008a3bcc77e8ecd1dee17c48169238801301040238e92800f0174069808900123bd40038047008201f2003c05d005a008400480d301123bd400b91091e0a00940e78007005d009604088d08043002400d801100ba00b41cc84b901ae1aa49b7805d005a006c00884b910aa17541cc800901ae16840d2814f0b421d7200dc02700ca034c013801b0226025401282e90135006e00d809500a20ba416e80370172006200dc01b004a19041a8401b822600940b0802d012a022400d808103063ab40988ef8803713b42ac824c800f04ac01840058496001c00d800500fe0134216824b048e001c00d803b01de0564086802114d203a2010c71900423c4a01dc03b0496001c00d8247007a0e24086815901de3c2201ec03b04964a24003801b000a020403d8247007a196c02d809901c9016e137805b00fa170414e91a521d900f612583eb0296009201dc24b000e006c0998004800f440c003803b0ab2020201dc24b01a5001e1f5800700be00ec0388389007a054c03a4071807601fc125804c8077001c125807b00763f3c082842d05c202fa02fc07b0551001e12381a30b2e46b4881800709ae11c4237853b20a613b424e805f0a821c9c38b400789da40a405d91ad07d6405c0038597034636043018578807b01ec0668169027500ee00d838b06b5008e2c6830c802300440118c8b029a004401185a101ba5112011c01110ee008c008803b186e036408882450c3d008e008815f007500460898137005a0044123806b0ce6008c04f943d027a02c40388013015200f405f40a98afe0f74195922f0f260eb401b87bd016a0a4204fc011048e01ac05081e70049008e011803700220e240f3809e80470b4c00881430031004600880230152323408740a9815e058400480a9011200b41cf8133025d02bea1e80d2815b126477340a9848e066a044c08900d5028e0518f46814f14b489340a39d5a05b47a840979d5205c47a24069825a01a200fc08d003e3aa40bd8eb0803f058c7a58181003d023e0b98eac811b007c7564043808602347a581651ea902360bd816f1e8900ee02e8199039600b401d80310bba028c0358011200a1f6c04686d101a9023680287db0f1e0234705832b01bd02360478e0b01c5022607e811e80d305d4040817c809f0dcc24240439ea23d1c0b38f5c807b0b84082400581a640ec3a68a410e9e00143e6824b147e26c419789c2800b034c1258591212e001401e81cb0192132c2638e3d024243cc27c804309b6036c2bc403d800a28e44fa82d513c50016034808922e6425c001808d2076000c00283cb07d245cc70885c7053e11a406180a90986438c027918123da087c0538e1d1ce2397433c8e85007a3922044c40d04ee01a404485c680d316440348159081e19c2034c59100d2092c8838097212e164405684cb098e19cc029c05304e502b693c840b01920fa43c884270cc60d140568273241a0342056c4c5019e0a5c8d383ce812f102c81d8591212e45cc0d291510292072c05b8d1104e602b426380c30c9602ca034c069012e042468880f502b6055c20590dd016e12c401f84c6812f01a404b80aba81a34ca046c59109ae04a425184c481131ae482e90e2810f0a1415e4071817a0b840704035806a0174032c09505d2022201ac0eb00ba01c401b805d006a01940098019081a0e5445d806b00e2062c04380b525a202343c6874b0c6a0a1c00a82fb0065023602e839500ca00d40098019081a10a41da808725a21e347ef808d0b9a00bc9928032811b1e347ef878f00ba042c00a808d0ace1bfc59e8118806b0194043805d003203ac5648035002902362c688810f361ce408b84e6810f040c018406585a6022402ec199004e0024016805d0072040c0328013010e106c055801105ca0bac062808d009a38d42b784ef0e361e02055c01309da0044046c02d0146041c3ed815d00d5021e0048051002201ac0c2803080cb00240758035071a525201cc5630071018606582d305c203fc047808d159202aa01cc55b0ac200e4038806107160e5402880af00ca104404a80190e9645c43a086ab076a0b248a382c480c3021c01c809f0036158403881030182201c20583b306c20d8c0c3806101d5)) (q (ReplayFast.packedGroup 5 0xec00440018036008c00080110029001600d8023002a000c006801b09f200aa000c001006226c47e780768003000401a80048023006c01280090006020400680111a0209ca006c025001200c402280268013006c6df8552800b006c011801b000a000400e8031000600245208cf7010215fc02c8c6706f6049c2a480148013000400e80310012016416c800d0efa27d43448073295200cc4e1400d803a2ff4a54868900e600cc585400980120ff400e8001002e00c451f889518ca0e1416c803e8013000400e857f0d1201cc0198b4305b252a46154005800a0b94000803117e2278c3be8baf00120b645d04009803a089413f400585ca2fca000c01b0046005c0188a0f003600540008081000600943448037098a34040088dbe8003002400b8013005e00a438c800d0002064c00286730ffe2eea004c41f002e00c4507801b0062008c9448025010208dc1cc8f331d4e0024156400d8e32003400040178036010400c8016808301040148cbb0536004c01740418026006c0178031066200a408a8375032e34ac3ee8787004601a201fcc951856070c632401d803a002a015c1a30af10096012845b0062006c26b806701564332012c45b0056116c012401f8056010a003c03f000e007a018c03900150096012803100823d740479040807f00fc051402b805602b40184041808205c40b18f54808b01b4a0684c6806700cc265403b85f201e496d9424803b00e400e8045003a00e404e803b1d52011c3318eb102f60232023c039003a027401d80279a023aa401c8021003a3ab401f817b1d6208b401380a701e500ee00e800309f200e404e80451a0200ea022c0810106273a020ceb102de3aaa01fc03f012d00360068cde807f06040b28eaa807b32ec0498b1e800f18b4003400f801e4282002c057000900ee6888004806f0494002403588c60012019c22b000900c68718004805b4a64002402ba0760012014d1750009009e7c58004804b43140024023a20e0012010c557000900762af80048037164400240198e9e001200bc5b3000900562d880048027163c0024011800a1644036806304e5003667b87051929002e84b8004800f126432e40058036001c0058011000a356c0a24005800a01ac00d800b0022004c2bf8721005a001c01a80d3023e051c072846b002a00cc01b8d9508060bd4043400b806a0014069806b0036001c00580a10019002e0a8800501a6047c005806b0036001c00680a100c200c41958143002a1e34a138018801b001408f800b00d6004c00a8031004600ca005c01b1916001a002c0072206034c016801b000e0fac8b880050016005c216813d001a) (q (ReplayFast.packedGroup 2 0x1601c80448003006c0048001004602040024001805a00040188a18801300040168031143200040168aaf005a000465c801b002a006c2a4857f002e0004016802918e2008c0108081005e0024623812701fa50dc3c2879b02f20c8401e40098036008c006801b05f200741c28023002a008401285070762) (ReplayFast.packedGroup 1 0x6c0118001001600e4009802f000600dc0d28dc3030628e459f8081025634040078d8e8007006c33980030016014c0058007000a007a003c001000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31370 : (runProg 6 (evenMask 217) (s31370,get4 s31370 0) p31370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h80 h88 h102 h103 h104 h106 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s31370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z4988 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z6398 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3882,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1091,Z5105,Z1091,Z1091⟩,⟨Z1824,(R (R Z5695 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2764,Z6656,Z2764,Z2764⟩⟩,⟨⟨(R Z483 u42 42),Z4326,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1293 93),Z5236,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2171 106),(R (R Z5970 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3011,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z593,(R (R Z4699 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1437 u60 60),Z5404,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2382,(R Z6202 u104 104),Z2382,Z2382⟩,⟨Z3430,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5017,Z985,Z985⟩,⟨(R (R Z1629 u16 16) u64 64),Z5577,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6496,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R (R Z4111 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1143 u88 88),Z5133,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1844,(R Z5715 u126 126),Z1844,Z1844⟩,⟨(R u103 Z2816 103),Z6770,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4416 u126 126),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1351,(R Z5266 u126 126),Z1351,Z1351⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7406 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4904,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),Z6276,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3467,(R Z7741 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),(R (R Z5055 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2644,Z6546,Z2644,Z2644⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4179 u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1194,(R Z5181 u126 126),Z1194,Z1194⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5776 u60 60) u124 124),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2841,Z6841,Z2841,Z2841⟩⟩,⟨⟨Z545,(R (R Z4503 u60 60) u124 124),Z545,Z545⟩,⟨Z1383,(R Z5308 u126 126),Z1383,Z1383⟩,⟨Z2238,Z6076,Z2238,Z2238⟩,⟨Z3259,(R (R Z7442 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z748 u16 16),Z4933,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3559,(R (R Z7802 u64 64) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z5078,Z1031,Z1031⟩,⟨(R Z1788 u39 39),(R Z5648 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2678 u124 124),(R Z6602 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4243 u60 60) u124 124),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5205 u60 60) u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2048 8),(R (R Z5861 u60 60) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6944 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z4552,Z565,Z565⟩,⟨Z1408,Z5341,Z1408,Z1408⟩,⟨(R u106 Z2281 106),(R Z6140 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3325,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z883,Z4962,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5498,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z4992,Z958,Z958⟩,⟨(R u29 Z1569 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,(R (R Z3963 u60 60) u124 124),Z176,Z176⟩,⟨Z1105,(R (R Z5112 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1828,(R (R Z5699 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u102 Z2776 102),Z6680,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z491,Z4331,Z491,Z491⟩,⟨Z1317,Z5243,Z1317,Z1317⟩,⟨(R u106 Z2182 106),Z5978,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3037,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z601,(R (R Z4712 u60 60) u124 124),Z601,Z601⟩,⟨Z1444,Z5408,Z1444,Z1444⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3437,Z7522,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u24 Z990 24),Z5042,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1654 u88 88),(R (R Z5581 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),Z6508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4116 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1852,(R Z5741 u126 126),Z1852,Z1852⟩,⟨(R u103 Z2821 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z518,Z4446,Z518,Z518⟩,⟨Z1356,(R (R Z5274 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2217,Z6036,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4910,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z5437,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3493,Z7749,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1006 24),Z5060,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1736 u42 42),(R Z5606 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2651,Z6564,Z2651,Z2651⟩⟩,⟨⟨Z300,(R Z4184 u126 126),Z300,Z300⟩,⟨(R Z1198 u88 88),Z5186,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5785,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u24 Z2847 24),(R Z6857 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z550,Z4515,Z550,Z550⟩,⟨Z1391,Z5313,Z1391,Z1391⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨Z3298,(R (R Z7446 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨(R Z773 u80 80),Z4946,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5462 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R Z5086 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1797 103),(R Z5652 u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2688 49),(R Z6614 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4251,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5209,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,(R Z4583 u126 126),Z573,Z573⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6152,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R (R Z7468 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z907,Z4966,Z907,Z907⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6360,Z2522,Z2522⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z5000 u126 126),Z968,Z968⟩,⟨(R u93 Z1583 93),Z5538,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2558 113),Z6424,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z183,Z4074,Z183,Z183⟩,⟨Z1120,Z5116,Z1120,Z1120⟩,⟨Z1832,(R Z5703 u126 126),Z1832,Z1832⟩,⟨Z2789,(R Z6712 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z497,(R (R Z4359 u60 60) u124 124),Z497,Z497⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R (R u106 Z2187 106) u110 110),Z5992,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3043,Z7323,Z3043,Z3043⟩⟩,⟨⟨Z611,(R (R (R Z4722 u60 60) u124 124) u126 126),Z611,Z611⟩,⟨Z1451,(R (R Z5412 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3454,Z7590,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z994 24),Z5046,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5587,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4124,Z247,Z247⟩,⟨(R u24 Z1158 24),(R Z5146 u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1859,Z5746,Z1859,Z1859⟩,⟨Z2828,(R (R Z6787 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z530,(R (R Z4459 u60 60) u124 124),Z530,Z530⟩,⟨Z1360,(R (R Z5300 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨Z3211,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4918 u60 60) u124 124),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1484 93),(R Z5441 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z6305 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3500,(R Z7770 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨(R u102 Z1751 102),(R Z5615 u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2660,Z6576,Z2660,Z2660⟩⟩,⟨⟨Z340,Z4196,Z340,Z340⟩,⟨(R u24 Z1203 24),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2022 103),Z5853,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u24 Z2856 24),(R (R Z6933 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z557,Z4539,Z557,Z557⟩,⟨Z1395,Z5322,Z1395,Z1395⟩,⟨Z2260,(R (R Z6112 u16 16) u80 80),Z2260,Z2260⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4950 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5469,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,Z5090,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R (R Z5660 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2731 u101 101),(R Z6624 u104 104),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4302 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1223 24),Z5217,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2946,(R (R Z7173 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z580,(R (R Z4682 u60 60) u124 124),Z580,Z580⟩,⟨Z1416,Z5368,Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z922,Z4974,Z922,Z922⟩,⟨(R u93 Z1534 93),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6376,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R (R Z5009 u60 60) u124 124),Z980,Z980⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4105,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1138,(R Z5125 u126 126),Z1138,Z1138⟩,⟨Z1836,(R Z5707 u126 126),Z1836,Z1836⟩,⟨(R Z2810 u39 39),Z6737,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z501 106),Z4380,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨Z2197,Z6004,Z2197,Z2197⟩,⟨(R Z3048 u124 124),(R (R Z7398 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z615,(R (R Z4727 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1462 u124 124),Z5421,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2420 109),Z6260,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R Z7732 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R (R Z5051 u60 60) u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5594,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6538 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨Z1190,Z5156,Z1190,Z1190⟩,⟨(R Z1866 u104 104),(R (R (R Z5750 u60 60) u124 124) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2832 103),Z6809,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z541,Z4471,Z541,Z541⟩,⟨Z1376,(R (R Z5304 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2230,Z6064,Z2230,Z2230⟩,⟨Z3237,(R (R Z7438 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z724,Z4924,Z724,Z724⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R Z7798 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z5072,Z1024,Z1024⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5644 u60 60) u124 124),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2667,Z6588,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z344 103),Z4229,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5194,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z5857 u60 60) u124 124),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2871,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z561,(R (R Z4544 u60 60) u124 124),Z561,Z561⟩,⟨Z1403,Z5335,Z1403,Z1403⟩,⟨(R u106 Z2270 106),Z6130,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3315 u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4955,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5494,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z5100 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z5669 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5224,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2164 106),Z5956,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2982 106),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4688 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1424,Z5378,Z1424,Z1424⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6184,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3413,(R (R Z7481 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z927,Z4978,Z927,Z927⟩,⟨(R u29 Z1555 29),Z5515,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z4989 u126 126),Z936,Z936⟩,⟨(R u29 Z1566 29),Z5522,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6408,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3883,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1095,Z5109,Z1095,Z1095⟩,⟨Z1825,(R Z5696 u126 126),Z1825,Z1825⟩,⟨(R u102 Z2770 102),Z6660,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z486,Z4327,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5237,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2176 106),(R (R Z5972 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3016,(R Z7240 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z594,(R (R Z4700 u60 60) u124 124),Z594,Z594⟩,⟨Z1440,(R (R Z5405 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3432,Z7490,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R (R Z5018 u60 60) u124 124),Z986,Z986⟩,⟨Z1639,(R (R Z5578 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4112 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1846,Z5716,Z1846,Z1846⟩,⟨Z2817,(R (R Z6779 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z506,Z4420,Z506,Z506⟩,⟨Z1353,Z5267,Z1353,Z1353⟩,⟨Z2211,Z6024,Z2211,Z2211⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4907,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),(R Z5429 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,Z6280,Z2435,Z2435⟩,⟨Z3488,(R Z7742 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R Z5056 u126 126),Z1003,Z1003⟩,⟨(R (R Z1733 u38 38) u42 42),Z5603,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2647,Z6552,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4180 u60 60) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1195 u88 88),Z5182,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5780 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2843,(R Z6848 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z546,(R (R Z4504 u60 60) u124 124),Z546,Z546⟩,⟨Z1388,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1388,Z1388⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨Z3260,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z768,(R (R Z4934 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R (R Z7807 u64 64) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3849,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z5082,Z1035,Z1035⟩,⟨Z1789,Z5649,Z1789,Z1789⟩,⟨(R Z2679 u124 124),(R Z6604 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4244 u60 60) u124 124),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1214 24),(R Z5206 u126 126),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u8 Z2049 8),(R Z5862 u126 126),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6956,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨Z1409,Z5342,Z1409,Z1409⟩,⟨(R u106 Z2283 106),Z6144,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3327,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z894,(R (R Z4963 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1509 29),Z5499,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4997,Z959,Z959⟩,⟨(R u93 Z1580 93),(R Z5530 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z177,Z4055,Z177,Z177⟩,⟨(R u24 Z1107 24),(R Z5113 u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1829,(R Z5700 u126 126),Z1829,Z1829⟩,⟨(R u102 Z2779 102),Z6696,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u106 Z492 106),Z4354,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1321,(R (R Z5244 u60 60) u124 124),Z1321,Z1321⟩,⟨(R (R u106 Z2183 106) u110 110),Z5980,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3038,(R (R Z7300 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z605,(R Z4714 u126 126),Z605,Z605⟩,⟨Z1445,(R (R Z5409 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3439,Z7524,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,Z5043,Z991,Z991⟩,⟨(R Z1655 u80 80),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z6512,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z1853,Z5742,Z1853,Z1853⟩,⟨Z2822,(R (R Z6784 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z519,Z4450,Z519,Z519⟩,⟨Z1357,Z5276,Z1357,Z1357⟩,⟨Z2219,(R (R Z6042 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z3179 u64 64),(R (R Z7416 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,Z4911,Z671,Z671⟩,⟨(R u29 Z1476 29),Z5438,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3495,Z7750,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1007 24),Z5061,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5607,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2652 u60 60),(R Z6570 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z4188,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1199 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨(R u24 Z2850 24),(R (R Z6886 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z551,Z4531,Z551,Z551⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨Z3299,(R (R Z7447 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨(R Z774 u80 80),Z4947,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z5087,Z1039,Z1039⟩,⟨(R u103 Z1798 103),Z5653,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R Z6616 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4252,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5211,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2107 u42 42),(R (R (R Z5866 u60 60) u124 124) u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2933 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z574,(R Z4584 u126 126),Z574,Z574⟩,⟨Z1413,Z5357,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6156,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R (R Z7469 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z908,Z4967,Z908,Z908⟩,⟨(R u93 Z1529 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5002,Z969,Z969⟩,⟨(R u93 Z1590 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨Z187,Z4075,Z187,Z187⟩,⟨Z1127,Z5122,Z1127,Z1127⟩,⟨Z1833,Z5704,Z1833,Z1833⟩,⟨Z2796,(R (R Z6716 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4360 u60 60) u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨(R (R u106 Z2188 106) u110 110),Z5996,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3044,(R Z7375 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1453,Z1453⟩,⟨(R u109 Z2411 109),Z6244,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R Z7605 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z995 24),(R (R Z5048 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4132,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1161,Z5147,Z1161,Z1161⟩,⟨Z1860,(R (R Z5747 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u103 Z2829 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z531,(R Z4462 u126 126),Z531,Z531⟩,⟨Z1368,(R Z5301 u126 126),Z1368,Z1368⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨(R Z3232 u64 64),(R (R Z7435 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z4919 u126 126),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1485 93),Z5442,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z6306 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3501,(R (R Z7775 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨(R u106 Z1752 106),Z5638,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z6578,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z341 103),Z4200,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5191 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2023 103),(R (R Z5854 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u24 Z2859 24),(R (R Z6935 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z558,(R (R Z4541 u60 60) u124 124),Z558,Z558⟩,⟨Z1396,(R (R Z5324 u60 60) u124 124),Z1396,Z1396⟩,⟨(R (R Z2263 u42 42) u60 60),Z6114,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7454 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4952,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5091,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R Z5661 u126 126),Z1815,Z1815⟩,⟨Z2734,(R (R Z6628 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4303 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5219 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R (R Z7188 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z581,(R (R Z4683 u60 60) u124 124),Z581,Z581⟩,⟨Z1418,(R (R Z5370 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R (R Z7477 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z923,Z4975,Z923,Z923⟩,⟨(R Z1552 u126 126),(R (R Z5507 u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z5010 u126 126),Z981,Z981⟩,⟨(R u93 Z1594 93),Z5573,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,Z4106,Z191,Z191⟩,⟨Z1139,Z5126,Z1139,Z1139⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R Z2811 u39 39),(R (R Z6749 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z502,(R (R Z4410 u60 60) u124 124),Z502,Z502⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R (R Z7400 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4728 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1463 u124 124),Z5425,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2421 109),(R Z6262 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3462,(R Z7733 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R Z5052 u126 126),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5595 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6540 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4176,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1191,Z5178,Z1191,Z1191⟩,⟨(R Z1867 u104 104),(R (R Z5751 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6831 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z542,Z4476,Z542,Z542⟩,⟨Z1380,(R Z5305 u126 126),Z1380,Z1380⟩,⟨Z2235,(R Z6070 u104 104),Z2235,Z2235⟩,⟨Z3242,(R (R Z7439 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R Z745 u16 16),Z4926,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3525,(R Z7799 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z1765,(R Z5645 u126 126),Z1765,Z1765⟩,⟨Z2673,Z6592,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z345 103),Z4231,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1210 24),Z5197,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z5858 u126 126),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2877,(R (R Z6940 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z562,(R Z4547 u126 126),Z562,Z562⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨(R u106 Z2272 106),Z6132,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5495,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u93 Z1077 93),Z5102,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨Z2752,Z6640,Z2752,Z2752⟩⟩,⟨⟨Z465,Z4318,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2165 106),Z5960,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2992 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z588 u16 16),Z4691,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,(R (R Z5379 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z6192,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,(R (R Z7484 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z930,Z4980,Z930,Z930⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6388,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,Z4990,Z941,Z941⟩,⟨(R u29 Z1567 29),Z5526,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z3885,Z165,Z165⟩,⟨(R u24 Z1096 24),Z5110,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1826,Z5697,Z1826,Z1826⟩,⟨(R u102 Z2772 102),Z6668,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z488,Z4328,Z488,Z488⟩,⟨Z1304,Z5241,Z1304,Z1304⟩,⟨(R u106 Z2177 106),Z5974,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,(R (R Z7296 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R Z4710 u60 60) u124 124),Z599,Z599⟩,⟨Z1441,(R Z5406 u126 126),Z1441,Z1441⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3433,Z7495,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R Z5019 u126 126),Z988,Z988⟩,⟨Z1645,(R Z5579 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2590 49),(R Z6502 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4114 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),(R Z5136 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1847,Z5739,Z1847,Z1847⟩,⟨(R u103 Z2819 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨Z1354,Z5271,Z1354,Z1354⟩,⟨Z2212,(R Z6026 u64 64),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4908,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1472 29),Z5432,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2456 u64 64),Z6284,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3489,(R (R Z7747 u64 64) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z5058,Z1004,Z1004⟩,⟨(R (R Z1734 u38 38) u42 42),Z5604,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2649 u60 60),Z6556,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4182 u126 126),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1196 u88 88),Z5183,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R Z5783 u60 60) u124 124),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨(R u24 Z2844 24),Z6849,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z547,(R Z4506 u126 126),Z547,Z547⟩,⟨Z1389,(R (R Z5311 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,⟨Z3261,(R (R Z7444 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z771 u80 80),(R Z4935 u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),Z5460,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2500 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1036 u88 88),Z5083,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),(R (R (R Z5650 u60 60) u124 124) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2680 u124 124),(R Z6608 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4247 u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5207,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2050 8),(R (R Z5863 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u49 Z2895 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,(R (R Z4579 u60 60) u124 124),Z568,Z568⟩,⟨Z1410,Z5347,Z1410,Z1410⟩,⟨(R Z2293 u124 124),Z6146,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z905,(R Z4964 u126 126),Z905,Z905⟩,⟨(R u29 Z1510 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z4998,Z960,Z960⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R Z6418 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z181,Z4062,Z181,Z181⟩,⟨(R u24 Z1108 24),Z5114,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1830,Z5701,Z1830,Z1830⟩,⟨(R Z2782 u126 126),(R Z6700 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4357 u60 60) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,(R Z5245 u126 126),Z1322,Z1322⟩,⟨(R (R u106 Z2184 106) u110 110),Z5988,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3041,(R (R Z7305 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z606,(R Z4715 u126 126),Z606,Z606⟩,⟨Z1447,(R Z5410 u126 126),Z1447,Z1447⟩,⟨(R u45 Z2398 45),(R (R Z6233 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3451,Z7532,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R Z5044 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5585 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1154 24),Z5144,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1854,Z5743,Z1854,Z1854⟩,⟨(R u103 Z2823 103),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z522,Z4452,Z522,Z522⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2220,(R (R Z6044 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z3181 u64 64),(R (R Z7417 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4915,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5439,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3496,(R Z7753 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1008 24),Z5062,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5613,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2653 u60 60),(R Z6572 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z305 8),Z4194,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1200,(R Z5188 u126 126),Z1200,Z1200⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z5787 u60 60) u124 124),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2852,(R (R Z6902 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z555,Z4534,Z555,Z555⟩,⟨Z1393,Z5317,Z1393,Z1393⟩,⟨Z2249,Z6108,Z2249,Z2249⟩,⟨Z3300,(R (R Z7451 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z776,Z4948,Z776,Z776⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z5088,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u113 Z2714 113),(R Z6620 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4254,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5212,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5867 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z575,Z4588,Z575,Z575⟩,⟨Z1414,Z5358,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,(R (R Z7470 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z920,Z4968,Z920,Z920⟩,⟨(R u93 Z1531 93),(R Z5504 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z5006,Z970,Z970⟩,⟨(R u93 Z1591 93),(R Z5540 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z188 u72 72),Z4078,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1128,Z5123,Z1128,Z1128⟩,⟨Z1834,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1834,Z1834⟩,⟨Z2802,Z6729,Z2802,Z2802⟩⟩,⟨⟨Z499,(R Z4364 u126 126),Z499,Z499⟩,⟨Z1335,(R (R Z5255 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2189,(R Z5998 u104 104),Z2189,Z2189⟩,⟨(R Z3046 u124 124),(R (R Z7376 u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(R (R Z5416 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u109 Z2412 109),Z6252,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,Z7690,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z996 24),(R Z5049 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4136,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1186,Z5153,Z1186,Z1186⟩,⟨Z1864,(R Z5748 u126 126),Z1864,Z1864⟩,⟨(R u103 Z2830 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z536,(R Z4463 u126 126),Z536,Z536⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨Z2225,Z6052,Z2225,Z2225⟩,⟨(R Z3234 u64 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4920,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R Z6308 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3503,(R Z7781 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,(R (R Z5070 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u106 Z1753 106),Z5639,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,Z6580,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z342 103),Z4211,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1205 24),(R Z5192 u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z5855 u126 126),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2867,(R (R Z6936 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z559,(R (R Z4542 u60 60) u124 124),Z559,Z559⟩,⟨Z1400,Z5329,Z1400,Z1400⟩,⟨(R (R Z2266 u42 42) u60 60),Z6120,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7455 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4953,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5471 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5096,Z1065,Z1065⟩,⟨Z1818,Z5662,Z1818,Z1818⟩,⟨Z2743,Z6630,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4304 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),(R Z5220 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z5871 u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R (R Z7191 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z585,(R (R Z4684 u60 60) u124 124),Z585,Z585⟩,⟨Z1419,Z5376,Z1419,Z1419⟩,⟨(R u109 Z2323 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z924,(R (R Z4976 u60 60) u124 124),Z924,Z924⟩,⟨Z1553,(R Z5508 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6380,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5011,Z983,Z983⟩,⟨(R u93 Z1595 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4109 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1140,Z5127,Z1140,Z1140⟩,⟨Z1838,Z5713,Z1838,Z1838⟩,⟨(R Z2812 u39 39),(R (R Z6764 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4411 u60 60) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1348,Z5264,Z1348,Z1348⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨(R Z3050 u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4731 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1464 u124 124),Z5426,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6268,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3463,Z7734,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),Z5053,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5596 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z6542,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4177 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1192,Z5179,Z1192,Z1192⟩,⟨(R Z1869 u104 104),(R Z5752 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2835,Z6839,Z2835,Z2835⟩⟩,⟨⟨Z543,Z4498,Z543,Z543⟩,⟨Z1381,Z5306,Z1381,Z1381⟩,⟨Z2236,(R Z6072 u104 104),Z2236,Z2236⟩,⟨Z3244,(R (R Z7440 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z746 u16 16),Z4927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5452 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3531,(R Z7800 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5074,Z1029,Z1029⟩,⟨(R Z1786 u39 39),Z5646,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2675 u124 124),Z6596,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4238,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5202,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5859,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6941 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z563,(R Z4548 u126 126),Z563,Z563⟩,⟨Z1406,(R (R Z5337 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2277,Z6134,Z2277,Z2277⟩,⟨Z3318,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3880,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5693,Z1822,Z1822⟩,⟨(R Z2757 u38 38),Z6644,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z471,Z4322,Z471,Z471⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2166 106),Z5964,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7196 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4692,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,(R Z5380 u126 126),Z1427,Z1427⟩,⟨(R u45 Z2333 45),Z6196,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R (R Z7486 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z932,Z4981,Z932,Z932⟩,⟨(R u29 Z1557 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z957,Z4991,Z957,Z957⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R u24 Z1099 24),Z5111,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1827,Z5698,Z1827,Z1827⟩,⟨Z2773,Z6676,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z489 106),Z4330,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R u106 Z2178 106),Z5976,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3023 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z600,(R (R Z4711 u60 60) u124 124),Z600,Z600⟩,⟨Z1442,Z5407,Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z6220,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,Z7516,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5020,Z989,Z989⟩,⟨(R (R Z1653 u80 80) u88 88),Z5580,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z6504 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4115 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1146,Z5137,Z1146,Z1146⟩,⟨Z1848,(R (R Z5740 u60 60) u124 124),Z1848,Z1848⟩,⟨Z2820,(R (R Z6782 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z513,Z4426,Z513,Z513⟩,⟨Z1355,Z5273,Z1355,Z1355⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4909,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),Z5433,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6288,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,Z7748,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z5059,Z1005,Z1005⟩,⟨(R Z1735 u38 38),(R (R Z5605 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2650 u60 60),Z6560,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4183 u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1197 u88 88),(R (R Z5184 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R Z5784 u126 126),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2846,(R Z6856 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z548,(R Z4507 u126 126),Z548,Z548⟩,⟨Z1390,(R Z5312 u126 126),Z1390,Z1390⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨Z3263,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z772 u80 80),Z4936,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2502 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1796 103),(R (R Z5651 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R Z6612 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4248 u126 126),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 Z1216 24),Z5208,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z5864 u126 126),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u113 Z2921 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z569,(R (R Z4580 u60 60) u124 124),Z569,Z569⟩,⟨Z1411,(R (R Z5349 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6148,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z906,Z4965,Z906,Z906⟩,⟨(R u93 Z1527 93),(R Z5501 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R Z4999 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),(R Z6420 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,⟨(R u24 Z1111 24),Z5115,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1831,(R (R Z5702 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨Z496,(R (R Z4358 u60 60) u124 124),Z496,Z496⟩,⟨Z1323,Z5246,Z1323,Z1323⟩,⟨(R (R u106 Z2185 106) u110 110),Z5990,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3042,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z607,(R Z4716 u126 126),Z607,Z607⟩,⟨Z1450,Z5411,Z1450,Z1450⟩,⟨(R u109 Z2409 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3452,Z7582,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R Z5045 u126 126),Z993,Z993⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5586 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6520,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4123,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u24 Z1155 24),(R (R Z5145 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1858,(R (R Z5744 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u103 Z2827 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,(R (R Z4458 u60 60) u124 124),Z524,Z524⟩,⟨Z1359,Z5299,Z1359,Z1359⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨(R Z3182 u64 64),(R (R Z7421 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4916,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6300 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3498,(R Z7769 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5067,Z1009,Z1009⟩,⟨(R u102 Z1750 102),(R (R Z5614 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2654 u60 60),Z6574,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z4195,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 Z1202 24),Z5189,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2021 103),(R Z5788 u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u24 Z2853 24),(R (R Z6932 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z556,Z4536,Z556,Z556⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨Z2251,(R (R Z6110 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3310,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z830,(R (R Z4949 u60 60) u124 124),Z830,Z830⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),Z5089,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1808 103),Z5659,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R Z6622 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4298,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5216,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5868 u126 126),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2942,(R Z7120 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨Z1415,(R (R Z5360 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z6164,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R (R Z7472 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z921,Z4973,Z921,Z921⟩,⟨(R u93 Z1532 93),Z5505,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5008,Z979,Z979⟩,⟨(R u93 Z1592 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6432,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4079,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1131,(R (R Z5124 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1835,(R (R Z5706 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2805,(R (R Z6733 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u106 Z500 106),Z4368,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1342,Z5258,Z1342,Z1342⟩,⟨Z2192,(R Z6000 u104 104),Z2192,Z2192⟩,⟨(R Z3047 u124 124),(R Z7382 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4726 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1461 u124 124),Z5420,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6256,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3458,(R Z7705 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,Z5050,Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z6536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4143,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1187,(R (R Z5154 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z1865 u104 104),Z5749,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2831,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z539,Z4470,Z539,Z539⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨Z2229,Z6060,Z2229,Z2229⟩,⟨(R Z3235 u64 64),(R (R Z7437 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z722 u110 110),Z4922,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1487 93),Z5448,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,(R Z7797 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5071 u126 126),Z1023,Z1023⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5640 u60 60) u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2666,Z6584,Z2666,Z2666⟩⟩,⟨⟨Z343,Z4215,Z343,Z343⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5193,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5856,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2868,(R (R Z6937 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z560,(R (R Z4543 u60 60) u124 124),Z560,Z560⟩,⟨Z1401,Z5330,Z1401,Z1401⟩,⟨(R u106 Z2269 106),Z6128,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3314 u126 126),(R (R Z7459 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4954,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5472,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5668,Z1819,Z1819⟩,⟨Z2745,Z6632,Z2745,Z2745⟩⟩,⟨⟨Z455,Z4314,Z455,Z455⟩,⟨Z1278,Z5223,Z1278,Z1278⟩,⟨(R u109 Z2128 109),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7192 u16 16) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4687 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,Z5377,Z1421,Z1421⟩,⟨(R u109 Z2324 109),Z6180,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R (R Z7480 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z926,(R Z4977 u126 126),Z926,Z926⟩,⟨(R u29 Z1554 29),Z5510,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z5016,Z984,Z984⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R Z6448 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4110 u60 60) u124 124),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1142 u88 88),Z5132,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1840,(R (R Z5714 u60 60) u124 124),Z1840,Z1840⟩,⟨Z2815,Z6766,Z2815,Z2815⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4412 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1349,(R (R Z5265 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨Z3051,(R (R Z7405 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4732 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),Z5427,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6272,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3465,(R Z7740 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2640,Z6544,Z2640,Z2640⟩⟩,⟨⟨Z290,(R (R Z4178 u60 60) u124 124),Z290,Z290⟩,⟨Z1193,(R (R Z5180 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1870 u104 104),Z5775,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2840,(R Z6840 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z544,(R (R Z4502 u60 60) u124 124),Z544,Z544⟩,⟨Z1382,(R (R Z5307 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2237,Z6074,Z2237,Z2237⟩,⟨Z3258,(R (R Z7441 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z747 u16 16),Z4932,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1491 93),Z5453,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,(R Z7801 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3845,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z5075,Z1030,Z1030⟩,⟨(R Z1787 u39 39),(R (R Z5647 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2676 u124 124),(R Z6600 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4242 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u24 Z1212 24),Z5203,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2047,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2047,Z2047⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6943 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z564,Z4551,Z564,Z564⟩,⟨Z1407,Z5339,Z1407,Z1407⟩,⟨(R u106 Z2279 106),(R Z6138 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3323,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4961,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5497 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3881,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,Z5694,Z1823,Z1823⟩,⟨(R u102 Z2763 102),Z6648,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z476,Z4325,Z476,Z476⟩,⟨(R u93 Z1292 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2170 106),Z5968,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2999,(R (R Z7200 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4698 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5403,Z1430,Z1430⟩,⟨(R u45 Z2339 45),Z6200,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z933,Z4987,Z933,Z933⟩,⟨(R u29 Z1564 29),(R Z5519 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6396,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31370 ok31370)
