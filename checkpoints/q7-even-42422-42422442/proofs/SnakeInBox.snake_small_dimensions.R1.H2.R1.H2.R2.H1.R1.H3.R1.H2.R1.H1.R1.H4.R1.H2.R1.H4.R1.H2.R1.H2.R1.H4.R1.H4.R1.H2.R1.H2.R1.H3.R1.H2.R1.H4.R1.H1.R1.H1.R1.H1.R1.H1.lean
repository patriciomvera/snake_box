import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s11730 : Store4 := (node (node (node (node (node (lf 57349) (lf 14295916691) (lf 3359103) (lf 57349)) (node (lf 95667109314694) (lf 15906676933) (lf 130852286480392) (lf 95667109314694)) (node (lf 11611234443) (lf 16577896691) (lf 1044942876092203076) (lf 11611234443)) (node (lf 171527639580724) (lf 3277077) (lf 171527639580724) (lf 171527639580724))) (node (node (lf 10000375941) (lf 65426915254295) (lf 1753174) (lf 10000375941)) (node (lf 12147925125) (lf 15638257863) (lf 1107970729880502284) (lf 12147925125)) (node (lf 1062952877763625100) (lf 140204310421687) (lf 134150821412944) (lf 1062952877763625100)) (node (lf 12819292335) (lf 3309863) (lf 12819292335) (lf 12819292335))) (node (node (lf 10134610055) (lf 1826971) (lf 112161863598126) (lf 10134610055)) (node (lf 12349259924) (lf 13429720636300764741676) (lf 891797948303196180) (lf 12349259924)) (node (lf 12148170899) (lf 208915598884972) (lf 140753461534830) (lf 12148170899)) (node (lf 126458200121478) (lf 3195205) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 1155085) (lf 1990891) (lf 139651667968076) (lf 1155085)) (node (lf 125356406513796) (lf 17114718443) (lf 1044925283906158628) (lf 125356406513796)) (node (lf 1499191) (lf 17249059068) (lf 1098968476817162276) (lf 1499191)) (node (lf 130305886822541) (lf 3178857) (lf 130305886822541) (lf 130305886822541)))) (node (node (node (lf 1106053) (lf 64327135158293) (lf 95669054717996) (lf 1106053)) (node (lf 1543675923) (lf 15369543845) (lf 698140415009931276) (lf 1543675923)) (node (lf 1417261) (lf 68727329169461) (lf 1107993270875504708) (lf 1417261)) (node (lf 1548467) (lf 3375389) (lf 1548467) (lf 1548467))) (node (node (lf 13221666949) (lf 1108007568553951382) (lf 7527055302971760164908) (lf 13221666949)) (node (lf 1237015) (lf 16577781927) (lf 747682759824424974) (lf 1237015)) (node (lf 7449468967) (lf 140204310192311) (lf 129752774836312) (lf 7449468967)) (node (lf 1459212463857246212) (lf 3309873) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 13355901063) (lf 9224371956932425629850) (lf 139649654702126) (lf 13355901063)) (node (lf 2326540) (lf 15906726093) (lf 140747891441684) (lf 2326540)) (node (lf 1482805) (lf 9445872513899808129212) (lf 738667310071709708) (lf 1482805)) (node (lf 1900742) (lf 3260743) (lf 1900742) (lf 1900742))) (node (node (lf 11610988683) (lf 7047258181) (lf 139652339056726) (lf 11610988683)) (node (lf 1324114368627269638) (lf 17114718383) (lf 140748495478820) (lf 1324114368627269638)) (node (lf 65424767508519) (lf 3260675) (lf 65424767508519) (lf 65424767508519)) (node (lf 1062970472097464460) (lf 3178861) (lf 1062970472097464460) (lf 1062970472097464460)))) (node (node (node (lf 872488965) (lf 134704470204565) (lf 112161863598126) (lf 872488965)) (node (lf 7748434236364146507923) (lf 7047274535) (lf 882790748511567884) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 139104664461493) (lf 1062958374113345606) (lf 7315234853)) (node (lf 1564843) (lf 3359007) (lf 1564843) (lf 1564843))) (node (node (lf 1543577607) (lf 189121973370964) (lf 100067101294636) (lf 1543577607)) (node (lf 14429642899) (lf 24160051302) (lf 85221681332238) (lf 14429642899)) (node (lf 1071961176664260774) (lf 9372058511608756486326) (lf 1071984265065775208) (lf 1071961176664260774)) (node (lf 13758931077) (lf 3391803) (lf 13758931077) (lf 13758931077))) (node (node (lf 145136138895364) (lf 17114587351) (lf 138550545711156) (lf 145136138895364)) (node (lf 1315079681447600132) (lf 15906676909) (lf 1044920335768289302) (lf 1315079681447600132)) (node (lf 64324987297813) (lf 1720444884832141422) (lf 747687703466000420) (lf 64324987297813)) (node (lf 876619) (lf 3359067) (lf 876619) (lf 876619))) (node (node (lf 13758734477) (lf 7315693605) (lf 85222083428360) (lf 13758734477)) (node (lf 127005875298439) (lf 17248936169) (lf 91269867700262) (lf 127005875298439)) (node (lf 135802102669479) (lf 3178761) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436399631) (lf 3252619) (lf 5436399631) (lf 5436399631)))) (node (node (node (lf 1409392645) (lf 1098999269653250196) (lf 138550545711156) (lf 1409392645)) (node (lf 5704687637) (lf 7986798631) (lf 1044920335097200652) (lf 5704687637)) (node (lf 846771849111306380) (lf 1103514964915290292) (lf 140750777180230) (lf 846771849111306380)) (node (lf 9224227824150015983770) (lf 3227941) (lf 9224227824150015983770) (lf 9224227824150015983770))) (node (node (lf 2617368583) (lf 1810635) (lf 117659287601196) (lf 2617368583)) (node (lf 1237141) (lf 7449976939) (lf 1130534357884059662) (lf 1237141)) (node (lf 385069) (lf 2089211) (lf 1099008061853302892) (lf 385069)) (node (lf 1026937276964839556) (lf 3408193) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 17716813828) (lf 876645) (lf 139650191573046) (lf 17716813828)) (node (lf 125906229502117) (lf 139104127590605) (lf 882795697320525860) (lf 125906229502117)) (node (lf 6936804533563976614036) (lf 9445881521099733975230) (lf 90165859713060) (lf 6936804533563976614036)) (node (lf 59928820162629) (lf 3408225) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 122891) (lf 15906709733) (lf 10402529288) (lf 122891)) (node (lf 126456052375686) (lf 15973843176) (lf 1107976778201088038) (lf 126456052375686)) (node (lf 9076626847213796245654) (lf 3293449) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 663629) (lf 3391869) (lf 663629) (lf 663629))))) (node (node (node (node (lf 155653) (lf 14430134419) (lf 3383707) (lf 155653)) (node (lf 1171597) (lf 15906676901) (lf 17181138952) (lf 1171597)) (node (lf 15772000427) (lf 9224480056519836713138) (lf 1062957274601717828) (lf 15772000427)) (node (lf 12416639157) (lf 3162391) (lf 12416639157) (lf 12416639157))) (node (node (lf 11074117765) (lf 65426780905495) (lf 2064508) (lf 11074117765)) (node (lf 14295408773) (lf 15638257831) (lf 140747891376140) (lf 14295408773)) (node (lf 1433647) (lf 135805995245751) (lf 135250333057104) (lf 1433647)) (node (lf 17114325175) (lf 3178801) (lf 17114325175) (lf 17114325175))) (node (node (lf 11208351879) (lf 1728715) (lf 116559910174766) (lf 11208351879)) (node (lf 1269907) (lf 13429788191944845393964) (lf 1044920335634071572) (lf 1269907)) (node (lf 16308936883) (lf 9445872513900345131228) (lf 140753864188020) (lf 16308936883)) (node (lf 15637995717) (lf 3293509) (lf 15637995717) (lf 15637995717))) (node (node (lf 3020005387) (lf 133056612319460) (lf 138552693194836) (lf 3020005387)) (node (lf 1026919682631049348) (lf 16040943791) (lf 1062939682415673380) (lf 1026919682631049348)) (node (lf 31339772796951) (lf 3162371) (lf 1107975676206120996) (lf 31339772796951)) (node (lf 1062970472097464516) (lf 3211625) (lf 1062970472097464516) (lf 1062970472097464516)))) (node (node (node (lf 1138823) (lf 64327403610181) (lf 112161729380396) (lf 1138823)) (node (lf 3422724115) (lf 1892455) (lf 738675560435449868) (lf 3422724115)) (node (lf 3020251149) (lf 139104664576213) (lf 140750642962500) (lf 3020251149)) (node (lf 1548459) (lf 3391773) (lf 1548459) (lf 1548459))) (node (node (lf 13221798021) (lf 1108003719927611542) (lf 95669054717996) (lf 13221798021)) (node (lf 5838921751) (lf 15503777959) (lf 882790748645785614) (lf 5838921751)) (node (lf 7449468943) (lf 135805189939383) (lf 130852286480472) (lf 7449468943)) (node (lf 1459221259950268420) (lf 3195187) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 13356032135) (lf 14832804045) (lf 100067638165556) (lf 13356032135)) (node (lf 2342934) (lf 139104127639757) (lf 747682760361295894) (lf 2342934)) (node (lf 31339638579221) (lf 9335178535360133824700) (lf 738668409583337486) (lf 31339638579221)) (node (lf 1900740) (lf 3293511) (lf 1900740) (lf 1900740))) (node (node (lf 13758472331) (lf 7047258149) (lf 139654889193596) (lf 13758472331)) (node (lf 1324114369164140550) (lf 1144045712696983726) (lf 882796796832153638) (lf 1324114369164140550)) (node (lf 65424767508503) (lf 3514795) (lf 65424767508503) (lf 65424767508503)) (node (lf 8707854107422429315212) (lf 3195245) (lf 8707854107422429315212) (lf 8707854107422429315212)))) (node (node (node (lf 1409359877) (lf 1098999269653364932) (lf 117659421818926) (lf 1409359877)) (node (lf 1220629) (lf 7449927751) (lf 891797947766325260) (lf 1220629)) (node (lf 7315234829) (lf 139104664330421) (lf 1071965573368102982) (lf 7315234829)) (node (lf 1564827) (lf 3408159) (lf 1564827) (lf 1564827))) (node (node (lf 2617319431) (lf 190223699558474) (lf 112161729380396) (lf 2617319431)) (node (lf 12282159239) (lf 24160051300) (lf 1044920335231418382) (lf 12282159239)) (node (lf 1071952929991475342) (lf 1024123) (lf 1099005862830047336) (lf 1071952929991475342)) (node (lf 14295801989) (lf 3506491) (lf 14295801989) (lf 14295801989))) (node (node (lf 145136138895364) (lf 2883672) (lf 139650057355316) (lf 145136138895364)) (node (lf 1315106069726666756) (lf 16980484301) (lf 1062934734277804054) (lf 1315106069726666756)) (node (lf 134702591025317) (lf 141304358953199) (lf 828752496758816804) (lf 134702591025317)) (node (lf 15772262603) (lf 3391835) (lf 15772262603) (lf 15772262603))) (node (node (lf 918828891447050372) (lf 7852564549) (lf 90170355646472) (lf 918828891447050372)) (node (lf 100067236438150) (lf 17248919785) (lf 1044926383417786406) (lf 100067236438150)) (node (lf 135801968320663) (lf 3211529) (lf 135801968320663) (lf 135801968320663)) (node (lf 7449747471) (lf 3187075) (lf 7449747471) (lf 7449747471)))) (node (node (node (lf 2483134469) (lf 1761367) (lf 139650057355316) (lf 2483134469)) (node (lf 10182981059645083369476) (lf 6912794663) (lf 1062934733606715404) (lf 10182981059645083369476)) (node (lf 1062952877763674276) (lf 2023543) (lf 127553751547984) (lf 1062952877763674276)) (node (lf 12685058221) (lf 3309861) (lf 12685058221) (lf 12685058221))) (node (node (lf 2617434119) (lf 1810587) (lf 138550008840236) (lf 2617434119)) (node (lf 12416376981) (lf 16040960235) (lf 140747891392526) (lf 12416376981)) (node (lf 20401471532) (lf 2056435) (lf 1108015261108060268) (lf 20401471532)) (node (lf 1630279) (lf 3506497) (lf 1630279) (lf 1630279))) (node (node (lf 1006739467) (lf 1892581) (lf 116561923440716) (lf 1006739467)) (node (lf 98967590576260) (lf 139104127393965) (lf 891802896575283236) (lf 98967590576260)) (node (lf 9002857885867424759956) (lf 9445881521099197104318) (lf 1044925280483409956) (lf 9002857885867424759956)) (node (lf 44535388872717) (lf 3490145) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 385039) (lf 16443580645) (lf 10402594824) (lf 385039)) (node (lf 1035927981531652230) (lf 17181819116) (lf 1044936279022436408) (lf 1035927981531652230)) (node (lf 9076653869361651826838) (lf 3326217) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 3416479) (lf 5839167571) (lf 5839167571))))) (node (node (node (node (lf 90119) (lf 1744981) (lf 3408255) (lf 90119)) (node (lf 1163404) (lf 16443547845) (lf 698136016963354636) (lf 1163404)) (node (lf 11745452171) (lf 2007157) (lf 1071964473856475204) (lf 11745452171)) (node (lf 172631513251882) (lf 3211543) (lf 172631513251882) (lf 172631513251882))) (node (node (lf 13221601413) (lf 135804116066455) (lf 2080894) (lf 13221601413)) (node (lf 14295670933) (lf 16577847527) (lf 698140415144149006) (lf 14295670933)) (node (lf 7449468971) (lf 140204310323415) (lf 17181139024) (lf 7449468971)) (node (lf 17114325167) (lf 3211569) (lf 17114325167) (lf 17114325167))) (node (node (lf 13355835527) (lf 1728667) (lf 117659421818926) (lf 13355835527)) (node (lf 1269899) (lf 13429788191944442740780) (lf 1062934734143586324) (lf 1269899)) (node (lf 12282388627) (lf 9445872513900345131196) (lf 90165322481672) (lf 12282388627)) (node (lf 1622212) (lf 3342661) (lf 1622212) (lf 1622212))) (node (node (lf 5167751181) (lf 7315726437) (lf 139652204838996) (lf 5167751181)) (node (lf 1368103) (lf 17114718439) (lf 1062939680268189732) (lf 1368103)) (node (lf 65424767508531) (lf 3195139) (lf 140748494864420) (lf 65424767508531)) (node (lf 990904631520952460) (lf 3309929) (lf 990904631520952460) (lf 990904631520952460)))) (node (node (node (lf 80273610948740) (lf 48933972254741) (lf 116559775957036) (lf 80273610948740)) (node (lf 3422740499) (lf 7449944167) (lf 747682759690207244) (lf 3422740499)) (node (lf 7315234859) (lf 139104664576181) (lf 108862053679174) (lf 7315234859)) (node (lf 1548443) (lf 3490077) (lf 1548443) (lf 1548443))) (node (node (lf 1105927) (lf 1108007568553853078) (lf 7527082324569524437036) (lf 1105927)) (node (lf 10256777044238822162438) (lf 197919140266084) (lf 891797947900542990) (lf 10256777044238822162438)) (node (lf 131403384938639) (lf 1144050111280365782) (lf 17181139032) (lf 131403384938639)) (node (lf 1459221260487139332) (lf 3309881) (lf 1459221260487139332) (lf 1459221260487139332))) (node (node (lf 891803995751956615) (lf 16980353237) (lf 112162266251316) (lf 891803995751956615)) (node (lf 2342926) (lf 16980484325) (lf 891797948437413910) (lf 2342926)) (node (lf 31339638464533) (lf 210015244730486) (lf 738671708118220820) (lf 31339638464533)) (node (lf 1663051) (lf 3342663) (lf 1663051) (lf 1663051))) (node (node (lf 11610988677) (lf 7852630117) (lf 85221546491912) (lf 11610988677)) (node (lf 100617059360903) (lf 16040960233) (lf 891803996086911014) (lf 100617059360903)) (node (lf 65424633159703) (lf 3547567) (lf 65424633159703) (lf 65424633159703)) (node (lf 1062970472097415308) (lf 3244397) (lf 1062970472097415308) (lf 1062970472097415308)))) (node (node (node (lf 2483101701) (lf 990909030104334484) (lf 1425454) (lf 2483101701)) (node (lf 5704425491) (lf 7449927719) (lf 85221547048972) (lf 5704425491)) (node (lf 59926403915789) (lf 1135041812513980628) (lf 1098987171132375110) (lf 59926403915789)) (node (lf 1466539) (lf 3490079) (lf 1466539) (lf 1466539))) (node (node (lf 4764803079) (lf 1827037) (lf 9371864818334892130348) (lf 4764803079)) (node (lf 14429642887) (lf 1908967) (lf 1062934733740933134) (lf 14429642887)) (node (lf 1071961176664260750) (lf 1040507) (lf 1108013062084804712) (lf 1071961176664260750)) (node (lf 15369543813) (lf 3350935) (lf 15369543813) (lf 15369543813))) (node (node (lf 145136138895364) (lf 2883664) (lf 112162400469046) (lf 145136138895364)) (node (lf 1315106070263537668) (lf 16980484269) (lf 1071941933532561430) (lf 1315106070263537668)) (node (lf 134702591025301) (lf 9445881521099734106334) (lf 882795692287361060) (lf 134702591025301)) (node (lf 13758980235) (lf 3318163) (lf 13758980235) (lf 13758980235))) (node (node (lf 1171471) (lf 7852564517) (lf 91269867290632) (lf 1171471)) (node (lf 126456052433063) (lf 140753462198504) (lf 1062940781927301158) (lf 126456052433063)) (node (lf 7010591510958326464662) (lf 3227913) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449698319) (lf 3219847) (lf 7449698319) (lf 7449698319)))) (node (node (node (lf 4630683653) (lf 65426915254343) (lf 1671244) (lf 4630683653)) (node (lf 12147925139) (lf 16040927463) (lf 1071941932861472780) (lf 12147925139)) (node (lf 1062944631225090188) (lf 69826975031351) (lf 129752774836304) (lf 1062944631225090188)) (node (lf 16980091061) (lf 3162407) (lf 16980091061) (lf 16980091061))) (node (node (lf 4764917767) (lf 1827027) (lf 139649520484396) (lf 4764917767)) (node (lf 1515671) (lf 9224444023324234301610) (lf 747682760227078164) (lf 1515671)) (node (lf 11289920813158069854226) (lf 2056427) (lf 1099009161364930670) (lf 11289920813158069854226)) (node (lf 1468229559387742214) (lf 3522881) (lf 1468229559387742214) (lf 1468229559387742214))) (node (node (lf 2885787659) (lf 1925349) (lf 117661435084876) (lf 2885787659)) (node (lf 125356406571173) (lf 1957999) (lf 1130512369127571492) (lf 125356406571173)) (node (lf 9002839869819446395028) (lf 9408965512754617893054) (lf 1062939679261327396) (lf 9002839869819446395028)) (node (lf 59928820162573) (lf 3514795) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 11745222795) (lf 15638241477) (lf 127553751547912) (lf 11745222795)) (node (lf 1400875) (lf 17181819112) (lf 891820488761327684) (lf 1400875)) (node (lf 1515577) (lf 3195149) (lf 1515577) (lf 1515577)) (node (lf 14430150867) (lf 3506557) (lf 14430150867) (lf 14430150867))))) (node (node (node (node (lf 1161938600137375748) (lf 48933972369429) (lf 3506559) (lf 1161938600137375748)) (node (lf 1204243) (lf 16443547813) (lf 698139315498287116) (lf 1204243)) (node (lf 15772016811) (lf 68727329415253) (lf 1098986071620747332) (lf 15772016811)) (node (lf 1564861) (lf 3277079) (lf 1564861) (lf 1564861))) (node (node (lf 11074183301) (lf 1108007568553951430) (lf 139654889193596) (lf 11074183301)) (node (lf 954862087049461892) (lf 16040911015) (lf 738675560569667598) (lf 954862087049461892)) (node (lf 3154436111) (lf 140204310323383) (lf 127553751547992) (lf 3154436111)) (node (lf 2621496) (lf 3244337) (lf 2621496) (lf 2621496))) (node (node (lf 11208417415) (lf 1663131) (lf 138550143057966) (lf 11208417415)) (node (lf 2326548) (lf 16980484331) (lf 1071941933398343700) (lf 2326548)) (node (lf 16308953267) (lf 9445872513900345000124) (lf 1062939679260966920) (lf 16308953267)) (node (lf 15570878660) (lf 3162439) (lf 15570878660) (lf 15570878660))) (node (node (lf 9887797121270128132100) (lf 7852597349) (lf 138552827412566) (lf 9887797121270128132100)) (node (lf 1324087980348203014) (lf 16040911023) (lf 1071946881670430756) (lf 1324087980348203014)) (node (lf 31339772698647) (lf 3219847) (lf 31339772698647) (lf 31339772698647)) (node (lf 1062962225558880396) (lf 3342697) (lf 1062962225558880396) (lf 1062962225558880396)))) (node (node (node (lf 1089541) (lf 64327403610133) (lf 139649520484396) (lf 1089541)) (node (lf 10134659219) (lf 7047274567) (lf 828747552983023628) (lf 10134659219)) (node (lf 3020201997) (lf 139104664461525) (lf 1044943975603830854) (lf 3020201997)) (node (lf 1564851) (lf 3522845) (lf 1564851) (lf 1564851))) (node (node (lf 1006706695) (lf 5973401685) (lf 98967589650476) (lf 1006706695)) (node (lf 12282159251) (lf 197919140266084) (lf 85221681266702) (lf 12282159251)) (node (lf 855780147877691534) (lf 1112522164304265398) (lf 1062977065811017832) (lf 855780147877691534)) (node (lf 14295867589) (lf 3359035) (lf 14295867589) (lf 14295867589))) (node (node (lf 145136138895364) (lf 16980353229) (lf 116560312827956) (lf 145136138895364)) (node (lf 1351717) (lf 15906676941) (lf 85222218137622) (lf 1351717)) (node (lf 64325255864341) (lf 210015244730478) (lf 738672807629848598) (lf 64325255864341)) (node (lf 630859) (lf 3342681) (lf 630859) (lf 630859))) (node (node (lf 13758472325) (lf 7315693637) (lf 85221680726024) (lf 13758472325)) (node (lf 127005875364007) (lf 17248936173) (lf 91269867634726) (lf 127005875364007)) (node (lf 101717107859607) (lf 3383707) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449747527) (lf 3285391) (lf 7449747527) (lf 7449747527)))) (node (node (node (lf 4630585349) (lf 1098995421161226388) (lf 112162266251316) (lf 4630585349)) (node (lf 5704425477) (lf 7986798663) (lf 85221547114508) (lf 5704425477)) (node (lf 130303739076749) (lf 1135041812513980596) (lf 1107994370387132486) (lf 130303739076749)) (node (lf 1400987) (lf 3195173) (lf 1400987) (lf 1400987))) (node (node (lf 1543626759) (lf 1810643) (lf 116559775957036) (lf 1543626759)) (node (lf 14429905047) (lf 1908965) (lf 1071941932995690510) (lf 14429905047)) (node (lf 1071961176664227982) (lf 2072827) (lf 140753058881640) (lf 1071961176664227982)) (node (lf 117111747289221) (lf 3375425) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 17716813830) (lf 843877) (lf 138550679928886) (lf 17716813830)) (node (lf 99517413499013) (lf 15906480301) (lf 747687708499165220) (lf 99517413499013)) (node (lf 134702322458773) (lf 9445881521099734106302) (lf 891802891542118436) (lf 134702322458773)) (node (lf 1679437) (lf 3375457) (lf 1679437) (lf 1679437))) (node (node (lf 3154239499) (lf 6778560549) (lf 107762541953032) (lf 3154239499)) (node (lf 126455515504774) (lf 140753462198504) (lf 1071947981182058534) (lf 126455515504774)) (node (lf 9076653869361651925142) (lf 3260681) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449665551) (lf 3375485) (lf 7449665551) (lf 7449665551)))) (node (node (node (lf 4630814725) (lf 48934106488855) (lf 1736788) (lf 4630814725)) (node (lf 14295408787) (lf 16577798375) (lf 1098963530625744908) (lf 14295408787)) (node (lf 1062952877763674252) (lf 140204310421719) (lf 130852286480464) (lf 1062952877763674252)) (node (lf 16980091053) (lf 3227943) (lf 16980091053) (lf 16980091053))) (node (node (lf 4765048839) (lf 1827019) (lf 100067235512366) (lf 4765048839)) (node (lf 1515669) (lf 1941613) (lf 882790749048438804) (lf 1515669)) (node (lf 12282405043) (lf 208915598884980) (lf 1108016360619688046) (lf 12282405043)) (node (lf 14430036103) (lf 3547567) (lf 14430036103) (lf 14430036103))) (node (node (lf 7453250302387237781643) (lf 1990887) (lf 138552156323916) (lf 7453250302387237781643)) (node (lf 125355869642884) (lf 8523735087) (lf 90168208523300) (lf 125355869642884)) (node (lf 9002857885867424645268) (lf 17249067261) (lf 1071946878650286116) (lf 9002857885867424645268)) (node (lf 59928551661581) (lf 3539297) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 11745222791) (lf 16443613413) (lf 129752774836232) (lf 11745222791)) (node (lf 11745468587) (lf 17181802728) (lf 107762542051396) (lf 11745468587)) (node (lf 3825655861) (lf 3244301) (lf 3825655861) (lf 3825655861)) (node (lf 16309199059) (lf 3539325) (lf 16309199059) (lf 16309199059))))))
set_option maxRecDepth 524288 in
private def p11730 : Prog := (q (q (ReplayFast.packedGroup 6 0x1a19ec363000d0cee01f85c886630cec2db411584e20452197c33706910246061809086070cec181432d86720d5215ec33906b10a5e19c835a850b0cf415e4269866e0d1a130c3370689089e19b8342844b0cdc1a542218346166a10ec04b0b0904861278570823b04740c58120843300741084217825216a207ac2a901e9084613485c28007000c2a241ad876a0dec00040038002000c1bd83b507ce06b412b82b28417087c0de41b985220f3a02bc301050a015a0d6c2b100050606025858682e70de409d83d5075105c61fa83ea8177044c13781df017505560aa813a82df02040b6c1230275021e20183af0309000e2ad8087000601142a5854500961544016800106f20f541d083cf052a16ca073c127000216b407340038006021a03cc3010659000e00180bd00f21544001802d0a9e15142ab829b0ab2087c0de83c707e60dc405f854d0173004c02a4079800600b402380430a9e15142a5854900260224028837307ea0d9403c80068007155c0168003008e01042a885450a9602e414d854d002601ec2e040038aae153c2a28553005a05b42a880430a96030404985570a8a1564001821f09be00041bd83b5079a06f4063829300f60e2c2af841507f60ba420283510849000e0b5800282db0a6c1164087810e15120b4c217046e08620b3c243047e089a0aac3a3073903ae1f9838281770ae4160408f82da088c2e483310795021e2ad808f010d029e01a821c811f02ec2ae826f0aaa070c2ab808f053e0982047c0350aba09b42b0855900020dec1da83cd043a158c180825706f60de41da83d5079a0e840de836f0436087c047855080070a5c0014059814e014202bc21102aa0c62001c035043e06f41e383c907e60fbc1b8838700a2000c056400180ae000402c40878ab6021c05dc2f30ac9023e19781730a9d021e2ad855d0372156404785510066021c2a9805706e60fd41e080eb0386155400b81ad041a059c2a6856302da02ec2a740eb80660dcc1bc83f507aa0f041d080eb0532158c0e1855502cf005c0d6820b041a16e42b081550a99021e0b885590066015c1b983f507820de41ea83a1075a021c2a7816702d2158c11283f082cf00cc0b740878066015c1b983f507820de41ea837107e60e0c1d68167010d05c62ac803300ae0dcc1fa83c106f20f541d083ad02c205be0758181053205242b185b90b95023e2ac82a1011e154c0b7854f01f200c40b0817100ae158c1b8822107e60e0c05680890a9302fc2a6408f8aba023c2bf43f185420cbc0e183010aaa17342b0408f8ab205842e7854f0b96005c0478059014f0fc41e0408f802e06b40d5820d00b208140ef854d06f2152404783d500420eb40c08149014d173e0b0803100ae0dcc1bc837107ea0f541f983c1075a0e0c043c1810292021a2e6c0170415021e01885590386155400b81ad035616e4102820d03be158c2a68549044200840568087014d16e600b81ad041608142b0827b0b71172e0e18554837306e42ad45c9853603aa116c16701d608b41ce45b38abe0bc42b243cf824e03a21b7c29b01d606f40b0821b065d09f6091808084c3155c2ac80350ac616cc10e422d87e60dc402b41b98aae06e42a8829b0ab200d402b837b06f20ed41ea83cd074208740de80eb01d2158c10d8161024604a42af822d04c106e60dc823186de03320dcc557006a156402b837b076a0f3410e8563054606e4118854e843b0a5c10e81bc846305cc07c41b980ea155c01a855900ae0dc41f9838306f60ed41e7821f046208140e282a304fa02142ab8559043e00940dc806b001a021c056816101f10cc61ea83a084c30a94198826105d508f609480e8841709cc10581ac845b0d4c2b2422b845608f411645c783fa08a22e2c301050a098a2e1c20d035900ee0b6803a84470a5c11181bc831f0f9402a817b87aa0de20bcc179031e05ea2e0c0e9031316b402a403b852200ec075415f87de0e1a0aec15f031205722dfc401019515fe025857e81b7008c06d45bd8512038a18bc301062d16ee0d08174822b006c08a80d28b730c0418c45b783fe0c0a2dac101001916ce2d380568b6304fc0cc45af854e098a2d6c3bd06e116ae0298397872e0fc61fa8372874f0fc41d345a9855a03a41f0c3bd07c10e8e1f983a28b4f0f1c1f983708b4b0fcc1e345a38476091c0f245a184d20aba2cfc313068d167612581af03c9166e19c825106520d62187c07b01990c2e187830b04c516661ed83dd0775165e129820f018d0d26127834884ff0cdc1a38349060209fc1314367800e0d9c1b2416f82de03e22cac1a306ad164e0a3819886bb0ce41ae45918056003225cc591055d12de25c84b7049116462c683e287870f541e1458d87ea0e5a02fc0c500bd0e462c683908b1f0b7409a436f86de0e422c6c40307ad028e04f80a30019162e07f81348b13092c10a4587855607022c2c2ab01f50dfe1f8837e87030fbc1c043ed87e20fb22c1c337069116061fa83c08aff0aac07c436f86de15f61eb82548af70f0c1ea839a86af0ce41ab457981fe04c22bbc36b07f915d603082bf0ae703fc08f4571866e067c16d834a867f0ccc19f456f877215b61fd838a8ad703fc0cd8198877b0fcc1ce436d86da0ef21fcc3fb07f115a61db856788060e42200c407072b0f741ca438d880610021b5c36b0719) (q (ReplayFast.packedGroup 6 0x314145800d004e0a9c019805306e60dc42c083bd047a147c28284c703b6007429542a785160314061800d004e13bc27584bd03b600041b98581003a13c2145c011051613bc27584d7051b0f1c2bd836285170044019805306e60dc42c683bd047a139c1e3850484e3070c0ecc1110186031424c847d0a3613cc008803303b214042c884e1010a0eac12b83f283b300cc00881db00a60dcc1b88581077a06ac12b835501d20764259426f80220992135c03304cb062411e421989ee13b410bc1f70951084609883f4841b004400b849083d70dcc2c683c70a15077e00a80110915038e01380e283bb0ef41aa84b283b3048c1fa41118766044423d403f807e085a0dac1b10019044600280c3018a04441d9846d08ee1644239828d09020bbc2414115822a0a9c15284f8822b14fc15484f6822304441f182b08223030c06285810b1a086415883e502f600042368471078e11cc013800c81a30aec2d740a781ae0462002c00508fe00141d180a70a06003c24d80d109c6009c00083730b0213142818529003a076c28e40d1878e0e6c1e183630a39029e24d802b0222029a027c031009d029e23f802b09c6003c0da81b300020dcc1b8858d0b4a034c068826b04ea052429785390386144429480a706320c0429d4005800a045423641ad80b6019a08ac113031a065c08f8247047607a423c81dd086501de1788482800b0e8c007800500ee126413281ad077e04520d6c00f018603142c880270922121c24b8211035a0f1203bc077000a0bc425141158222034c24540bb806a0314040812d091a0a6c1f9401b841a0eba002c00502260e8c007801b03ba076428d802b000609ac1cc839b074e05ec09d812307ea0eb4257401b848e08ec0f4818d032e047c14540058746003c05d827100360e6c0bd8115001e09c400d839906fe044c1d5800500ce07740ec81c30a19045601a804e8177044c03b818d032e047c12380c30476031405d859103d6102c17881df0a1502ee17884e880ef01dc09183a304de1204236811302760e940b8858d0176045423b802b08e509be03b8123057201dc1d1802702460314061859100020dcc1ba8581074e04ec0898491090e09bc1cb84968573044409d818f873a0ea203bc18f057211cc0c68197023e0e8c03b8111018a00041ba83a7052a020425342b985be06340cb811f0746063c03b82b9022209c408a839907da0b040ee83a7052a031404084ae85bf06340cb811f0746063c03b8111031a065c08f80c50806102214ac12b027501de08884e7093a003c08a839906fe1274123823b03d2147c0ee8247048208ec12280c50852019c03b8081096d063e0c68197023e091c061823b018a16440f5818f0a0a12740ef828b8226102a0c7c23b048e0314061859103d60e8c007818d032e047c0c7849108da09bc14a848d01ee0a2c15183510931063e0628113031e077c21482df01020fea16fc4290482064c07b82a906ba0b7c21a418f822611dc25c84eb01ee0aac15184fd0a0200d4132818e897304a42044295818a04a414a803301d20e840bd8081075a1212201c12b01021212088c4030222126a201c10f0226138a1fdc3fb0256049c27b43fb848e090411d8245095204a425b43f5818a02021f9c0c50102048c2e041d987e607740ec849087e712540ef84fe8747030c062800c822304442454351874611b2167c24d033a0d42032c0650191085616482cf04c5055e0fe821481c7055c07143f1820a04d21f7c2cd058e098a1c8c30d0622098a0e0c1cb038a0a840e04233819a04de1c8825281c70a1c0714133826e064409941fb83f608ca1f5c2e907d50f9e19483e687d7069414b43e7816e05da1eac09307a90f8603a858e81bb0a0c06e43dd81da16ea184c309067d01a6036806900190f6e17481a50262010c09a4201871a0d3a048c20101210f56182815a87a70b542c143d185ae01c408f43cd869a100406643cb80c20afc08f43c985be0d3a18ec31d06990c6e054831b02ed0156019829b00aa169c0de43c784ee006a1e0c29b01d10efe1ce839a872f004c2e14151829a034206ac27502a2013c1cb80d481c3009c143815701c109ae135801a876b083402943b3800208360bd820c87630e9c09d428d84d60a3425c801a875f00441d6c02f00a5063e008828d031d0eae02a83730b1a006a1c0c1d703550dde1c0837687470ab41f2839d82f600020c7c18f055908f614a823c871f02b410d81c08717075c1c3c27703550d8e13b8362870702940ad41d383a60a1200dc01b021e034a1bec28701c10dee09f81a102ed08a611a822886f3066c2b9428981620242106c3e50561082e14480e083db0a2406f41b9852206e20f3c1e7047207b200ec01d041900f601e820a866304fc0ac4147828e0cc21b7c10704c5083610681a8837306e401c436985761712157c267055d0d9612b81aa8567085412181e485630acc12b82b08493136c26e824886c7076c0d541b987c2168201cc03903710d6e14880e886b30e0400342178522085a1aac033079d023e01f808e86a30cdc2cf434d866a0d321a0c33306810d3e19a834e86970efc1c7434987ba0f6a1a2c3fb06890d0e1fd83428467100c119413d87ea04f21a3c3f506f90cf61f9833c84670f44119434587a608ca0c2c3b303090d0e1d88184827b0eac09e400786d2) (ReplayFast.packedGroup 6 0x75c1b2403f8766004c06180c5007e05bc270403f8026013c1d984f3006600c4280801700a60dcc2c08277007a008401f84c2809f0ecc00980310a02013c02580210046130c27082770002149c1b98581072d013e287851b010607c4259403f8b86149a01ec0310a0200ee13b8017018a014c0738373021216041c080728063001406180c5004a07840398109022e138400a803109e6012c006850f005a010c0238053096613441b983710b1a169406981f7044609d42988535022a05b2018c0150066014c1b983710b1a0ef4069825706aa03a4259812302aa0722014c0c50956129c0f0811700e5006e0198009001e0fca009c01d005a012400d8043008200a401d8013091a13b42658011051e014c1b885a5007a13c2009c01d0036010c0148049007601040168291009e0834008801309261224018849d090e00fc1168267091e015c24f404f803a00b40298371077a0d6c094801d00860104096403b803a00b424c84f304de14c2014c0050576007400d804100860124016803b009e01fc014404f809200141318281038d00ee152804f0a1e124c27684cd0a2e00440c4803a809f00c400883b509e61344047853480631224246808f094100a600282ef003a006c0208043009200b428c802900221264244848d051e08b4018848e80530074024801b0086010400282ef0a3200a427984d1009e149a014c25f000a0bbc15d801d005a09040c9828f00a605ec1f282eb055a0af413383010a85006e02480290a1e124c00d84ac805300740168173051e063c02381a90022014c1b8817b0b4a0f9401484a5007a12c2014c01d008e07c40fb84cf005a088c01480e5022a0a3c00284ff0a3e148c15d85c5055e14820d4c28f091200041b885a5007a125a0c7c18f002212140f88494831f00740168005048e090411d824500a60dc41de818f095208f425b82ef0975063e00e802d00a60dc41de81f1007213ba0b9c005096607dc138853082db0da42994049803a0114042401f80460a0c08b80de800b14740b684b5031e0124271847f002a05b425a802f00a60dc41de80050936007c012804b09ea00e40e1852e8097030c062804b0019007e02484e30a0609dc00f823b048e078c0b684b5000a126c062847f005e014c0738373021216040398021098a0e5c29440e784ee007c2d580d28093001424d80c3018a008c00680490a2205b40f884b4809301242698045096a11fc016817309ea065c0c9812f024e06fc20980ab01cd05ce0b98043009612d40c7c1f10a2105ce06280c3000a126c0b7c023001905b6002808309350016030816d096a05bc23f816d096a018400280110066014c1b885a5077a0114020851109a60a6c19d80ab037905be27a8043003905b603a816180c202120aac04507e9054628f823d09dd04b6289811189aa13dc027852a81f715a40d340eb810207cc071c1f10a25020612382410476091425784b703de12b203bc01d032e0634236805108de010c04080e3023e11fc089807708ea065c0c98481026212e2071c1e50101033e1768480817f04a40aa823c81030074028846f008a072202ac01906b2026a028c0750109013e10f80548063004c05f848680530a3c2d04027832e064c108401d822200740138029000a0bcc2924029819e038c0148111003a009c00280310102076c249804f00a1020627e81ef05da1412018c0cf01c6044400e8027000a091c061824104760914062859105da014404082490a26043c0c780308103091c120823b048a031401a81ef03e2139c25b810f0102014c091817280a3014424940e3818603140ef8591041900a601480cf803a0444132802681770bb42894031818a0a5409d827d095900a6088801d004e00a4018849280a307bc24e404f83e202ec2424031800a07bc1454029806200a40c68197019e046406180c5081606d42d14029822200740138005048e090411d8245005209240f780bc8053007406280c3005100c60008373021e00440028111003a009c027805103de00c405ec2ed09cd00c60f785810212004406180c50b220bb428281ab04e614f40718031098d01462c0810f0212030c06284db0b2213f40d582730a2a038c260803180c600c2027c01d0186031401a84db005316440e240278186031424c8027021e00a2018c58106ce02540d44027893211f428d850f01860314013802989c216440e34027804e00d400880c503de014c1d5853106e6095c1a381ad09660fcc040812d09e5009e01a8011018603140ed85010b221384087805306ea0e9c0f8816f0965007608881d903d611f400e8499018a030c2c884e1021e003401484c3001e009c268800106e616340a880bd09f5009e1558031009e05841ba80fb074e05b200ec11103d611f428080c50186003400784990a360a3427080270986076c00083730b020074293403180620224028837101d60e3a138c2ef0a6d07ae0e180c501860034002826505e6128c296800106e607ac2c085250a1613a40ed8027003a1322132c00503cb0bcc24141d983b20014176826508ea07640cb81930262120409481c308f211b4123823b03ca11dc0ed841084cb07640028271091a00cc132820d00a60dc41de823d05170bb424e426584e2123401980c3018a164414581df04ca1272145c1d905da0012138c1d9000a09c417680110186))) (q (q (ReplayFast.packedGroup 6 0xc2c113418985c2062209ec2e50279064e1af8220829f0ca40b9404b869e07cc066401f827e060c00f4029835e012c1828029025a0afc0a7859c817b0ad40e5404b8496012c19f809307fa02f4159418f834a15e2079c089006e0cf2061c27b04f2089a001c0c300d2000a015c02b03cd00760d080ff025e03b419b819f003a01a406180f2803b067c19b81a101fe000c2c9801c81ef094405b80f683130d7c0c44173834a05ca094c19d0251063613d831681c3038408e407786be01da0acc15904a50206038808080a3069c06b83b700c2159c02880cc83130b1c0c48297046a08fc2c1818b050906260c381910b0608e4142417b805e165209ec325027905ce174835c81f703ec065416f827e060c0ad411f86660d12083c107023d0466192831f04c5007607f858b025e15cc00e811882db159c065413d84a20cb2046c08d02c604f41c280ac8023031c00880c881a305fc0d3406f80d601ba00ec28301a10016002801c82d70f24200830e82bb060c1bd405580aa15f2089c113019104d60d2813482b316640d3415583f209520a8c19f07a504d6174813481a7060c069414f80c2014a094c3130251050e16b82fa82830ee41dd81378ada0fe41a481318b2e0cfa096c2430472084a095c24b042504a609f81830705049e0d28356823f0b2c0e94003832e000c15f818d023d046e08d82528017002c004807281af035c0644111813a044208dc20107ad0446101811081a702dc069411788d208bc2324115833a0e44112406f80de0032088c1410511042609b80ca807700ec0cc40dd84be096c18a40418082030206dc0fb019901260ad830101ca012200dc01b01ba036c0f340578342015a07bc3290b8d01562b3838d00a903d604c8577061103ce0a2819880af159c1c68057032a015204cc099018d03ae2b683f9019215d41a0402b8056082a074c56d07f2031c0a7833e8047047c08d802306f9004e009838881cf07f40d7858881bf056407280de80af159c1c6805681cb0564143815a81c70e540c240d9849e0b4c112408f85c2023a067c29d019d035e2b781a6816702cc1ee40d585ba0d3a069c13f02e902f603080bc819f0a7c1ae40ab863a02ac2df40bf8126030205ec36b019102ee107833e808f03d410e80f3008e08aa05cc2c504b20b0a047c2c903a5020616b811c80ef0b4c1974059816a06fc1154057869a0c6c0654055869e0f840664053868215dc064401587f215b40cd801501920d040ca83ca805b004c016404f818605042b5404b818e15dc19f4049862a056a022c1af03cd00fe0ae801b02d100f60a18302807705040064029849606bc0148212805f0c9c0174035826200d409a403986de066201ac04301f100ce06c811c8063035c08e402f8642098a016c36d034d00a612181e2804f06bc0b4402185c60b9c131401f83460f9a00dc02b03d9005e01585bc802b15b41fc80c707aa0cfa009c567071a032c0b5834c8023016c02a400f834a0ba41ab4005818603140b74003800a000c007846f08f200440f980ce80230724001847d001e11bc03b8005018a00440258475024e06e401c8477073e07841d38073021204ea008c077004a072a007c003010601da001c003001e001400880170026007c26d80150036144c01084fd007600bc04184ac8043001406180c503c20034039802d0086042402984ad06ea04ac1d840138022001400f8017000613b401980050026136c00a805306e20ef40104017801e0314061800d0022004c00281c3001e012c016804505da007c014802709fe054400b8188805303142738505002a039c029810906e601cc2c0838a804f0314013810900e6075c014823d074205ec02981f3002e12aa014c4d709d6005402c8386804f02fc26b80e709d500460248003003a00b40028013092600440298371077a021402184ed004308f405d40038026000c0108011000a0bcc2514003800a003c0108015002e009c001808303e200a2013c01f0009008600d80210376020c04080eb03ee147a010c00500260bb401a805306e20ef400e80050026009c010804700620a4c1798540806300d402983710b4a06f401884d5043e14aa018c1f7094a087c2584027806a014c1b885a5077a00740218041004e06f4018823d0996087c2784031803a010c0208110804f0a4c14d84f6804306ec10c83fb0781003e0048013032e064c00782a3003600c400480830039006e00982ed0009003e007801b000a004c176800909da13dc0138216801f006c002801305da03940078009004e020401980e500a60dc41de823d01c6054200dc009003a004c00d80330542008c0108025001e00240028279007a00fc0298371077a08f417684c6807f00cc00280b906e60dc42c083bd047a00fc1cb82ed0a5500fe011800504ee02f201ec033000a12fc26c80b904d603541b885050a0e0ef415d82630602142414c835507e612aa00dc01300360a84009800505da002400e81970326020c018c13501ed006e004801d00460084012800f09d612f426b827700020dcc2c085c309e1004e00983b30062140400b804f09e600fc287803d053600cc029801b03ba0dc201ec3b3009e13cc0198013000a00f400f84e0807f0ecc02784f30066004c0188501002e0014062803f0012011401e84b300a613841b98371022e16041de8073079e) (ReplayFast.packedGroup 6 0x24233814f08ad001e002844f0272001400f822f082a0044010800704aa012c1c480ac800f0f5c1ec80070ace15b4065813d0199004604380108043001420d401f84a604e402983d9082a15b41fc81130682106c008c0090831003e1c68094801304d40c58034800f0cd41eb83d907be0e342b6836d069a03240d3816501850016002841502720524002800f082a001c052820500120c1401381bb0865002621d8009067d003e0028415027200140188007025210c405581030879001e0038005001b04e420a4007800a00c410d8079000a051420a4005800e05240028205003e0042003c149000a081400f800f087605f40d380fb076e0034003401f800a0294189803f02fa0142008c011084500261fb83fd0ace0dac0044011801a0042007c149014a081401f830508760cfc006800f07ed00460cc800f800e05b2006c0a50ada0d2c1dc83ff034e0cfc0be806a8013032c003c56700220332002c007001a002403c8083001a001c03c8111001200142188021003e05542194007801a00240ce800f04a60f7c1b683d90ada0f5c2b3819d000e032c06381a7004202a4049817d008a10c2003c25307b215b41eb8567043608cc06580c70192008401b80890032016c0034021805a10f200fc19d05a6013412780d9007a0c3403f802100de041c17c81e907220a840b34005833a060c19b803902de0c3409f80e5066202cc0d080b702420012006c41f00120124029822f003e10840ce8337001a060c05b803901810036088800d08aa01942b683d902a9007e19a801f07120edc0648065034e042c0318075079a03340b280e280c700f420e4053866a094c119811b02120f5c1ec802d006e15b408a806280930674212800f86be06f40074045827e06840b7815d008a05d201ac2e906be027c093400d85a600f402c807f01a6003200fc02d00960952004c009086e05240048049003e014c09b8131011a03341ec8255012a10f200fc0490012052402982e9034a01440be80a706820afc03c82f9003e09440678034811b15b41fc80bb018d014e129823302120f642b683f9018e0324008833f0682025c02d826d041203cc08f83e903a2073c160404988760026029825307b20fe42b680d700a6094c1ec856d018e024c1eb823302b201d40be80090092115c02b8426809300b4235400985d2012409a8133032a062c0044049830604fc0848233015201d41bd81350316012201ac25102e606e4174803480a7108c047808d06c206642b3838d019a01d4042806100a60afc17d80d508c902360a4822f026205040cc80cb034e033401b817d014e0232047c423083e05241178087828204c419981990196069c0668037011a01d41fe813506d603f4043816300c500d617c82b700690236199833f06820c1c086808c80f310e4117843680d70c1401f405f8afe03e415181c8807304fc05980390139002606f800902b500e606281c68013037400480f8800b001401c4059820a01f40ea806b00bd00d60d28353063e00d2026c25b04ba0282023c24b025604b40f181ff042900d61b78034808b03bc03c403d833a0b4c06c8311061a0084083813305f20a8c1c8403380e20112018c415037610742108415007a00c41b0804703360b5c1e880f1028500c620a803d0222011c0cd82d707a201c40478031006616d408c8058808f06d418783930ace15b41fc83d7027210ec19f8597086d00f60ce82d301b20c44088803d07a201c408e80310b6a040405f80e1008e054c0588041009900f601e814782d6074a0a2c07b046502360468086814f0fdc1fe856706d6032c05380c6827b00dc0314011806e0044063404b8ace0e34025409583e60d3a031c0c900c6031c00c8094822b07d40fd410386be0b3a078c2ff02060a7417540d380de06a2036c56d07f2035a015c07105ae00ac040403180da00c205fc191030602dc08880d302ee03c42da409f801e0aa4099407785a60d7c0c48077032e061c1728357053e0bd2027c24d009d02460a2809f0121013e16980be805f0d7c0c4804f005d02fe03780be8187042c04340bf83ce07a40db81d50019025604a8006815b058406440a185b20452007c189001e0fac11a827e805f06241af819706160b3401783ee807b0d7c09e803c813b0274050800c814f02a405f402f805e051a01dc35f007500460448010809f096c172817a8077062417483eb015a08d416680c305ed000e19c81a5009e03fc0cd813507b601f40018069014e00ea0ddc1f90375071e08281c683a704e420741c7834216c20dec2e70379070e03e807f0019020e1af81b8803b0074041815e80670b4401941bd856a0bf20bcc22f04a5057e0cf815e807b0d7c0c4819d02f20e4411b8261059a0fbc08c803c82f306741c88268824303bc0bc40e185b603840904167853e059a0bcc32b02f105de0ca810302ee0c8c131404d837e0132098c3930ace15b41fc83d7026106ee03d8230826f101409b8406837309441f541b5814a039a047c103011d04561278114829f09440a741b187b20f7c1b681aa805b0f5c01683de835b08dc11440b583f208c2058c0b50161057e16a8572816302c400640ad805e003a003c0ad02be001a0d5c0e9034d06a60d881e683470c3c222404585ae01120ccc38907ee035e08983408027035c00980c882a30d7c0a84197849a)) (q (ReplayFast.packedGroup 5 0x3fc0d084250022107200bc44b005a114a00ac0010012057c00e80170027018400a80130849005600c8458802307e402a400f834203fc008800f0029001e07f800702690056042812f01da01a2007c07f00fa028c00881c3036607040b481cb016e055c0c681ac801300240078001002e000420a805102fa00c403d830f037608cc1c9822f002a118c019845e8013003c20a8009000201ec0b58233004200cc08b400f8002003c00d841500f60c3c0dd82330726113400b803308a20234227401b801e007c00080170002006c18781bb0726117c2b680330132118a00fc001002e111c0d880f502aa110c0198440801f003c20a816b08a5003e0078001003e00ac010c1bb08c1007e0b5800f80021124007801f0192110c0308033010a110403a80b480370c3c03d839301d2036a00cc00f0191005e0cf82d503120d7c0a8826105f60bfc11a827b05ca0e4413180230602064415e400d85ae0204006807106f10016002845c801b00ac00d4009843600c2003c04300bd0016117845a8003001c03a8005046203341c98567072a15b41db8407018e069c0008009001a005c0d5809901a2052c215843b086e10c4017843d066a0d3c0928342801301d40668567076e0e541c98231001207e4219401783f210b2004c1a70ada0324063800500da0194085841701a2052c0c2833508be118401d8454800301d406683930ada031c0498567076e069c0be80410002003400481ab0132034421d843708620044027400183ae01d406683930ada031c2b383b7034e032400c8061072a00140918001001206ac0a6814b02760e940b883470172019c02e8185002e0b4c21d400180ea03342b383b7034e0e4c2b680c701920064030839504660014036810b0226043c000814b030a005c1698422802f079c00b84e480030014228824f05a607a40f381cd002e13941a183450a8e022c103800106ee026a008c0af0121002e0d88154800f001c20a830f00220e4a003c021000e00a41748133034a0fc4042800b00e600940e080f700bd00a60428061004200a402880c902fa05fc1c4856d07b20554230805708a900a600280c90ada0f64013c15508990086003802100ee00a421140218042051c20a4021800e01640d780290042071405e8181008e04cc171830b084500860d780e7038a06fc05140118ada02b2003c00700120044206801f801e0262008c437013203d42b683b907b203440bc843d086210e40c9843a8013001421740078012001a007c3890ada159c1ec80cd001e0952004c41f013203d41c4856d0ace0ee41ec8139019a034412a8179001e0024224843f0346064c2234009884a) (ReplayFast.packedGroup 2 0x4004800b05d2063c003800d0002002407f800b026a01d40018015029e003c118823303f20012005c0090002003400a80010012004400580170336006406680750026021200cc3930ace03ac1eb815508bd005e00b8026801701440bf84550016115a008c0010012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11730 : (runProg 5 (evenMask 217) (s11730,get4 s11730 0) p11730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u72 := (R (R (R (R (R Z4796 u8 8) u20 20) u60 60) u84 84) u124 124)
  have u100 := (R (R (R (R (R Z5379 u20 20) u36 36) u60 60) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z5394 u20 20) u60 60) u84 84) u103 103) u124 124)
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u104 := (R u120 (R u100 (R u72 Z2075 72) 100) 120)
  have u14 := (R (R (R (R (R Z5085 u20 20) u60 60) u78 78) u84 84) u124 124)
  have u15 := (R (R (R (R (R Z5205 u20 20) u60 60) u79 79) u84 84) u124 124)
  have u32 := (R (R (R (R (R Z5370 u20 20) u60 60) u84 84) u96 96) u124 124)
  have u48 := (R (R (R (R (R Z5409 u20 20) u60 60) u84 84) u112 112) u124 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u30 := (R u32 (R u29 (R u14 Z1503 14) 29) 32)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u39 Z2384 39) 45) 48)
  have good : Claims4 f s11730 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z2116 109),Z3880,(R u1 Z3 1)⟩,⟨(R (R Z352 u79 79) u103 103),(R u113 Z2554 113),(R Z6014 u68 68),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1076 93),(R u113 Z2921 113),Z6546,(R u93 Z1076 93)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z3417,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z66 65),Z2199,(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),(R u65 Z66 65)⟩,⟨(R u76 Z499 76),(R u113 Z2604 113),Z6094,(R u76 Z499 76)⟩,⟨(R Z1147 u88 88),Z3038,(R Z6618 u104 104),(R Z1147 u88 88)⟩,⟨(R u93 Z1590 93),Z3505,(R u93 Z1590 93),(R u93 Z1590 93)⟩⟩,⟨⟨(R u65 Z125 65),(R u109 Z2321 109),(R (R Z5556 u60 60) u124 124),(R u65 Z125 65)⟩,⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z2757 u56 56),Z6198,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u93 Z1286 93),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6698 u64 64),(R u93 Z1286 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z3633,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨Z247,(R u113 Z2515 113),(R (R Z5815 u60 60) u124 124),Z247⟩,⟨(R (R Z933 u81 81) u84 84),(R u120 Z2815 120),Z6378,(R (R Z933 u81 81) u84 84)⟩,⟨Z1360,(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7543 u104 104),Z1360⟩,⟨Z1969,Z3793,Z1969,Z1969⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2146,(R (R Z5313 u20 20) u84 84),(R u65 Z19 65)⟩,⟨(R u1 Z408 1),(R u113 Z2558 113),Z6038,(R u1 Z408 1)⟩,⟨Z1095,Z2965,Z6562,Z1095⟩,⟨(R u93 Z1485 93),Z3451,(R u93 Z1485 93),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z70 65),(R Z2238 u108 108),Z5422,(R u65 Z70 65)⟩,⟨Z512,(R u113 Z2616 113),Z6118,Z512⟩,⟨(R u24 Z1155 24),Z3044,(R Z6634 u108 108),(R u24 Z1155 24)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3550,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u65 Z129 65),(R u109 Z2328 109),(R (R Z5585 u60 60) u124 124),(R u65 Z129 65)⟩,⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R u120 Z2763 120),(R Z6230 u64 64),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1307,Z3208,(R Z6951 u104 104),Z1307⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),Z3647,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩⟩,⟨⟨(R u72 Z276 72),(R u49 Z2525 49),(R (R Z5861 u60 60) u124 124),(R u72 Z276 72)⟩,⟨(R (R Z959 u17 17) u20 20),(R u120 Z2822 120),(R Z6398 u64 64),(R (R Z959 u17 17) u20 20)⟩,⟨Z1369,Z3323,Z1369,Z1369⟩,⟨(R Z1974 u104 104),Z3810,(R Z1974 u104 104),(R Z1974 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2182,(R (R Z5331 u20 20) u84 84),(R u1 Z36 1)⟩,⟨Z455,(R u49 Z2579 49),Z6062,Z455⟩,⟨(R u24 Z1108 24),Z2990,Z6582,(R u24 Z1108 24)⟩,⟨(R u93 Z1490 93),Z3460,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R Z5451 u60 60) u124 124),(R u1 Z90 1)⟩,⟨(R u76 Z542 76),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z6142 u108 108),(R u76 Z542 76)⟩,⟨(R Z1196 u88 88),Z3051,Z6658,(R Z1196 u88 88)⟩,⟨(R u100 Z1751 100),Z3591,(R u100 Z1751 100),(R u100 Z1751 100)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R u109 Z2420 109),(R (R Z5650 u60 60) u124 124),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R (R Z904 u17 17) u20 20),(R u120 Z2773 120),Z6270,(R (R Z904 u17 17) u20 20)⟩,⟨Z1327,(R (R Z3237 u31 31) u47 47),(R Z7493 u104 104),Z1327⟩,⟨(R u45 (R u39 Z1885 39) 45),Z3733,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩⟩,⟨⟨(R u72 Z289 72),(R u49 Z2529 49),(R Z5962 u68 68),(R u72 Z289 72)⟩,⟨Z982,(R u120 Z2871 120),(R Z6422 u108 108),Z982⟩,⟨Z1395,Z3351,Z1395,Z1395⟩,⟨(R u39 Z1984 39),Z3854,(R u39 Z1984 39),(R u39 Z1984 39)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2188 u108 108),(R (R Z5350 u20 20) u84 84),(R u1 Z40 1)⟩,⟨(R u14 Z478 14),(R u49 Z2590 49),Z6078,(R u14 Z478 14)⟩,⟨(R Z1142 u88 88),(R Z2996 u124 124),(R Z6598 u64 64),(R Z1142 u88 88)⟩,⟨(R u93 Z1499 93),Z3491,(R u93 Z1499 93),(R u93 Z1499 93)⟩⟩,⟨⟨(R u1 Z100 1),(R u109 Z2315 109),(R (R Z5496 u60 60) u124 124),(R u1 Z100 1)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u49 Z2682 49),Z6156,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u32 (R u24 Z1203 24) 32),(R u109 (R u93 Z3147 93) 109),Z6678,(R u32 (R u24 Z1203 24) 32)⟩,⟨(R Z1763 u97 97),Z3615,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R u49 Z2491 49),(R (R Z5706 u60 60) u124 124),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z927,Z2777,Z6362,Z927⟩,⟨Z1354,Z3260,(R (R Z7539 u104 104) u108 108),Z1354⟩,⟨Z1936,Z3759,Z1936,Z1936⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u113 Z2549 113),(R (R Z5998 u68 68) u104 104),(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R Z986 u81 81) u84 84),(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6442,(R (R Z986 u81 81) u84 84)⟩,⟨Z1410,Z3357,Z1410,Z1410⟩,⟨(R u48 (R u39 Z2032 39) 48),Z3874,(R u48 (R u39 Z2032 39) 48),(R u48 (R u39 Z2032 39) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z2122 109),Z3881,(R u1 Z5 1)⟩,⟨(R u80 (R u72 Z381 72) 80),(R u113 Z2555 113),(R (R Z6026 u64 64) u68 68),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1077 93),Z2942,Z6550,(R u93 Z1077 93)⟩,⟨(R u76 Z1442 76),Z3422,(R u76 Z1442 76),(R u76 Z1442 76)⟩⟩,⟨⟨(R u65 Z67 65),Z2209,(R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124),(R u65 Z67 65)⟩,⟨(R u76 Z500 76),(R u113 Z2605 113),(R Z6098 u64 64),(R u76 Z500 76)⟩,⟨Z1148,Z3041,(R Z6622 u104 104),Z1148⟩,⟨(R u93 Z1592 93),Z3545,(R u93 Z1592 93),(R u93 Z1592 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u109 Z2322 109),(R (R Z5569 u60 60) u124 124),(R u65 Z126 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z2758 u56 56),Z6210,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1287 93),Z3205,(R Z6706 u64 64),(R u93 Z1287 93)⟩,⟨(R u100 Z1847 100),Z3639,(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨(R u14 Z255 14),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5850 u60 60) u124 124),(R u14 Z255 14)⟩,⟨(R Z934 u81 81),(R u120 Z2817 120),Z6382,(R Z934 u81 81)⟩,⟨Z1363,Z3317,(R Z7544 u104 104),Z1363⟩,⟨(R Z1971 u104 104),Z3794,(R Z1971 u104 104),(R Z1971 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2150,(R (R Z5318 u20 20) u84 84),(R u65 Z24 65)⟩,⟨(R u1 Z414 1),Z2575,Z6046,(R u1 Z414 1)⟩,⟨(R u24 Z1098 24),Z2978,(R Z6566 u64 64),(R u24 Z1098 24)⟩,⟨(R u93 Z1486 93),Z3452,(R u93 Z1486 93),(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z71 65),(R Z2239 u108 108),(R (R Z5428 u60 60) u124 124),(R u65 Z71 65)⟩,⟨(R u15 Z531 15),(R u113 Z2617 113),Z6130,(R u15 Z531 15)⟩,⟨(R u24 Z1158 24),Z3045,(R Z6638 u108 108),(R u24 Z1158 24)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3555,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u65 Z130 65),(R u109 Z2360 109),(R (R Z5595 u60 60) u124 124),(R u65 Z130 65)⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z2768,Z6242,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1310,Z3209,(R Z7087 u104 104),Z1310⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),Z3649,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩⟩,⟨⟨(R u72 Z277 72),(R u49 Z2526 49),(R (R Z5872 u60 60) u124 124),(R u72 Z277 72)⟩,⟨(R (R Z960 u17 17) u20 20),(R Z2839 u103 103),Z6410,(R (R Z960 u17 17) u20 20)⟩,⟨Z1370,Z3337,Z1370,Z1370⟩,⟨Z1975,Z3811,Z1975,Z1975⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2183 u108 108),(R (R Z5334 u20 20) u84 84),(R u1 Z37 1)⟩,⟨Z459,(R u49 Z2587 49),Z6066,Z459⟩,⟨(R u24 Z1111 24),Z2991,Z6586,(R u24 Z1111 24)⟩,⟨(R u93 Z1491 93),Z3462,(R u93 Z1491 93),(R u93 Z1491 93)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R Z5478 u60 60) u124 124),(R u1 Z91 1)⟩,⟨(R u76 Z546 76),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6146,(R u76 Z546 76)⟩,⟨(R Z1197 u88 88),(R u45 (R u29 Z3115 29) 45),Z6662,(R Z1197 u88 88)⟩,⟨(R u100 Z1753 100),Z3595,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),(R (R Z5651 u60 60) u124 124),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R (R Z906 u17 17) u20 20),(R u120 Z2774 120),Z6274,(R (R Z906 u17 17) u20 20)⟩,⟨Z1348,Z3242,(R Z7514 u104 104),Z1348⟩,⟨(R u109 Z1905 109),Z3735,(R u109 Z1905 109),(R u109 Z1905 109)⟩⟩,⟨⟨(R Z298 u78 78),(R u49 Z2530 49),(R Z5974 u68 68),(R Z298 u78 78)⟩,⟨(R (R Z983 u81 81) u84 84),(R u120 Z2877 120),Z6426,(R (R Z983 u81 81) u84 84)⟩,⟨Z1406,Z3352,Z1406,Z1406⟩,⟨(R u39 Z1987 39),Z3866,(R u39 Z1987 39),(R u39 Z1987 39)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2189,(R (R Z5351 u20 20) u84 84),(R u1 Z41 1)⟩,⟨(R Z483 u12 12),(R u49 Z2591 49),Z6082,(R Z483 u12 12)⟩,⟨(R Z1143 u88 88),Z2999,(R Z6606 u104 104),(R Z1143 u88 88)⟩,⟨(R u93 Z1531 93),Z3495,(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩,⟨⟨(R u1 Z102 1),(R u109 Z2317 109),(R (R Z5506 u60 60) u124 124),(R u1 Z102 1)⟩,⟨(R u76 Z594 76),(R u113 Z2708 113),(R Z6166 u64 64),(R u76 Z594 76)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R u109 (R u93 Z3150 93) 109),Z6682,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z1765,Z3618,Z1765,Z1765⟩⟩,⟨⟨(R u1 Z195 1),(R u113 Z2506 113),(R (R Z5799 u60 60) u124 124),(R u1 Z195 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z2780,Z6366,(R (R Z930 u81 81) u84 84)⟩,⟨Z1356,Z3261,(R Z7540 u104 104),Z1356⟩,⟨Z1937,Z3762,Z1937,Z1937⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u113 Z2550 113),(R (R Z6002 u68 68) u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z988 u81 81),(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6510,(R Z988 u81 81)⟩,⟨Z1411,Z3359,Z1411,Z1411⟩,⟨(R u45 Z2084 45),Z3875,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2136,Z3882,(R u1 Z8 1)⟩,⟨(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R u113 Z2556 113),Z6030,(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104)⟩,⟨(R u93 Z1082 93),Z2946,Z6554,(R u93 Z1082 93)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31),Z3424,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31)⟩⟩,⟨⟨(R u65 Z68 65),Z2235,(R (R (R (R Z5416 u20 20) u60 60) u84 84) u124 124),(R u65 Z68 65)⟩,⟨(R u76 Z501 76),(R u113 Z2612 113),Z6106,(R u76 Z501 76)⟩,⟨(R u24 Z1152 24),Z3042,(R (R Z6626 u64 64) u104 104),(R u24 Z1152 24)⟩,⟨(R u93 Z1594 93),Z3546,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u109 Z2324 109),(R (R Z5574 u60 60) u124 124),(R u65 Z127 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z2760 u56 56),Z6214,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1292 93),Z3206,(R (R Z6798 u68 68) u104 104),(R u93 Z1292 93)⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),Z3641,(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩⟩,⟨⟨(R u14 Z267 14),(R u49 Z2523 49),(R (R Z5851 u60 60) u124 124),(R u14 Z267 14)⟩,⟨Z936,(R u120 Z2818 120),Z6383,Z936⟩,⟨Z1364,Z3319,(R (R Z7545 u64 64) u104 104),Z1364⟩,⟨(R Z1972 u104 104),Z3799,(R Z1972 u104 104),(R Z1972 u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z2151,(R (R Z5320 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u1 Z420 1),(R u49 Z2576 49),Z6050,(R u1 Z420 1)⟩,⟨(R u24 Z1099 24),Z2979,(R Z6570 u104 104),(R u24 Z1099 24)⟩,⟨(R u93 Z1487 93),Z3456,(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨Z88,(R Z2240 u108 108),Z5434,Z88⟩,⟨(R Z536 u12 12),(R (R (R Z2651 u20 20) u36 36) u56 56),Z6134,(R Z536 u12 12)⟩,⟨Z1193,(R Z3046 u124 124),(R (R Z6650 u64 64) u108 108),Z1193⟩,⟨(R (R Z1736 u33 33) u36 36),Z3586,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩⟩,⟨⟨(R Z139 u68 68),(R u109 Z2361 109),(R (R Z5622 u60 60) u124 124),(R Z139 u68 68)⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R u120 Z2771 120),Z6258,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1321,(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7207 u104 104),Z1321⟩,⟨Z1871,Z3651,Z1871,Z1871⟩⟩,⟨⟨(R u72 Z285 72),(R u49 Z2527 49),(R Z5954 u68 68),(R u72 Z285 72)⟩,⟨Z979,(R u120 Z2867 120),Z6414,Z979⟩,⟨Z1380,Z3339,Z1380,Z1380⟩,⟨(R Z1976 u104 104),Z3813,(R Z1976 u104 104),(R Z1976 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2184 u108 108),(R (R (R (R Z5337 u20 20) u60 60) u84 84) u124 124),(R u1 Z38 1)⟩,⟨(R u14 Z466 14),(R u49 Z2588 49),(R Z6070 u104 104),(R u14 Z466 14)⟩,⟨Z1114,(R Z2993 u124 124),Z6590,Z1114⟩,⟨(R u93 Z1493 93),Z3465,(R u93 Z1493 93),(R u93 Z1493 93)⟩⟩,⟨⟨(R u1 Z92 1),(R u109 Z2313 109),Z5480,(R u1 Z92 1)⟩,⟨(R u76 Z547 76),(R u120 (R u100 Z2660 100) 120),Z6150,(R u76 Z547 76)⟩,⟨(R Z1198 u88 88),(R u45 (R u29 Z3121 29) 45),Z6666,(R Z1198 u88 88)⟩,⟨(R u100 Z1754 100),Z3613,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),(R (R Z5677 u60 60) u124 124),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R Z907 u17 17) u20 20),(R u120 Z2775 120),Z6278,(R (R Z907 u17 17) u20 20)⟩,⟨Z1349,Z3258,(R Z7523 u104 104),Z1349⟩,⟨(R u109 Z1906 109),Z3756,(R u109 Z1906 109),(R u109 Z1906 109)⟩⟩,⟨⟨Z300,(R u49 Z2531 49),(R Z5978 u68 68),Z300⟩,⟨(R (R Z984 u81 81) u84 84),(R u120 (R Z2887 u104 104) 120),Z6430,(R (R Z984 u81 81) u84 84)⟩,⟨Z1407,Z3353,Z1407,Z1407⟩,⟨(R u39 Z1993 39),Z3868,(R u39 Z1993 39),(R u39 Z1993 39)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2197,(R (R (R (R Z5387 u20 20) u60 60) u84 84) u124 124),(R u1 Z44 1)⟩,⟨(R u76 Z488 76),(R u113 Z2602 113),Z6086,(R u76 Z488 76)⟩,⟨(R Z1144 u88 88),Z3018,(R Z6610 u104 104),(R Z1144 u88 88)⟩,⟨(R u93 Z1533 93),Z3498,(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩,⟨⟨(R u1 Z103 1),(R u109 Z2318 109),(R (R Z5507 u60 60) u124 124),(R u1 Z103 1)⟩,⟨(R u80 (R u76 Z597 76) 80),Z2731,Z6182,(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1278 u17 17),(R u109 (R u93 Z3151 93) 109),Z6690,(R Z1278 u17 17)⟩,⟨(R (R Z1789 u33 33) u36 36),Z3619,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 Z2507 113),(R (R Z5804 u60 60) u124 124),(R u1 Z200 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z2787,Z6368,(R (R Z931 u81 81) u84 84)⟩,⟨Z1357,Z3263,(R Z7541 u104 104),Z1357⟩,⟨Z1940,Z3763,Z1940,Z1940⟩⟩,⟨⟨(R u72 Z329 72),(R u113 Z2551 113),(R Z6006 u68 68),(R u72 Z329 72)⟩,⟨Z1042,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6534,Z1042⟩,⟨Z1413,Z3373,Z1413,Z1413⟩,⟨(R u109 Z2110 109),Z3878,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2140,Z3885,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z406,(R u113 Z2557 113),Z6034,Z406⟩,⟨(R u93 Z1083 93),Z2952,Z6558,(R u93 Z1083 93)⟩,⟨(R u93 Z1484 93),Z3427,(R u93 Z1484 93),(R u93 Z1484 93)⟩⟩,⟨⟨(R u65 Z69 65),(R Z2236 u108 108),(R (R Z5417 u20 20) u84 84),(R u65 Z69 65)⟩,⟨(R Z510 u78 78),(R u113 Z2614 113),Z6114,(R Z510 u78 78)⟩,⟨(R u24 Z1154 24),Z3043,(R Z6630 u108 108),(R u24 Z1154 24)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z3547,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u65 Z128 65),(R u109 Z2326 109),(R (R Z5584 u60 60) u124 124),(R u65 Z128 65)⟩,⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R u120 Z2762 120),Z6218,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1293 93),Z3207,(R Z6801 u68 68),(R u93 Z1293 93)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z3642,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩⟩,⟨⟨(R Z270 u8 8),(R u49 Z2524 49),(R (R Z5860 u60 60) u124 124),(R Z270 u8 8)⟩,⟨(R (R Z957 u17 17) u20 20),(R u120 Z2820 120),Z6386,(R (R Z957 u17 17) u20 20)⟩,⟨Z1368,Z3320,Z1368,Z1368⟩,⟨(R Z1973 u104 104),Z3800,(R Z1973 u104 104),(R Z1973 u104 104)⟩⟩⟩,⟨⟨⟨Z35,Z2152,(R (R Z5326 u20 20) u84 84),Z35⟩,⟨(R u65 Z434 65),(R u49 Z2578 49),Z6058,(R u65 Z434 65)⟩,⟨(R u24 Z1107 24),Z2989,Z6578,(R u24 Z1107 24)⟩,⟨(R u93 Z1489 93),Z3458,(R u93 Z1489 93),(R u93 Z1489 93)⟩⟩,⟨⟨(R u1 Z89 1),(R u48 Z2243 48),(R (R Z5440 u60 60) u124 124),(R u1 Z89 1)⟩,⟨(R u76 Z541 76),(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z6138 u104 104),(R u76 Z541 76)⟩,⟨(R Z1195 u88 88),(R Z3049 u124 124),Z6654,(R Z1195 u88 88)⟩,⟨(R u100 Z1749 100),Z3589,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u109 Z2363 109),(R (R Z5635 u60 60) u124 124),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z883,(R u120 Z2772 120),(R Z6262 u104 104),Z883⟩,⟨Z1323,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7312 u104 104),Z1323⟩,⟨(R u45 (R u39 Z1873 39) 45),Z3732,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩⟩,⟨⟨(R u72 Z286 72),(R u49 Z2528 49),(R Z5958 u68 68),(R u72 Z286 72)⟩,⟨Z980,(R u120 Z2868 120),(R Z6418 u104 104),Z980⟩,⟨Z1394,Z3341,Z1394,Z1394⟩,⟨(R u39 Z1983 39),Z3823,(R u39 Z1983 39),(R u39 Z1983 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2186 u108 108),(R (R Z5343 u20 20) u84 84),(R u1 Z39 1)⟩,⟨(R u14 Z477 14),(R u49 Z2589 49),(R Z6074 u108 108),(R u14 Z477 14)⟩,⟨Z1140,(R Z2994 u124 124),Z6594,Z1140⟩,⟨(R u93 Z1496 93),Z3489,(R u93 Z1496 93),(R u93 Z1496 93)⟩⟩,⟨⟨(R u1 Z99 1),(R u109 Z2314 109),(R (R Z5491 u60 60) u124 124),(R u1 Z99 1)⟩,⟨(R u76 Z548 76),(R u120 (R u100 Z2666 100) 120),Z6154,(R u76 Z548 76)⟩,⟨(R Z1199 u88 88),(R u109 (R u93 Z3141 93) 109),(R Z6670 u64 64),(R Z1199 u88 88)⟩,⟨Z1756,Z3614,Z1756,Z1756⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R u49 Z2490 49),(R (R Z5705 u60 60) u124 124),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z926,(R u120 Z2776 120),Z6350,Z926⟩,⟨Z1353,Z3259,(R Z7531 u104 104),Z1353⟩,⟨Z1924,Z3758,Z1924,Z1924⟩⟩,⟨⟨(R u15 Z314 15),(R u49 Z2532 49),(R Z5990 u68 68),(R u15 Z314 15)⟩,⟨(R (R Z985 u81 81) u84 84),(R u120 (R Z2888 u88 88) 120),Z6434,(R (R Z985 u81 81) u84 84)⟩,⟨Z1409,Z3355,Z1409,Z1409⟩,⟨(R u39 Z1996 39),Z3873,(R u39 Z1996 39),(R u39 Z1996 39)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2198,(R (R (R (R Z5400 u20 20) u60 60) u84 84) u124 124),(R u1 Z45 1)⟩,⟨(R u76 Z489 76),(R u113 Z2603 113),Z6090,(R u76 Z489 76)⟩,⟨(R Z1145 u88 88),Z3037,(R Z6614 u104 104),(R Z1145 u88 88)⟩,⟨(R u93 Z1535 93),Z3501,(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩,⟨⟨(R u1 Z104 1),(R u109 Z2319 109),(R (R Z5529 u60 60) u124 124),(R u1 Z104 1)⟩,⟨(R u80 (R u76 Z603 76) 80),Z2734,Z6194,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1281 93),(R (R (R Z3181 u30 30) u46 46) u64 64),Z6694,(R u93 Z1281 93)⟩,⟨(R u100 Z1800 100),Z3620,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨Z244,(R u113 Z2512 113),(R (R Z5814 u60 60) u124 124),Z244⟩,⟨(R (R Z932 u81 81) u84 84),(R u39 Z2807 39),(R Z6371 u104 104),(R (R Z932 u81 81) u84 84)⟩,⟨Z1359,(R u120 Z3292 120),(R Z7542 u104 104),Z1359⟩,⟨Z1943,Z3764,Z1943,Z1943⟩⟩,⟨⟨(R u72 Z332 72),(R u113 Z2553 113),(R Z6010 u68 68),(R u72 Z332 72)⟩,⟨(R u93 Z1070 93),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6538 u104 104),(R u93 Z1070 93)⟩,⟨(R u32 Z1414 32),Z3375,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2115 109),Z3879,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11730 ok11730)
