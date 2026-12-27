import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691805772) (lf 936838887815807012) (lf 57349)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716052) (lf 7896161338824648720460) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69826975031351) (lf 1107999867945271376) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11342520453) (lf 1135014320159031342) (lf 7674737348549831868472) (lf 11342520453)) (node (lf 135802505322663) (lf 16107962464) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 1130485979237498892) (lf 14832738461) (lf 14832738461)) (node (lf 8523620417) (lf 8560181037701221892104) (lf 8523620417) (lf 8523620417))) (node (node (lf 954862087049461892) (lf 1144026466477916236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 139654084231294) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 8560027918612425900046) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 7896017197248293535772) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1080976072835170356) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 114359611818032) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244397) (lf 6125057705276382412822) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335435) (lf 16912449603) (lf 1098997067341004836) (lf 1335435)) (node (lf 167130062790702) (lf 12214403126) (lf 167130062790702) (lf 167130062790702)) (node (lf 9076770979996205891734) (lf 1135039061720793172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 1071986464089030764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13758472325) (lf 878307492667850806) (lf 1044949469739221060) (lf 13758472325)) (node (lf 12416639157) (lf 864786797241565230) (lf 12416639157) (lf 12416639157)) (node (lf 15101321425) (lf 1107970729880502284) (lf 15101321425) (lf 15101321425)) (node (lf 3227913) (lf 9076842994153359736840) (lf 3227913) (lf 3227913))) (node (node (lf 3825393673) (lf 1008923970718318659) (lf 3825393673) (lf 3825393673)) (node (lf 1581121) (lf 94563235069996) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 6051207677487115059220) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 7822338307344378200092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 1144014369366540342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 936849887965347896) (lf 140203773485231) (lf 140203773485231)) (node (lf 3449251) (lf 1062931982679670806) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 138549740724348) (lf 8707800042780114944038) (lf 9463472261)) (node (lf 64325255864341) (lf 138551351017536) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 698139315229851656) (lf 1810635) (lf 1810635)) (node (lf 135256306548920) (lf 972858892499451912) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14026924173) (lf 107215269249088) (lf 8707800060372300988486) (lf 14026924173)) (node (lf 1548443) (lf 918834390816620598) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130517865209397262) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 9002749775282748817420) (lf 3375389) (lf 3375389))) (node (node (lf 10537312397) (lf 1144052854756982908) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 819750794525327406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 118758262923300) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342673) (lf 972868788909555732) (lf 3342673) (lf 3342673))) (node (node (lf 1044936279962452104) (lf 11678318638) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1513254010252525640) (lf 7896125303430559924288) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 132507124957392) (lf 16846094404) (lf 132507124957392) (lf 132507124957392)) (node (lf 10469531676) (lf 972886381230080022) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 4764917767) (lf 1008900885470511148) (lf 1044943972181000240) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 1130517864806744072) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 118756382998536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220629) (lf 10939383880) (lf 1098997070293794896) (lf 1220629)) (node (lf 4362575901) (lf 117659019165768) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 85222083821588) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1044953870201847820) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 138548935098396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 963865983540903982) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 1044926383417786406) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3318163) (lf 1044916484390289428) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651596) (lf 105564659515436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 9298122889031309770816) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 1130531063107223622) (lf 16443662549) (lf 16443662549)) (node (lf 1144021518205829148) (lf 9076545771971115532324) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 548871) (lf 14227767363) (lf 972886382169604132) (lf 548871)) (node (lf 131403384938639) (lf 139649654702126) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 1080981572004003916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113039213249465437307715638) (lf 138004548747372) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 13624254603) (lf 878307492533633076) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 17047617662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 828747552983023628) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 972891877848776712) (lf 3162371) (lf 3162371))) (node (node (lf 3691175955) (lf 117653516173379) (lf 3691175955) (lf 3691175955)) (node (lf 4362592303) (lf 7527055302971760164908) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 1130504671606538262) (lf 7986864231) (lf 7986864231)) (node (lf 3277113) (lf 828740400520232974) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912192639614982) (lf 8264961085922410414108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458639373) (lf 9371900851529957670964) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298226494919463764140) (lf 138004279394352) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244399) (lf 7305649325995941199894) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 17047249022) (lf 828753594659766310) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 117659958689846) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 9372081014206750490710) (lf 14564384981) (lf 14564384981)) (node (lf 16577896681) (lf 1108015261108060268) (lf 16577896681) (lf 16577896681))) (node (node (lf 112711552835717) (lf 100060793167926) (lf 1107999865461932100) (lf 112711552835717)) (node (lf 106115288703145) (lf 954858789789138990) (lf 106115288703145) (lf 106115288703145)) (node (lf 1013431976714764496) (lf 738675560569667598) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195149) (lf 666609715228344332) (lf 3195149) (lf 3195149))) (node (node (lf 153935386165256) (lf 131956429054048) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953559225) (lf 7822338316140471222316) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 1130534358420930582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 675621312529612820) (lf 3211591) (lf 3211591))) (node (node (lf 101716168335497) (lf 963856087936253980) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523106831) (lf 963870381587415094) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 1044936279022436408) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3391869) (lf 7305739397988488773654) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 783720896249823267) (lf 9076861025044543668262) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 14227767368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 6789077433839769534472) (lf 2056315) (lf 2056315))) (node (node (lf 1155209) (lf 963875879145463872) (lf 1044953874094161990) (lf 1155209)) (node (lf 1564827) (lf 1008906383364194358) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1062934733740933134) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 118756651433996) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 94568469331996) (lf 1581213) (lf 1581213)) (node (lf 47834058006599) (lf 864786790799114286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227)) (node (lf 3473749) (lf 118757188304916) (lf 3473749) (lf 3473749))) (node (node (lf 11611234443) (lf 1376328) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 954868679756595264) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 138004547862596) (lf 16577896691) (lf 16577896691)) (node (lf 864780749122306076) (lf 9002902903167637831702) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 11208302727) (lf 1144008871808360492) (lf 1062963868517138480) (lf 11208302727)) (node (lf 31339772698647) (lf 1966158) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 1130531058946473992) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 972878683709046792) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5704491029) (lf 138551552344136) (lf 9076843033735778336848) (lf 5704491029)) (node (lf 8389107765) (lf 139649252048968) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 6051198666989325418510) (lf 3457325) (lf 3457325))) (node (node (lf 95119098552453) (lf 918826693429919772) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 1130534359494672422) (lf 132507057873069) (lf 132507057873069)) (node (lf 3514795) (lf 8560181044298291658772) (lf 3514795) (lf 3514795))) (node (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 1144046259633373248) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549861) (lf 1130534361642156102) (lf 16980549861) (lf 16980549861)) (node (lf 13087637548) (lf 936838887815643172) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 9076689887159191650340) (lf 1204357)) (node (lf 1071961176664260750) (lf 12080234548) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 1062977065811017832) (lf 17114783975) (lf 17114783975))) (node (node (lf 42333143932939) (lf 131953476263988) (lf 9076861034940148318264) (lf 42333143932939)) (node (lf 1515577) (lf 918828893258481708) (lf 1515577) (lf 1515577)) (node (lf 8523604047) (lf 1130512367516958732) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 9002947931467330224136) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 139651063988302) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 1044913185855406094) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947084) (lf 1135039059573309492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 138004682096688) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195253) (lf 747680006079299606) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2483101701) (lf 107215269986368) (lf 891803990382641190) (lf 2483101701)) (node (lf 16308953267) (lf 139650191573046) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 90170356359204) (lf 761939) (lf 761939)) (node (lf 16577798329) (lf 1108016360619688046) (lf 16577798329) (lf 16577798329))) (node (node (lf 1216014781350232070) (lf 131953610481718) (lf 134154915053636) (lf 1216014781350232070)) (node (lf 864792845495992488) (lf 1144009974139043886) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 827427) (lf 137998239137806) (lf 827427) (lf 827427)) (node (lf 3162383) (lf 6051207673089068548108) (lf 3162383) (lf 3162383))) (node (node (lf 1286299) (lf 1144037461594194016) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 131952938696748) (lf 614467) (lf 614467)) (node (lf 1621353597059760200) (lf 90170355744804) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391821) (lf 8559964871516177481748) (lf 3391821) (lf 3391821))) (node (node (lf 128105521160357) (lf 1080980469271134236) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197523471) (lf 8265096208204882935862) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107241) (lf 1071957876786708536) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539325) (lf 936831191234412566) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1006706695) (lf 819749701120606252) (lf 1071957873766367280) (lf 1006706695)) (node (lf 101716973625493) (lf 16912449608) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 137997836484616) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 972859992011096072) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 131954280783936) (lf 1108004268877463622) (lf 1204243)) (node (lf 2056371) (lf 963875884648546368) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1107970730014720014) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 118756651597836) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 105563585773596) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 9371810776238875213870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 91269867536422) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 7305739396888977145876) (lf 3408215) (lf 3408215))) (node (node (lf 8633859947400709554314) (lf 14362673238) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 1144019866924728384) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 138005084799044) (lf 16577880243) (lf 16577880243)) (node (lf 107212853329948) (lf 1044953870872936470) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 13355835527) (lf 107214061240366) (lf 135254426697776) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 123159530176596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305045) (lf 1130534357481406472) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 936823494653018120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117108525670547) (lf 112163272900684) (lf 1071984269159415912) (lf 117108525670547)) (node (lf 12953559221) (lf 138549740404814) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1044920335634071572) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 675618012652552206) (lf 3244337) (lf 3244337))) (node (node (lf 125905424130181) (lf 7527046286976412385308) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 1130538757541249062) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342691) (lf 8781587009179482718228) (lf 3342691) (lf 3342691))) (node (node (lf 1062952877763674252) (lf 139649520484396) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262509764628) (lf 1008918473160097864) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443547829) (lf 1130538759688732742) (lf 16443547829) (lf 16443547829)) (node (lf 12215148598) (lf 1098968476816900132) (lf 12215148598) (lf 12215148598))))) (node (node (node (node (lf 1204359) (lf 1966243) (lf 8781587017975575740452) (lf 1204359)) (node (lf 1369129474381430828) (lf 16107601972) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116066455) (lf 9298122900026426048596) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1099005862830047336) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797112474035109892) (lf 1144013269854871604) (lf 1062958370958917700) (lf 9887797112474035109892)) (node (lf 4362543157) (lf 131952939434028) (lf 4362543157) (lf 4362543157)) (node (lf 139653010940118) (lf 1044920335097200652) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 1071975467697684488) (lf 3514795) (lf 3514795))) (node (node (lf 117659959222406) (lf 131955624009812) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819292335) (lf 1080969475228434476) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 1130517865746268182) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 8707800029585975410702) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 954848888547246108) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 9371810780636921724982) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090799) (lf 101165472186424) (lf 132507192090799) (lf 132507192090799)) (node (lf 3252619) (lf 82467935879190) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 13087604814) (lf 972886382303821862) (lf 4630618117)) (node (lf 64325255864371) (lf 116561118134336) (lf 64325255864371) (lf 64325255864371)) (node (lf 679963) (lf 698134917183275016) (lf 679963) (lf 679963)) (node (lf 16443449529) (lf 666607514862911496) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745222791) (lf 1135007169977540662) (lf 1108013059601662020) (lf 11745222791)) (node (lf 94905178124558540946620442) (lf 954862088324022324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942147) (lf 137998239301646) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 7305649320498383061004) (lf 3375385) (lf 3375385))) (node (node (lf 10478164980977407000588) (lf 138554572824700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 1144046258291195948) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 1130512369127571492) (lf 16175145191) (lf 16175145191)) (node (lf 3408207) (lf 7305649324896429572116) (lf 3408207) (lf 3408207))) (node (node (lf 1044936279962468516) (lf 1135039057962696732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523156041) (lf 918839882200711232) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587536) (lf 138001997414468) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3506559) (lf 1071939182068793366) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1543626759) (lf 107213927022636) (lf 14496071728) (lf 1543626759)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 137997836648456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 972868788104249352) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 1144019866924638272) (lf 9076861042636729712710) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 1144019869743693888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 738675560972320788) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 972891878117212172) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 126457193447558) (lf 131953072865326) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 936839992360697894) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 9002839851673342902292) (lf 3391835) (lf 3391835))) (node (node (lf 59926672416805) (lf 17047027838) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 9298113881832055013440) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798484) (lf 1130517868967493702) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 131954482839580) (lf 7305658340891777351716) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 7305658333200028598407) (lf 107214061289518) (lf 118759604387896) (lf 7305658333200028598407)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1130538755527983112) (lf 14832804045) (lf 14832804045)) (node (lf 1148555359906676926) (lf 1098953083654275080) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117110136348821) (lf 1008918473160097859) (lf 9076870070726705397868) (lf 117110136348821)) (node (lf 12685058221) (lf 131956429095008) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 738668408778031118) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113757855906) (lf 783712102304301084) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772246155) (lf 98961281581108) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 16844881968) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260777) (lf 1071975468502990868) (lf 3260777) (lf 3260777))) (node (node (lf 61026184060967) (lf 11677532206) (lf 61026184060967) (lf 61026184060967)) (node (lf 990910679573217428) (lf 139646433083464) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664330421) (lf 1130531063778312272) (lf 139104664330421) (lf 139104664330421)) (node (lf 1335368) (lf 972878685588095012) (lf 1335368) (lf 1335368)))))) (node (node (node (node (node (lf 155653) (lf 639043) (lf 118758262210596) (lf 155653)) (node (lf 91277957943850287122169894) (lf 123156980039726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 127557845606504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 92368171745412) (lf 819754099167117364) (lf 972886383511781432) (lf 92368171745412)) (node (lf 135801968320663) (lf 138553498501216) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 738675560435449868) (lf 16980353181) (lf 16980353181)) (node (lf 8389402689) (lf 8707754990291166740488) (lf 8389402689) (lf 8389402689))) (node (node (lf 7822230220957683957892) (lf 1144026463994478659) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 1144052855092527228) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 1130494776001740822) (lf 7986815079) (lf 7986815079)) (node (lf 3408183) (lf 9002749776382260445198) (lf 3408183) (lf 3408183))) (node (node (lf 10846928735012479320070) (lf 8264952078723155656732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162629) (lf 963869282075787316) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 14496784432) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309933) (lf 738672805482364950) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1108004266595762212) (lf 1597579)) (node (lf 167130062790700) (lf 112162400469046) (lf 167130062790700) (lf 167130062790700)) (node (lf 9076798002144061472918) (lf 1144046260975550548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 1099008061853302892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11611119757) (lf 100066497462326) (lf 1062963868517138500) (lf 11611119757)) (node (lf 106115288719529) (lf 95668786495534) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305049) (lf 698139315632504846) (lf 15101305049) (lf 15101305049)) (node (lf 3293449) (lf 9076861008551869251592) (lf 3293449) (lf 3293449))) (node (node (lf 3825377289) (lf 1008923977362178134) (lf 3825377289) (lf 3825377289)) (node (lf 4362543153) (lf 1008900880974020652) (lf 4362543153) (lf 4362543153)) (node (lf 16577781959) (lf 1062934734277804054) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 6124994653782087483412) (lf 3293509) (lf 3293509))) (node (node (lf 101716168335525) (lf 8265060165114212745244) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097464460) (lf 7822338321638029361206) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 1130517868027969592) (lf 140203773452463) (lf 140203773452463)) (node (lf 3187075) (lf 1071939182068629526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 138551552704636) (lf 1044953871946678310) (lf 10000343173)) (node (lf 64324987297813) (lf 139650862661696) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413)) (node (lf 1108019664322756792) (lf 8559955857719852957704) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1171593) (lf 954868679756505152) (lf 8781587036667273412678) (lf 1171593)) (node (lf 2056381) (lf 100066833055798) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 118757658837006) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 828739301008605196) (lf 3391773) (lf 3391773))) (node (node (lf 12684861589) (lf 1144052852273938499) (lf 12684861589) (lf 12684861589)) (node (lf 97926681115941660810297348) (lf 819750794927980590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 1044925283906158628) (lf 15638241449) (lf 15638241449)) (node (lf 3375445) (lf 828743699055116308) (lf 3375445) (lf 3375445))) (node (node (lf 1400875) (lf 12080971828) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076940) (lf 8265060184905422045248) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132506990739664) (lf 127553751547972) (lf 132506990739664) (lf 132506990739664)) (node (lf 13087506460) (lf 8560181045397803286550) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 4765048839) (lf 131952939393068) (lf 1062958370958917680) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 14227767374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 118757658787848) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 828737102790721544) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1946329107) (lf 13086867528) (lf 1108004269548552272) (lf 1946329107)) (node (lf 8389140541) (lf 123156577386568) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 137998641954836) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1062968268711362572) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 139648446742556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 131953072914478) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944442740780) (lf 1130531060959739942) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3375457) (lf 1107966880113000468) (lf 3375457) (lf 3375457))) (node (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 46734814781461) (lf 9371909865326282195008) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 1062958374113345606) (lf 16443662517) (lf 16443662517)) (node (lf 1376419) (lf 828752495148138532) (lf 1376419) (lf 1376419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228676692) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 100067638165556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 9298122895628379537484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783987) (lf 130856380489838) (lf 17114783987) (lf 17114783987))) (node (node (lf 7453250302387237781643) (lf 107214463893556) (lf 8707800052675719594040) (lf 7453250302387237781643)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 85221546950668) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 8560226073697495678984) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 123158389325902) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 783720898397323308) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 85222218039318) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 118756785651726) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 7527136358968959959068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 1080981570393391156) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 129752774836272) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3285391) (lf 7674584207470803320854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 94569275613228) (lf 118758396264486) (lf 1089541)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 1144052859924365436) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 1108015258960576620) (lf 16577896665) (lf 16577896665))) (node (node (lf 7527046286980775231620) (lf 954863182198366262) (lf 127557845188676) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 1008901985317683246) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 747682759824424974) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301))) (node (node (lf 153935386148872) (lf 131956429316192) (lf 153935386148872) (lf 153935386148872)) (node (lf 106115624304824) (lf 1080976072298299436) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1130537656955863062) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 7305586274501646270484) (lf 3227975) (lf 3227975))) (node (node (lf 128105521160359) (lf 131951864954908) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806735) (lf 1008906378532208694) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374702) (lf 1130531062167699512) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3416479) (lf 7674674279463350894614) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 936849882931986480) (lf 11074183301)) (node (lf 101716973740197) (lf 14362001480) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056415) (lf 747682759421771784) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 675614715459846152) (lf 1024123) (lf 1024123))) (node (node (lf 1712269) (lf 963877535526600768) (lf 1062968272603676742) (lf 1712269)) (node (lf 2056383) (lf 105564391145536) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1071941932995690510) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1098955282677366796) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 95667980976156) (lf 1843357) (lf 1843357)) (node (lf 98530627489893313900199942) (lf 7822284274044454305838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 91269867372582) (lf 7449976939) (lf 7449976939)) (node (lf 3490133) (lf 1044916484390125588) (lf 3490133) (lf 3490133))) (node (node (lf 15772000427) (lf 13691584588) (lf 15772000427) (lf 15772000427)) (node (lf 16174948557) (lf 963875879145553984) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 130852286480452) (lf 16443662547) (lf 16443662547)) (node (lf 878307490923020316) (lf 9076689879462610255894) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 127557845188656) (lf 13355786375)) (node (lf 65424767508519) (lf 16912449614) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 1062934733338279944) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 8560117987306438590472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5704687637) (lf 139646433034307) (lf 8781713142954398154832) (lf 5704687637)) (node (lf 4094009373) (lf 131955086917708) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130517865612050452) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7674512145478718750734) (lf 3359023) (lf 3359023))) (node (node (lf 125905692598437) (lf 954855490448949276) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 7896026217641687826484) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 1098969578946330662) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539297) (lf 8781541973183208931348) (lf 3539297) (lf 3539297))) (node (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544200348022960848916) (lf 9372081002112122585152) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549845) (lf 1098987171132375110) (lf 16980549845) (lf 16980549845)) (node (lf 12080930868) (lf 118758262046756) (lf 12080930868) (lf 12080930868))))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 972891879727824932) (lf 1335429)) (node (lf 1071961176664227982) (lf 116560312827956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 9372081008709192351820) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 1130533264412213352) (lf 17114783959) (lf 17114783959))) (node (node (lf 42334217674757) (lf 131954483036212) (lf 936857579513495620) (lf 42334217674757)) (node (lf 35737953558581) (lf 94569274916908) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 936833944040112140) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 9076734907762302648328) (lf 3293443) (lf 3293443))) (node (node (lf 117657878806662) (lf 963886874261880899) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953575607) (lf 1080962878158569516) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 936831191234076694) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 972886380693209102) (lf 3408193) (lf 3408193))) (node (node (lf 127005875314855) (lf 9371810766343270563868) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939107644646129676) (lf 8265006136212335362102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538450182190) (lf 134150821412912) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3277173) (lf 972868789043773462) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630585349) (lf 11274879011) (lf 936839987327434790) (lf 4630585349)) (node (lf 16308920467) (lf 12885491776) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 10402881604) (lf 761931) (lf 761931)) (node (lf 16577667257) (lf 972855593964519432) (lf 16577667257) (lf 16577667257))) (node (node (lf 9961593105863866925062) (lf 131953609695286) (lf 135254426697796) (lf 9961593105863866925062)) (node (lf 1007677) (lf 819754099502661684) (lf 1007677) (lf 1007677)) (node (lf 876647) (lf 828747553117241358) (lf 876647) (lf 876647)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 1144037459110920259) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 1080980470344876076) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 828752501791981604) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440973) (lf 6125057704176870785044) (lf 3440973) (lf 3440973))) (node (node (lf 128104447385737) (lf 9298113862040845713436) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 9298113876334496874550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107217) (lf 1130534360702631992) (lf 132507192107217) (lf 132507192107217)) (node (lf 3359103) (lf 118757322686486) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1543577607) (lf 864785697394393132) (lf 1107986671322202160) (lf 1543577607)) (node (lf 134702591025317) (lf 17046683720) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 828747552714588168) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 8559964864919107715080) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 131954483134528) (lf 8707908146763358076998) (lf 1543675923)) (node (lf 1400987) (lf 1008911880922333248) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1130538755930636302) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1044912086343778316) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 10469572636) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 918829986596061230) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 137999849914406) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 7674674278363839266836) (lf 3424599) (lf 3424599))) (node (node (lf 1417261) (lf 15033761888) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 7896161332227578953792) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 135250333057092) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 954852741669879836) (lf 9076861016248450646038) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 11208417415) (lf 918829992434565166) (lf 1108015258624950320) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 16107864148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 1098963530357309448) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 118756383162376) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117110136283283) (lf 954875276826345539) (lf 1108013066178445416) (lf 117110136283283)) (node (lf 12953559213) (lf 1135023665605214292) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130531059751780372) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 8781325797102559870990) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499013) (lf 1080958479038251036) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 1080969475765305396) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 101165472088112) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178857) (lf 9002947938064399990804) (lf 3178857) (lf 3178857))) (node (node (lf 1062952877763625100) (lf 98967723868206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 131955086164040) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443416757) (lf 118761215713360) (lf 16443416757) (lf 16443416757)) (node (lf 12886237248) (lf 828752495953510436) (lf 12886237248) (lf 12886237248))))) (node (node (node (node (lf 1335431) (lf 1966147) (lf 9002947946860493013028) (lf 1335431)) (node (lf 1369129474381430828) (lf 138550545711156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798002144061571270) (lf 9371909876321398472788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1130537662458789992) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797121270128132100) (lf 1144021519816441908) (lf 1098987168514752580) (lf 9887797121270128132100)) (node (lf 1405158271937331252) (lf 1144008874627416108) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1843297) (lf 1062934733606715404) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1098997065461956616) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 1144030862041055299) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 9298023798844391161900) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 118757658902550) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1044953870336065550) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 1008892084880998428) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472298815690) (lf 100060793208886) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735783) (lf 138001057873976) (lf 140203907735783) (lf 140203907735783)) (node (lf 3277175) (lf 891795194289455126) (lf 3277175) (lf 3277175)))) (node (node (node (lf 2483200005) (lf 123156577935456) (lf 8560181054193896308774) (lf 2483200005)) (node (lf 64324987412517) (lf 117660629778496) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 1130480481410842632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 15638143161) (lf 666607516205088776) (lf 15638143161) (lf 15638143161))) (node (node (lf 95667109314694) (lf 107215269199936) (lf 1108015258624950340) (lf 95667109314694)) (node (lf 1564861) (lf 963869287578779700) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 891797947900542990) (lf 942115) (lf 942115)) (node (lf 3408153) (lf 7674584201973245181964) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020038606868) (lf 139654084190334) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 9372080991117006307372) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 936838887815544859) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178833) (lf 7674584206371291693076) (lf 3178833) (lf 3178833))) (node (node (lf 1044928033423917192) (lf 1144046257217454108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412365) (lf 105558351347776) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990184) (lf 114359611818052) (lf 132507124990184) (lf 132507124990184)) (node (lf 3244417) (lf 1098960780235669526) (lf 3244417) (lf 3244417)))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 127550328700976) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 74771354484744) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1144021520621748288) (lf 1044953874765250640) (lf 12013723795)) (node (lf 1548349) (lf 112161460944968) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 747682760227078164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 8560226075896518934540) (lf 3211559) (lf 3211559))) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1144009971320029230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478797) (lf 1130517866820010022) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440987) (lf 891794094777991188) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416781) (lf 95669054717996) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 9371900858127027437632) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 118760544624710) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 1134996726765027356) (lf 7674593222366639472676) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 1122313) (lf 1008901984982138926) (lf 1044936275599589432) (lf 1122313)) (node (lf 135802102669479) (lf 16107880534) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 698136016963354636) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 1107960283043233800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810733704834072708) (lf 131955086876748) (lf 9076897092324469669996) (lf 810733704834072708)) (node (lf 12685058205) (lf 1135030262674980960) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 7305649321597894688782) (lf 3424565) (lf 3424565))) (node (node (lf 8412490009117514285188) (lf 1080959578549895196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053954476615417994) (lf 954862082686779444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 108856349163547) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309929) (lf 1098997066267262996) (lf 3309929) (lf 3309929))) (node (node (lf 61026184060943) (lf 112161863598126) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 963886874261880904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 1062963871671484496) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 1597512) (lf 8560118002699601379364) (lf 1597512) (lf 1597512)))))) (node (node (node (node (node (lf 286725) (lf 1597518) (lf 1044925280483311652) (lf 286725)) (node (lf 131403384971431) (lf 16107552814) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426780905495) (lf 1080980472492359756) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 138004280311912) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1006739467) (lf 819754092724666420) (lf 8560181064089500958776) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 747682759690207244) (lf 1826911) (lf 1826911)) (node (lf 211114689036352) (lf 9002902895471056437256) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 954862087519248516) (lf 1144026468625399884) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 85222217875478) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 9076536752677232869390) (lf 3522871) (lf 3522871))) (node (node (lf 10847144912193109418018) (lf 9371756723147742019612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388872717) (lf 7896161325630509187124) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 16846094384) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342701) (lf 6789140491931134230550) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335443) (lf 17046986878) (lf 9076843009546522525732) (lf 1335443)) (node (lf 1466419) (lf 12214452278) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1135039061855010902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13758603405) (lf 100060390514742) (lf 1071971067906097220) (lf 13758603405)) (node (lf 12953526455) (lf 918829992770109486) (lf 12953526455) (lf 12953526455)) (node (lf 15101305041) (lf 698140415144149006) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 6051171644292049518604) (lf 3326217) (lf 3326217))) (node (node (lf 153933104447496) (lf 131955757334595) (lf 153933104447496) (lf 153933104447496)) (node (lf 11806208975238779568176) (lf 131952938647596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 1130533258909286422) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 675621311187435540) (lf 3342661) (lf 3342661))) (node (node (lf 92919941079177) (lf 1080976071224557596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298815628) (lf 7896125297933001785398) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1144046262788374758) (lf 118759605100600) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3219847) (lf 1107967979624464406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 139649252352126) (lf 1071975469710950438) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 13690830920) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810587) (lf 698140414741495816) (lf 1810587) (lf 1810587)) (node (lf 135255501242552) (lf 8781316786604770230280) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14026924169) (lf 954870336271843392) (lf 9002947965552190685254) (lf 14026924169)) (node (lf 1564851) (lf 954863187835650102) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 891789696731316236) (lf 3440925) (lf 3440925))) (node (node (lf 14832345237) (lf 1144052856904466556) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145129) (lf 1062939682415673380) (lf 16175145129) (lf 16175145129)) (node (lf 3391829) (lf 81368424251412) (lf 3391829) (lf 3391829))) (node (node (lf 3154485291) (lf 12215189558) (lf 3154485291) (lf 3154485291)) (node (lf 1513262256791076936) (lf 9298077853035035983936) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1990771) (lf 138004279394372) (lf 1990771) (lf 1990771)) (node (lf 878297595318222876) (lf 8707754997987748134934) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 9597689991) (lf 131954482970668) (lf 118761215098928) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 14362001486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820749) (lf 138003205914632) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 7305739390291907379208) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 46731190509587) (lf 116561319460936) (lf 8707908152260916215888) (lf 46731190509587)) (node (lf 4094074925) (lf 16107503688) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 891797948303196180) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 9076861010750892507148) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 783718704608559132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874311) (lf 1080981569990737966) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091627) (lf 1062940781927301158) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 7674737328758622568468) (lf 3408225) (lf 3408225))) (node (node (lf 95119232770189) (lf 11543363628) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 9298167925027583557696) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 1130533262130511942) (lf 139104664576213) (lf 139104664576213)) (node (lf 1597608) (lf 90164517273636) (lf 1597608) (lf 1597608))))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 8707755005684329529380) (lf 1106053)) (node (lf 1071961176664260774) (lf 105565196386356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 9371909871923351961676) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 138004682965102) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 954862087988478004) (lf 9002947957855609290808) (lf 1155085)) (node (lf 9076653869361651826838) (lf 783720904437121068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054863) (lf 137998105083916) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 8707800026287440527368) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 16107724878) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 1080959579623637036) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 137998776172566) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 891790796243107854) (lf 3391803) (lf 3391803))) (node (node (lf 100617059377319) (lf 7822284264148849655836) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947140) (lf 9298167918430513791028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 138004547862576) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 107213927809068) (lf 1107976775717486630) (lf 872488965)) (node (lf 16308936883) (lf 16107618358) (lf 16308936883) (lf 16308936883)) (node (lf 15101272277) (lf 85221547401228) (lf 15101272277) (lf 15101272277)) (node (lf 16577896633) (lf 1130538762238869612) (lf 16577896633) (lf 16577896633))) (node (node (lf 1171471) (lf 963870386754863158) (lf 129756868476996) (lf 1171471)) (node (lf 12416622761) (lf 131953073651758) (lf 12416622761) (lf 12416622761)) (node (lf 876645) (lf 1130494775464869902) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 972858892767887372) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1135030262339436640) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 9298077842039919706156) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 1130538756467507222) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293511) (lf 7674521155976508391444) (lf 3293511) (lf 3293511))) (node (node (lf 128104447402121) (lf 7896161312436369653788) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 1135007169977630774) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788341934) (lf 1062950677531951160) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3441021) (lf 972878684648570902) (lf 3441021) (lf 3441021)))) (node (node (node (lf 738671712145571973) (lf 878297596391964716) (lf 118759604289584) (lf 738671712145571973)) (node (lf 134702322573461) (lf 15033172040) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 1130494775062216712) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 7305586267904576503816) (lf 1040507) (lf 1040507))) (node (node (lf 1712265) (lf 1008911880586788928) (lf 1071975471858434118) (lf 1712265)) (node (lf 1466539) (lf 918839888374759488) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1130534357884059662) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707691942095406694412) (lf 3178789) (lf 3178789))) (node (node (lf 1843393) (lf 98966515908636) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 1080969475362652206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 137999849750566) (lf 16040960235) (lf 16040960235)) (node (lf 3539285) (lf 1098959680723877908) (lf 3539285) (lf 3539285))) (node (node (lf 11745452171) (lf 1376334) (lf 11745452171) (lf 11745452171)) (node (lf 16175079633) (lf 1008911876090347584) (lf 16175079633) (lf 16175079633)) (node (lf 16443662515) (lf 138004682096708) (lf 16443662515) (lf 16443662515)) (node (lf 107212853280796) (lf 972891878788300822) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 10134610055) (lf 878307492130979886) (lf 129756868476976) (lf 10134610055)) (node (lf 65424767508503) (lf 17046683726) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241755165) (lf 1130533257969762312) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 8707691939896383438856) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 139651063988296) (lf 9076861048134287851600) (lf 46732801187861)) (node (lf 8389107757) (lf 117659019165774) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 118757658886164) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 6051207674188580175886) (lf 3178801) (lf 3178801))) (node (node (lf 99517145063557) (lf 1144006674798854172) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162467) (lf 972891878654083092) (lf 3162467) (lf 3162467))) (node (node (lf 1062952877763674276) (lf 16107536428) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308438262509879316) (lf 112155421147208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549813) (lf 1130537660177088582) (lf 16980549813) (lf 16980549813)) (node (lf 12080144436) (lf 1044925280483147812) (lf 12080144436) (lf 12080144436))))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 8560226089090658467876) (lf 1597573)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 131955757334606) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 1071984265065775208) (lf 17114783927) (lf 17114783927))) (node (node (lf 42334217805837) (lf 1135006073083625524) (lf 118760543928388) (lf 42334217805837)) (node (lf 3825655861) (lf 954857690277511212) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 1130517865075179532) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 1044953869933412360) (lf 3318163) (lf 3318163))) (node (node (lf 117659959222418) (lf 1008922871206674499) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575599) (lf 9297969755648862617644) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 936833944711200790) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 972891878251429902) (lf 3440961) (lf 3440961))) (node (node (lf 127004935774343) (lf 918820090991411228) (lf 127004935774343) (lf 127004935774343)) (node (lf 130305886871693) (lf 1080969475899523126) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 135250333057072) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309941) (lf 8781397859094644441110) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1409392645) (lf 11275624520) (lf 118758396428326) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778323) (lf 129752774959212) (lf 778323) (lf 778323)) (node (lf 16443580633) (lf 5534689829625983565832) (lf 16443580633) (lf 16443580633))) (node (node (lf 1216014783430647814) (lf 131954483052598) (lf 1062977062656868420) (lf 1216014783430647814)) (node (lf 516147) (lf 864790095776448564) (lf 516147) (lf 516147)) (node (lf 843843) (lf 1130504671069667342) (lf 843843) (lf 843843)) (node (lf 3244303) (lf 738667307924226060) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 1144037463741677664) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 1080981569856520236) (lf 1630403) (lf 1630403)) (node (lf 197919140266056) (lf 90170355908644) (lf 197919140266056) (lf 197919140266056)) (node (lf 3457357) (lf 738671705970737172) (lf 3457357) (lf 3457357))) (node (node (lf 128105521160329) (lf 9371900838335818137628) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 1080981570527608886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 1130538758749208632) (lf 132507192074449) (lf 132507192074449)) (node (lf 3383707) (lf 1044917583901917206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 864785690951942188) (lf 108856349327408) (lf 2617319431)) (node (lf 134702591025301) (lf 13690847308) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 1130504670667014152) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 7674584199774221926408) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 1135012667535679552) (lf 9003056051943247773766) (lf 10134659219)) (node (lf 2056363) (lf 131954281611328) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 698140415546802196) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 972886380558991372) (lf 3309861) (lf 3309861))) (node (node (lf 1351843) (lf 112160655638556) (lf 1351843) (lf 1351843)) (node (lf 126458200121538) (lf 95662746697774) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943787) (lf 891803996086911014) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 972878684514353172) (lf 3490135) (lf 3490135))) (node (node (lf 26941055131685) (lf 1966248) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 8265096213702441074752) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 138005219033156) (lf 2007157) (lf 2007157)) (node (lf 954870333855924252) (lf 6789149506826970382372) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 13355901063) (lf 918841538044854318) (lf 891813885987291192) (lf 13355901063)) (node (lf 101717107957927) (lf 138552693194836) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 1130537656016338952) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678910) (lf 1044909887320522760) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 99516339626117) (lf 954875284275494988) (lf 1108015265201700972) (lf 99516339626117)) (node (lf 12953559197) (lf 131955758006358) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1062934734143586324) (lf 16443580645) (lf 16443580645)) (node (lf 3326257) (lf 6125057700878335901710) (lf 3326257) (lf 3326257))) (node (node (lf 125906229502117) (lf 7084333436405832597532) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 9371810779537410097204) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 138001057775664) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211625) (lf 1044953870738718740) (lf 3211625) (lf 3211625))) (node (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 16106766408) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 138003206504528) (lf 139104664461525) (lf 139104664461525)) (node (lf 12885450816) (lf 7305739405685070168100) (lf 12885450816) (lf 12885450816))))) (node (node (node (node (lf 1597575) (lf 1966275) (lf 9076734923155465437220) (lf 1597575)) (node (lf 167129056133164) (lf 139650057355316) (lf 167129056133164) (lf 167129056133164)) (node (lf 8191327264458147414166) (lf 9298167936022699835476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 1108013062084804712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11610988683) (lf 864791194952532022) (lf 1107994367903711300) (lf 11610988683)) (node (lf 106115288719541) (lf 810743601713020974) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348688) (lf 1071941932861472780) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 1108004264716713992) (lf 3178761) (lf 3178761))) (node (node (lf 1543675913) (lf 1144030866671910996) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 9371810775139363586092) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 138003206029334) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1071975468100337678) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 1134992876326420508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990906280989769868) (lf 1008906378532159542) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058031) (lf 891813891691561016) (lf 132507192058031) (lf 132507192058031)) (node (lf 3309943) (lf 936831191234248726) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4630683653) (lf 123158389915744) (lf 972891879862042662) (lf 4630683653)) (node (lf 31339638464533) (lf 123158187999296) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 698136016694919176) (lf 1827037) (lf 1827037)) (node (lf 135256306680024) (lf 7305577260705321746440) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 9597722761) (lf 918839882200670272) (lf 972891882009526342) (lf 9597722761)) (node (lf 1548467) (lf 1008905283852566580) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 972867688861040652) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020038606860) (lf 139654083887171) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115943860034904130) (lf 810743595270570030) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257833) (lf 936838890701586468) (lf 15638257833) (lf 15638257833)) (node (lf 3211601) (lf 972867689397911572) (lf 3211601) (lf 3211601))) (node (node (lf 8560118005452542083208) (lf 9372080982320913285148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 1008911876090298432) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919587536) (lf 138002668585028) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3342721) (lf 1107967979624628246) (lf 3342721) (lf 3342721)))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 936857579513495600) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 16107798604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 891787497708060680) (lf 8389566573) (lf 8389566573))) (node (node (lf 14161207443) (lf 112155286896675) (lf 1062968273274765392) (lf 14161207443)) (node (lf 4362575925) (lf 11274928200) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 8707800028486463782924) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 918829986730311726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 118758397141030) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473755) (lf 936830091722784788) (lf 3473755) (lf 3473755))) (node (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 8265105220901695832128) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 138003206422598) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 1135014318951071772) (lf 972868789983297572) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 1188989884648439812) (lf 1008913530592428078) (lf 1062950674377506872) (lf 1188989884648439812)) (node (lf 135802102669463) (lf 138552827412566) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 698139315498287116) (lf 14832803997) (lf 14832803997)) (node (lf 8523849825) (lf 7674737322161552801800) (lf 8523849825) (lf 8523849825))) (node (node (lf 954848892909928580) (lf 131955087138892) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091061) (lf 1144037461929738336) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 1098963531162615828) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 7674584203072756809742) (lf 3506485) (lf 3506485))) (node (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 131953475518516) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 108862053597232) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342697) (lf 9003074038853966594068) (lf 3342697) (lf 3342697))) (node (node (lf 25841409253391) (lf 11677581358) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 139654083887176) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 1071971070926241872) (lf 2023543) (lf 2023543)) (node (lf 13691543628) (lf 8707691955289546227748) (lf 13691543628) (lf 13691543628)))))) (node (node (node (node (node (lf 90119) (lf 14228414548) (lf 7674737337554715590692) (lf 90119)) (node (lf 131404458746023) (lf 138550143057966) (lf 131404458746023) (lf 131404458746023)) (node (lf 12617996332616565440534) (lf 9371900864724097204300) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798700558169410289718) (lf 129756868862060) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11476770955) (lf 864790095440904244) (lf 972891881070002232) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 16913399932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 85221546786828) (lf 6510338135) (lf 6510338135)) (node (lf 211114554818624) (lf 9076689871766028861448) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 1237015) (lf 116561319460942) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 783720897994670124) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 137998776008726) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 972868788506902542) (lf 3178809) (lf 3178809))) (node (node (lf 10847144907794593103878) (lf 7896026204447548293148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162573) (lf 8265096207105371308084) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 127553751547952) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162479) (lf 738672806824542230) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 17046683715) (lf 9076861023945032040484) (lf 1597587)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 1144046261109768278) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 1108015258624950299) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13758734477) (lf 107214598111286) (lf 1098992666072973380) (lf 13758734477)) (node (lf 12416639145) (lf 95668786544686) (lf 12416639145) (lf 12416639145)) (node (lf 15101272273) (lf 1130485979371716622) (lf 15101272273) (lf 15101272273)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 153935386165268) (lf 131955758227542) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953575609) (lf 918828887218683948) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 1071941933532561430) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 6789077440436839301140) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402149) (lf 9298077833243826683932) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806791) (lf 8265060179407863906358) (lf 61028331806791) (lf 61028331806791)) (node (lf 9372026984762366017710) (lf 138003206307896) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3375485) (lf 828744799372115990) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 139651064332414) (lf 1108004266729979942) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 639048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 134155989614776) (lf 9076464691784659927048) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1712271) (lf 963875884313002048) (lf 9076734941847163109446) (lf 1712271)) (node (lf 1564843) (lf 963870387090407478) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1130531059349127182) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 936825693676109836) (lf 3473693) (lf 3473693))) (node (node (lf 8117414155484147122316) (lf 11275567132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 9371765740242601426990) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 1071946881670430756) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424597) (lf 891794094777827348) (lf 3424597) (lf 3424597))) (node (node (lf 11745468587) (lf 12886278208) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353741) (lf 9371864829330008408128) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 129752774836292) (lf 7986913395) (lf 7986913395)) (node (lf 810737553593761820) (lf 8781541974282720559126) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 10134560903) (lf 1135014320024813612) (lf 1044949469739221040) (lf 10134560903)) (node (lf 1499191) (lf 15033172046) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 1044920334828765192) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 7674674271766769500168) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3557007381) (lf 16107724872) (lf 9003056057440805912656) (lf 3557007381)) (node (lf 4094074909) (lf 138549740404808) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 5534689832924518449166) (lf 3391789) (lf 3391789))) (node (node (lf 99517413531813) (lf 810740302372831260) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 1135039059170656302) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873101) (lf 1071947981182058534) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440993) (lf 972886381095862292) (lf 3440993) (lf 3440993))) (node (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 1135039060378615872) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1071965573368102982) (lf 139104664576181) (lf 139104664576181)) (node (lf 11544059948) (lf 891802890870849572) (lf 11544059948) (lf 11544059948))))) (node (node (node (node (lf 1138821) (lf 14362001475) (lf 9002902910864219226148) (lf 1138821)) (node (lf 1071952929991475342) (lf 112162266251316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 9298167931624653324364) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 138005219836022) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740957888523) (lf 954862082686738484) (lf 1071975470918910008) (lf 24740957888523)) (node (lf 9076653868811560468630) (lf 94569274867756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 138551552344142) (lf 47832446984211) (lf 47832446984211)) (node (lf 8523341879) (lf 7527082324569524437036) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 891797948437413910) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 118756785815566) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 7896071240443822080028) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344237589254090412032012) (lf 9371954894725486215220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324303) (lf 130852286480432) (lf 69826438324303) (lf 69826438324303)) (node (lf 3178869) (lf 747680004737122326) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1409359877) (lf 107214062026798) (lf 828753595465138214) (lf 1409359877)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687700) (lf 137998641618964) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577798361) (lf 1099009161364930670) (lf 16577798361) (lf 16577798361))) (node (node (lf 1215997189164187654) (lf 963870381587324982) (lf 130856380121156) (lf 1215997189164187654)) (node (lf 12953526441) (lf 1135002774884286510) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 85221681004558) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 8707529812508821061644) (lf 3326221) (lf 3326221))) (node (node (lf 237595) (lf 1135030264486920288) (lf 237595) (lf 237595)) (node (lf 581699) (lf 9371864818334892130348) (lf 581699) (lf 581699)) (node (lf 197919140266084) (lf 747687708499165220) (lf 197919140266084) (lf 197919140266084)) (node (lf 3342663) (lf 972859992816402452) (lf 3342663) (lf 3342663))) (node (node (lf 101716168319113) (lf 8265096193911231774748) (lf 101716168319113) (lf 101716168319113)) (node (lf 52232104501263) (lf 7896161326730020814902) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712696983726) (lf 1130533261190987832) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3506557) (lf 891795194289618966) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1062950674377408560) (lf 1105927)) (node (lf 103916265447589) (lf 1966152) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728715) (lf 85221278351368) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 7674521149379438624776) (lf 1007731) (lf 1007731))) (node (node (lf 114358739894408) (lf 131954281570368) (lf 1098997069622706246) (lf 114358739894408)) (node (lf 1466523) (lf 954868685393788992) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1098963530759962638) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 891789696731480076) (lf 3195173) (lf 3195173))) (node (node (lf 15033958556) (lf 100066027552796) (lf 15033958556) (lf 15033958556)) (node (lf 98531217821732469624815622) (lf 9298023799943902789678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 1130504672680280102) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 828743699860488212) (lf 3359063) (lf 3359063))) (node (node (lf 15772016811) (lf 14228455508) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430988) (lf 131954280874048) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880275) (lf 134150821412932) (lf 16577880275) (lf 16577880275)) (node (lf 918841536836894748) (lf 8560226081394077073430) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 11208351879) (lf 95668450951214) (lf 130856380121136) (lf 11208351879)) (node (lf 65424633159703) (lf 117661971955796) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 1071941932593037320) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 891787497708224520) (lf 8523800687) (lf 8523800687))) (node (node (lf 99516339626131) (lf 112161125417036) (lf 1062977069904658536) (lf 99516339626131)) (node (lf 8389107741) (lf 16107503694) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 138003206012948) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 6124994650483552600078) (lf 3211569) (lf 3211569))) (node (node (lf 125906229469349) (lf 7084324429206577840156) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 1107976778201088038) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195235) (lf 8560226080294565445652) (lf 3195235) (lf 3195235))) (node (node (lf 1062944631225090188) (lf 138550008840236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 954875276826345544) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 1107994370387132486) (lf 16443547861) (lf 16443547861)) (node (lf 13087703092) (lf 1062939679261065252) (lf 13087703092) (lf 13087703092))))) (node (node (node (node (lf 1138823) (lf 15033983072) (lf 8707800041680603316260) (lf 1138823)) (node (lf 35737416622125) (lf 123157382692916) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068487) (lf 1080981572540874836) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 1130534363923857512) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 1144013272338382900) (lf 1044943972181000260) (lf 9887652997285959254020)) (node (lf 4362543159) (lf 1008900885806055468) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 118757658820620) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1062968268442927112) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 131955623100483) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 936831194120192022) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 8560226076996030562318) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 85767142047772) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735787) (lf 138005219033136) (lf 140203907735787) (lf 140203907735787)) (node (lf 3162487) (lf 828744798566744086) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2483134469) (lf 13087604808) (lf 7674737338654227218470) (lf 2483134469)) (node (lf 1482805) (lf 12885540928) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 138005084799003) (lf 680011) (lf 680011)) (node (lf 16443580601) (lf 6124985639985762959368) (lf 16443580601) (lf 16443580601))) (node (node (lf 11745222795) (lf 1135007172595253302) (lf 1099005860212703300) (lf 11745222795)) (node (lf 417835) (lf 98967321378868) (lf 417835) (lf 417835)) (node (lf 843811) (lf 85221681168398) (lf 843811) (lf 843811)) (node (lf 3326223) (lf 6789140486433576091660) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 138554572562556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1135039059036438572) (lf 1663171) (lf 1663171)) (node (lf 197919140249672) (lf 891802896575283236) (lf 197919140249672) (lf 197919140249672)) (node (lf 3359055) (lf 738671707312914452) (lf 3359055) (lf 3359055))) (node (node (lf 828755251310133384) (lf 1080981568782778396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 9371954895824997842998) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 108862053597252) (lf 132507057856721) (lf 132507057856721)) (node (lf 3408255) (lf 1062931982679834646) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764803079) (lf 878307491996762156) (lf 114354578554928) (lf 4764803079)) (node (lf 103915996881045) (lf 116561923440716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 85221278515208) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 972867688592605192) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 1135014321366990912) (lf 9076843028238220197958) (lf 12013707411)) (node (lf 2056347) (lf 1135012670488936512) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 1130485979774369812) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 8707754992490189996044) (lf 3326245) (lf 3326245))) (node (node (lf 1368227) (lf 10469621788) (lf 1368227) (lf 1368227)) (node (lf 117661100425350) (lf 1008901980485648430) (lf 117661100425350) (lf 117661100425350)) (node (lf 9224444023324234301610) (lf 1130512369261789222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 8707691946493453205524) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 16912810108) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309199059) (lf 1080980471687053376) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 936857584546742342) (lf 68727329169461) (lf 68727329169461)) (node (lf 131952335355932) (lf 747687702660694052) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 13356032135) (lf 95668451000366) (lf 936849882932084792) (lf 13356032135)) (node (lf 105015777091751) (lf 139652204838996) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1107970729612066824) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443547838) (lf 1062924286098440200) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117108525670533) (lf 963882476215304259) (lf 9076861061328427384936) (lf 117108525670533)) (node (lf 16980123837) (lf 1144031964371599446) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 6789140487533087719438) (lf 3375413) (lf 3375413))) (node (node (lf 6641602578041397330052) (lf 783712101901647900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 918833285130944564) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 10402431024) (lf 139104396091565) (lf 139104396091565)) (node (lf 3228009) (lf 1062968269248233492) (lf 3228009) (lf 3228009))) (node (node (lf 26941189316623) (lf 105564793733166) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854716114) (lf 138546787237960) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664461493) (lf 1044949473161969744) (lf 139104664461493) (lf 139104664461493)) (node (lf 13087801408) (lf 7674674287159932289060) (lf 13087801408) (lf 13087801408))))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1044953871812460580) (lf 1204363)) (node (lf 1369129474381430828) (lf 105565330604086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798002144061571222) (lf 9371954912317672259668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 1130538761970434152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11610988677) (lf 864791188510081078) (lf 118761215098948) (lf 11610988677)) (node (lf 101717107974313) (lf 819750800967778350) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321433) (lf 1098963530625744908) (lf 15101321433) (lf 15101321433)) (node (lf 3211529) (lf 8707908112678497615880) (lf 3211529) (lf 3211529))) (node (node (lf 3825393685) (lf 1008923975214694486) (lf 3825393685) (lf 3825393685)) (node (lf 1144019871287656622) (lf 918828887084433452) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16040911047) (lf 1044920335768289302) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 9076861011850404134926) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 1144000075715379228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963875027697804) (lf 1135007169977581622) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140203907735727) (lf 1130512370469748792) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342711) (lf 118757322522646) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4630814725) (lf 16107724968) (lf 8560226090190170095654) (lf 4630814725)) (node (lf 64325255864357) (lf 16107700288) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1130481580922486792) (lf 1810643) (lf 1810643)) (node (lf 135256306679992) (lf 7674512142180183867400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1171597) (lf 918841539252813888) (lf 8560226107782356140102) (lf 1171597)) (node (lf 1548459) (lf 864791195288076342) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 8560027917512914272268) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663780156267462668) (lf 139654084452478) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145189) (lf 1130517866685792292) (lf 16175145189) (lf 16175145189)) (node (lf 3244369) (lf 8707601874500905631764) (lf 3244369) (lf 3244369))) (node (node (lf 1044936279962468488) (lf 11544100908) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750395977) (lf 918839882334961728) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124990160) (lf 14496784452) (lf 132507124990160) (lf 132507124990160)) (node (lf 10940022812) (lf 7674737329858134196246) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 2617434119) (lf 954857684640227372) (lf 118760543928368) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 138552156323916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321741) (lf 936833943771676680) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 936823494652854280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 112163272884296) (lf 1071975472529522768) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 116559507521608) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 85222083657748) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 9002947933666353479692) (lf 3260711) (lf 3260711))) (node (node (lf 10773132750418740527108) (lf 16107405340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 7822338317239982850094) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944845590572) (lf 138003206160422) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539291) (lf 118757188468756) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307651620) (lf 100067101294636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8929188018558074372242) (lf 1080981571198697536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1044943975603830854) (lf 16980549875) (lf 16980549875)) (node (lf 1144003926019784732) (lf 8560036937906308562980) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 11342520455) (lf 131953073610798) (lf 1107986671322300472) (lf 11342520455)) (node (lf 100617327796375) (lf 139652339056726) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (node (lf 8523849793) (lf 972886380290555912) (lf 8523849793) (lf 8523849793))) (node (node (lf 954862087519248530) (lf 1135019269370642508) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 138554572603516) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 738675561106538518) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 972867688995258382) (lf 3522869) (lf 3522869))) (node (node (lf 8412526040113556504708) (lf 810733699665920028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 138001997414448) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195245) (lf 9076861015148939018260) (lf 3195245) (lf 3195245))) (node (node (lf 34637770711055) (lf 116559910174766) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269653364884) (lf 131955086180428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260759) (lf 1130534362313244752) (lf 69826975260759) (lf 69826975260759)) (node (lf 13690830915) (lf 891802890871013412) (lf 13690830915) (lf 13690830915)))))))
set_option maxRecDepth 524288 in
private def p34176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12bc255921700fa1a9490d86a2a48f18bc80952458b4a490e30584da89cf139c80d8635202549062d89232a47f452c803523d8e221e7a3b7c7a50ede12f2304c50f065e47ac202872d0c121e763b0879c8e47055c0cf46958d2a1c8a91dc7a30f2d176e80a91530bb548e60a98055237f14448df52378a9a161213dc27b033d48d619680330685176e80a90070bb63f6c90a9012a46715342d4522d8b6214542d445db8bb6405491692319fee48be31d9012a45b404c28d8157200e015c90b862f0c6a01f480e901b0d4a1a8c28785c724371c443b0879f0de648b43028267243548b6336866f203248ae2d89142a4530c8c10c522783a61612912c5b10b51176e80a91530bb548760e782d8a417054c288826f0311176e80b9015200e176c809517582a6144c0c447918a3645d22edc057242e01f435187610de61a94388872f0d3e1e943c8832f242a3f6c28d921d203a47ac7c591751fee18d480d85c70cba17642ed83e1046e090479d80d51fd2040419180472416088a90fc3e10686400290ed2151fb6015c90b807d0d461d84379921d1f16487c13d81211fed488e3d592218eca127290fc51b02ae067c0d081ab03ea3fa490c8ff6a43b146c0ab917505063fdc90dc1a103ea3fa490cc3230441485602b921700fa1a8c3b086e10d4a1c44397832f02a6144c317901d23d606247c582672429485e0199000a42b144c19786a50e221cbc1a7921388060452908c1f7030d483e0fa80baa41b1cb49028186a417076c75d52098282011c8c151efa3de1b8a903d12f0e5148163b086e0a3fb1cb48fe852ca407137c29952018a3a189c8ffc4d10b5d47f63b0877aa3f714cc8fcd1b923ef465c3b9442383f2061a210c421088e108a8fac077228147ce1ea841ea3e309bc89651ef8e221df429751ed806200b475d51eb8a1e10141a751e98ec21a8a8f3c06701050a36291806b06b50a2e14582c5051946260a89188a25b054c89651e5a34e14d28f1c6770b5d47860a981f7030e477e05791dd8dba1ad63cc86b4a3b700440068110a3b30034089512d8a0e017c0c44355866a0d52132c07106b1098613282bd04c12c5603b912c9607103c1aa4afd85c60b7416f8b1495f72bec341868116052bee57d867f15f90466221843d063619da08ac119003204528ebc61522dd162e06a80fa8b0f162c26085868dd31e3437451d58a0a14ca13ec28304fa06e28e9c3190509474606a8112a39f1c443be51cd8a0a141c81b416182a200dc0ee8160a397035408051c981f2097a8e3c1570a4a06828e2c3d70ba5470e3d28790a38305640e48028a343015c8d051bf84d606228dec01b09b546ee28991b9865e0d328dbc32f00c60d3a3c9c6d30f161e4a8dac2c105a607aa8d9c1570a42136a81dc05500ae40ea8d8c5ad0d39103606e840d07bd46be03e86cf8d9e1e9434f51ad8eee46ae3cc86f0a35314c40c391a78b5a1dca8d2c7a30dd9468e8cb873aa3430cbc1a6807d0e4e1e8c34e519f8f5a1d1e3d08746a33b136c32b85cf08b1466e0a8912902c9466619683409d5300dc01f8ea8a32f1e8c3935195888a115c1ce519382a205828c8c20b0b51462e32b918aa31f0cb4271836b0681463635586d0a317172c22c5189847a139401d8162a30f1b643d18706a30b17e4333518381aa03f28c0c37308be0e3a312c655092e189433b45f58caa182c33b45e58bea179426d466988fe19a2082c6530cce19a42e484f909b503fe07f8011020945fe0aa804509fa094c0d7817c8d1f002c347868ca2fb154c1bd435d80ea0d728bdc6550c1619dc22385d28d7b1e8435e435d866a1064291835ca2f30c7433d517789ee069c2a3517582ae09e40d5819ea2e713940b05171866a45428b7c31b0ce945b6207835aa2d7140429a514f801200048a7516984620b628b3c5f30c85459619a851906b5458e1148286a2c3007c089515f8f461dca8aec0d5022d19ee32a867aa2ab1e2c3844795866a45523c3c7a30f0d1a5634a8794a2b733346658458a2b31d8439151578f4a1b3a8aac41106ad454e28c914aa2a310441ad46d781aa012c12c81008d2f1a5c36b408b826a022a8a7c4e30a6644941a1514d866a0d5a8a5c33506b14526293820ca2830cd48a05147862a0caa8a2c4970cf3195433c51438a9a16928a0c52706b144fe292819ea27b055c0d040f781aa0442078c0f701e200a289dc1c7042144e619a835ca26f0cd4293835ca26b055c29381a0a2671c84355c7990d551cde3da87368f031e643c046ff88e60e7234dc69b0dfd44c63298668a25f1e9438f512d8a4e067a3a7c7b50e9d44ae36187648dcf1eac37347558ed21d52894c7230ec21b52893c6fb0f421b1233ac6550ce9449638f87a50ee92d2618583111691448e0e3820ca24312fc26085a4a23f1a643d7511d82b2056c16c511b838e07c288cc7130d871eac361511782ce0be40f5511584921c4c37cc7ab0df1444e19b833908b144461138248a21f0f4c204510d866a147c03a8358a21708a4885499d85c60b844ce510b838e0be416c5109825e11bc09d510786120c1c5a0476d8d9a16b63d186d88b5716ac26485ac8e331a6c38c468b8d161db425e46eb8f6a1baa882c3d507f51ea63d587a88f671ed43d95103857a0a1a880c2f903d91a6634c86c8a1ff04bc23182e1027543f62ab82d308b1) (ReplayFast.packedGroup 6 0xd6c940814502a6067c803850524a247521a1c1530a0a0cbc8ea87730f461b64393921503110d0618c910a828b067c803814505030d8480041a18d920ae43b4870e828b3f6c1a6814507c61cb43b0877b033e401c28283e4828b404c7f48f3b25023fdc1ad806902ae067c8038505065e47543ba87730eee1de43d287a30f321e2c38f87270de21c241a784030d0a149431583230f763e2c086829b044207d40d082810c2a400411b928106b6051407f9265243d051680d819f0a5634fc0a281430282199c1958ebb00720d0c1a085d707162f9c80b85c10a9a16ba3ddc0d525051a160cf90070a0a0cbc79d92811fee47543b987a30e4e0d3c20187790f161c241ad804300d214ac80e91eb1f16035408b82670c7e0c8c1fa829b046e04021a6cfdb033e401c282834d07c61cb43b0877b033e0f96940852c87c70d6c944901d033e401c282832f069e47ac2018f8b04f204521a6cff7023e3e2c809834d0506104c08a434d9fd240747fb819f200e14141978d3d1a760c8c29a90010eea1dcc3bb877909c600f43d287a30f321e2c38f87270f761c241a18341069e0d341f283e301d60dcc246829b087618043ac92230d094a2603481a904f54a1e38886e2a50b054c19786d90e4e06241a782670806045a941c283022d4a060cf84e3200149463b987a30db2061c0fb9250a353054c0fc91a8a2f3125c8bc4753807a0cbc3ba87730f4a1e8c38f872706820d0c1a7834d07ca0f8c246837308761d4c2045267a34e14ca89fc157050644fa925c0c306b509ee0ab827a9607148c58147458f561d1288cd119064948368c5845901ba0f7a1adc35b1fd1406619683429cab054c0c44b1582a6141c92546a382a6497c100920c89cf055c58a435b9caa067c80986a309ce0cd493386330c724a0480e901b0a0613842e3852f0ee61e8c36c8797250640641ad84030822181c7c5826704de48f47ed50198a4e147c7ed90190847054c211526789ce404c72a8ff7250a104493352859fee139c72a812102463e2c79d807523a14a0e0cf807700e23f6c93d8efca503015494081571fb51d4e3a987a10eb54a0602a80531fb63e2c58ac279162949ee2839210a3db138c280853089cf404c72a900709ce015c0cf83690c72406c93e927b2001139e72a8ff70246404c72a90071fee04847c58057033e0da42828f3b09ce48248f6807d0d4a1c443be853489cf015c0cf836909ce400493d91d4a4ff488c3a2527d89c2475213dc52504f51a8e72a819f0a5606ec0e086330c720a9c80e901b0a06138429787730ef61e8c3b087270d4649f48fa9006a4fb067c281832f06d2015c1a791eb08063e2c039811701aa49f479d5151866a149c8a8527d80ae067c1b4802f00f949ee01992798ef648be3b086a300f9473e03b9136a02b1a948e78530882f473c352419f833e48bc80a4415882e1052918c6a3043a1d84379521b8dc612f4388877086b301d490d419f833e405428c8335246201ac1ac52319fee067c72a923100ea499a257c0550a2212ba918c19f22a64052200c33500ee0d620cfd0152462404c0cf84011caa01a47ed80671f1609a48038513009e40543178635203a406c20285c70c0e1e6c3c586df249149d6929854688031004803477f8f4a1dfa0cfd015245e067c8094707835a020a0cfcff7200e100472a8fe9202a18d480d862f203a1c1c7ed851b033d1c1e19185c70a1e018c13591bf0dc61b6438887a30f3e1c1c303829b080610141208f8b23a23cea0cfd0150c5e407431a901b0b8e055c0d6819f24da099c79d824124ea400493bc4ed07ce177293ad0150c6a406c0d6862f203a171c287878f0f461e5c3038403080a3e2c041801102251006200836320011ac63d186b08f131e643c4523f83b613a41c5923e8ac719742b15273a34a0872938c15322ea061c13381f5022249be00f80baa49f054c927526d8086020a935d1bf24d31b643d1879d8dda4862385c7b50e160ae2200d01508021e74917807500d639547fb926782423e2a932c03901923aea931c65d16591e7680a879d080148460a99210a42b04341a7479da02618ec803804f0f3a019c03490131fb63e2c317920520391e768038e5520261e7403992151fb51e767fb832f009e3e2c3178635203a406c287840504da47ac2e3879ca4c313cc2a685b10b09487e273921ea4bf142c1d891b8a49309a48ba4401a02a454c200523d82ae2c5234ad1dd016512be8df85c70c0e48f43714401895e395480a922f0d290ff61fe843f08011a568038ff720260cbc3178635203a406c28785c70d2a020c2a281ad1fb63fa4031826b237e1b8c36c87110f461e7c37692490c0a406433685ab24bb07d490c46958056010c8008f3b09da09041f383430d2a177292dc2f303d5496630d8420a4af46e492ac0b30d6a1caa929c4c10b5149460618efca49f061c11091a5a34a1b62926c2bf0415492e13481888f3b1cb43ce860689cf0fd42739000a49318bc31a901d203619bc2e38604a37f054c8df524783f22ac291fc54b0ac1486e28c9170a42f13342678028a40b0cbc13791eb22ea45b6902872c882b105422c45db866a145c8b644afa02a176c25884ab248e40742578fdb2462015413581890db21e8c34e921700f912be918851b095e48fa273c4ed203512be02b851b02ae491c80e84e7202e)) (q (ReplayFast.packedGroup 6 0x21435b475f84fa3e1402c826924461d7c36e86b5019244d402c8eb5010a02c2911d2231fcd3e167c48f851f023e0c02e91349dfb47143a0cefd02891ade0fb8f3a87870f0c35b8740a03f407c0a2522383ee49a40c15219a35648628fbc05d24463e027c6cf8d0a0a46e48fb8536a4933e0402d8f892447401c7c1479784d21e5a7f9cff506be3fca90fc447095148562559198a41b3e241af8f8680171ad400552058072141487e9207069d47ae227839ca3cb1cfc390501f8f6a01ac8b2900306d6407a8f0c7730a6f14dc2558534a3bb13840c451c580d645328ddc06b22c946a624a84a89a7334dc69c84588d271a4c37051a7870a4662808c05d07523acc7eb9011010a02c48d1c6b30d6a44bc3959185a33212ac8dc518189e616c42a3517d8c6a0ffa80ecefb06be3be213ec27d0022405e0338112816b017475d872b0d6a02c405a808503ee3ad2808ceb3070a3f5a807d12522bd3f568d3915e9dfb407480b427d80ce051413e914d1dfa020c0d681b51fc63f5477b8ff50a26016c0fb83a922f93bf6033808300ce453413e81451dfa032480781a91dee3fec7fa83a90eed403e0dc8fdd854e04527edcfd91fce141c8f291749e67457c271803d0eea44bc80c4efd80ce453413e81451dfa3f748088f33035203247ed83a920163f648ba85070b5a18e43b9900f09c214ba8bec1870dba1ad4059808501923ada7edcfdd1e663f6c1b2868d1fbe3fdc75f51778a0a46e28bac05b24f545ce2838186a2bf138c298513f8a3e44e2808cffb06ca3fd27eecf0106ca3bea799cfe706ca3fb25becf0106d63be21e2c5052372468c1e2427d80ce05148a6827d1fba479c0d6913f2022457c1d491d11e660a442a286351e0609841208b7ca2bf15145fa47978f2e45b469e513f80ce45348f381ad20220d7c3468fe51fae3be489ac51303ee44b6191924ea207440c19550119df63f647f3805b03ee18bc93590109fbb051413e8067229a020c06481ad1fb9442e36f901ba2aa0a6e191829a9fbb0514804868d1dfe3fac75e8fdd20030ea47fbc1f7010a144c79d4fdb9df63ae40428fd91fce07dc02d8fdb0166035435a81170dba099c0c1427d80ce020c03391d104fa019c8a6901b1fee032480083a91e023a947748505006a14d43ba912f1df243f61c2918e9fef032479c8eb91fee00d487e827d84fa045287ed00b2022140c29a8775225e463c7ff50258c8e1724322501ba03640761b2835f2009406e033914d202f402c1b58ffea0271a3477f8feb1fba401e28981f70e5f1cbc3cb50018eee3c048128ebf00ba143c04291b90e561ad405847778a0a14d43b98777232e1cfc8dc83c100ba3a941c28ef89fef0e147ff4fe98a8618bc31a85d309b53f6e7f38efb1fb23ce475c815303ee016c01a808501661acc35a86dd0306061c13384b5022e03443474f338d1a3cd47748f331f173aec28981f70e5d3cee05991dd030d3bf68048365203d1cbe3979287030d1eee290819c8f6b40241af90028d2b1a540c547ab84ce04523d2d11324191e8e02d91e08f43141c8d4479b8a0e14d2351c50b0d45182603086088f33196487e478d80e61eea3c5c05124f512be13584ae8ee30154908476980c648123b0c32f23d51d7e03192488ebb05448b9474b8ca6461238dc3bb230104ee097813a8cbf192c32f416582a205920afc15102bd058e0a88162827b04bc09e413f825e04fa09bc12f026d04e60978138867b0cb419e433f865a0cfa1a2c32d0689062e0a9818a8307054c0c1434f865e0d3a0c3c153030d06160a981848ce31934338434b865e0d2a1a8c32f06a11c1638d87048d971c6c36547118ed21d2a35fc7690d7d1bd638886f48d6f1c4435b46af8e221aba352c7110d491a4e3b086928e5b1d8439646ad8ec21ab239ac78d0e691bee3d086fa8e1b1eac38646918f561a42398c7ab0e611c3e3da870e8e031ed4380475b8f161e6a39fc7990e7d1aa63d286a88d131e8c34444bd8ee212f221dc75f08751d663ad843a8eaf1d7421d470f8eae10ea386c75908750ae638782b88d231c3415c400b8d22002a344c68900151a4e349800a9d77144c03183a923713aa628f83549a7f017492f4d3d80c645d2146c3350519099619a82649a77195c8e2416189d60582206c33908191e5e03191ba8f2300ec754477d866e45f2334c6530cd11c9e03a87948e3f01d48b847098a3645da06fc13301bd174e32b85d283a305640e846738caa19ca33bc6550ced06760ab819c8337055c0cd437b866e0dea0a3c131028d05fe0aa817e82fb05540be417982aa05e20bdc15502f5155e32c85568ccf194c33346658ca61992331c6530cc508d60ad823487bf0ce41ef417782aa05da335c6530cd51bc6039913e8dc701cc3c846258636189236cc07722691a3602e80631de9067e16682c7050d05160cf9007028a0174346435787aa106a0cfc33506b6067c03383570822404a346d24b1df907ce25685948313141c0a992670311067e1ad8f8b033e01a40618efd00b245040a241ef83de0afc0f9419f9f163f6c809835b00be05140cf850707c64074137912d0dc61c443be92810a5e067a25dc7750ee61e943d1868d0f2e002c25d86068d9301ac8a5468580d60f9628f914a87c70cd4207828c869b15342c042818a0a4a148af91d4828b067c80382811fd2) (ReplayFast.packedGroup 6 0xdf4811c4f12331402e286802d201540862778162a03f13c48d34f8d8a1600b47c6501d86ea155a80dd0fb09da0f9c809d01920231c94352807ca01f01c48a9500b8402401e03e91b1030d40062858f8d874e46827c2c63b21e93c0e0c48ea30242047484882511efd389e293819c83cf093c0f3418981923e140c49091035241248398f031fa6017c0da90f70a0e06bc8138ee5006e075c3ae86cd0b5a484478f8065030e07e487c91570eea389c1f290d91f1603148764f8b86ca14c27c2cf8b1dca3e340418ee520e6011485d902703de075c7c24f8da0e6013c035806900ca436482490011e3d3c0e7728f03217641cc8f38045204e07bc0eb8f8b1f0b0edc1c2839f15213c0e0c4909121ea41cc0d781b50352409c87b904909ca075c28390050d9a1b448ab85ad23561dd48ba8f1f018a43b4298821d06ca07e486c90f91e03104475446d380b63e120c4c6d32092062487b8f030a263c02781cf031f19401601b81d723253c0e26e8f03204e3fee27890ba9e07062487b90730da6412402281b31e0605f47e9823704d2442c3a94f8d831243dc83986d320923fec7e982690ea61b6c36f915722aa3e348138045036613dc0be823705353e3685d907321ea00fc7c6816323263dfc11b823f03ae43ec77283f501693fee0c490f720e61b4c82490f506b2436403180c31e3e484436d915721763c0c8138f8d007e3dfc0b1804301aa08dc11f810107ea43ea7c6c03d047a058a781c0450366479a3a9c05f04d239520c4d0730da6412487a8507031243640358e270a5e1dcc2d6875300be3f4c715c4112389389e27190ba8ea7141c0c381f91e05062685d86d32092018c2838e271c56138c1b091d5031209a47e9875300ce0a0406a8f7e8eb31d1c3ac46d3a1761b4c87b80cd21da0dac29b8775225e3acc7c64fe589fa05f2369c06921ea41cc7168e29035a3f9428d926d204e18d43918f7f217613c401f90fb04ce090c0b1901b0da53fe60348045034a020a7fbc21d235a14da7fac43d083d3fce25f914a9fdb01140414fe5836601140348f389fc317cc69d4fdf89ee05ea752d1571d493f563bd8536878b0ea41e24f8d81923b927c5c0cd21d93e261f0810083cf079c0bb4f87a296436279ec4f1232644a480c4f398a3613dc1a0c723033a05f41a0817a9e0b0b1c0f84f0387ca43e2780d0d9074b01ac8a9410b8a0e042a1cfc39f08820e92397c51300c607e41d3872e9dfb082477dc52122791eee10487ba9df3403c7594ef78bbe136a77ac7750a6d3bb6189832a9dd300e41c283c10e7a1cec897919723093afe02e8d3f03f649523bcc6070eb61de275ac1cf09b53ac689285369d4b1dd42964bfb8a0a138c8fd4b7d89921602043c555010e074258ad1e51d6520ce27480850072076c04d913323311e5e24d814e8eef0fdc080475f8706463a376c4750cc50d2e02f8b1484fb016c7c5410b9faa45d205ac14101fd02c6239839a8127051413e875f016a01a489b80931dda3bec03080b1010600ac02080431df23a94774838506963c04085811f0c6a3bdc781928909da0f9c7828345240e1d821a5c061240a1014782827b1df902c60d68f010a6e1dd489780c91d4a3acc77c4093816a01a489b875f04fa051404981ad0a36020c0ce802b0082010c0fa80b106960ea47f9863b20110d2e3af80b5012606b456e410ba006042c944863707fa3cf48119021080a0f9c5fd410b96fa3fe2058cf891f0e3ac41d4805d010a0e148d180b2812702d403491370ebe09f40a287970126020c015804100863f5c02c900b1ffe3ae479c832d1d660214069871d10661a22049c14504fa1d7c05a879700b201a489b81a91dea0ea475a80c91f1a0ea402c87771d7e024c1a5872b0e7e0f041c290048127016404283a9065e042c05886b30d621ad4376873b0e560c8c1e091b9044612dc049868e9f1b1ddc7fd4eb59fda141406491b91d6a1ca48978eb31fc93bfe27085329deb402c0648eb90a6e1dd48978fff1d6700e487e479780d244dc7c4805d07523e3205ac75f04fa02d43cb91bb1df63bd477687691e0a18bc77f4797816a1d7c13e81450f2e3acc7ebc3a915b93e0e27690189d6709f405a91bb1f123fdc8044797836a3e0c1d491f70f2e03247598fd7007240423cbc05d200e1e5c7f14f83836a46ec7c18f889fb7292c3d1c10d144102d63af827d016a3bb477a8f0100be141c3d18ae1021a39542d691e08f4702d477a81b904fa3bb43af91c51df61da43d18f049fb339548b6834e8f4718cc77f40b58ebe05148e280b501922b741d4900b1fb23f9c75c8507010a1e8a05ad1c50ebe09f40a280b507523f6c80540b59fea01640dc80c9203a3f8405a8fdf1d6648147eb4fe1880a404c05a86331fc140768058fd91fce3ae42838f849feb3e241d492489fe744d47fa4f3789c61e825bec11f1e791d7e3af814516fa46ec80e4efd823e3bda3afd01f04fa05143af8069226e3bf40d6926d241a18ec7f9913506be047c79b5135823e3ce277ec75f00d244dc3a0475fa03e3bf431d875e8d2b144c0fb86949f030aec147475f828a407c8e28efd04fa03247c08ff706be3f5c0a2901f238a3bf413e80c91f023fdc1d4875f1fe5002e00580b29fef18ec7c143c3878602ca7c1cfd900b23fd413492229f033e247c08f831d620ea402e8ff69f0b))) (q (q (ReplayFast.packedGroup 6 0x14d4716c0570686436229ac5351c5a43627bfc0d7046914d60c48ea3234e14d22aac55505b13ce60378efc9e3f01b4937811a8a6b062475190f706d249448f4877b21ee062475183690a0a14d2781c031235e081a780c05300f938b687c851f04ca050a12bd0f902860d0c12b46e58a0e13942984257a1b2095c81386e521ee38b427790fb0c6a43d2772cacb029a2b8a716d0f920e6050c0fe904903123a8c02a840104ae409c01887bb80fa1a7c8ab9005017e3b92379c4950ced1b9612b902721f2050c0fe904903123a8c02a92228803050c87c8343226a43621a1c07107c9095e87c81891d46100412b83e521b20da41b390f721da145427b82758b6a151a12bc40121f2095c1f290d884af09d40c48ea306863dfc017825721ee43e40a181fd2092015485d8637203509d60c48ea3068609d47bf45cd87ce3e0a1a1c25721ee43e4200814303fa412402591ad0b9a035428981891d46015408980f70806099c7ec42578802062475190f9028607f48248055068642442e681231efe095c07b90fb04ce47721a1d0f9028607f4824851308020624751805506863c0c1288fd31efe49c40c48ea3005e43e40a181fd2092162e02a84b7a45e1b821a1c3431fa612dc7bf90f50b1618e487d458ba1f2050c0fe90490a2642ec1f38f32896f10040c48ea321f2050c0fe904900aa012c06a817d09ba0a021a1c1891d4643e40a181fd2092015408e8f7f00960d0a200c1891d4643e40a181fd20920154006807100da43647e9840121ee0da4781834382fa13741a14401828601b47e9800d09ee3c0c0be41fd80de1eea0a1c1fd03123a8c78f8051217600cc03e869d0b5a050c82484b70b1607f40c48ea31e3e014485d803300fa1a7c8ab912f0802050c82484ab0a0e406487b83e10496409c0b1823701fe41cc80281411dc9162e0a190490b9a162c0fe81891d463c7c02890bb006601f434e85ad028612dc82445cda12206248998ea283fb07f434e86b103123a8c85d836d21da050c8248f1f00a2032c8398ee503ee07fe04280ae83fb42ec0c48ea321ea0dbc87b80331e3e01448aa863b2121078627280310a0e014434f869d22ae16b43ae81630f1645cc72a822705ca07f40ff870b0dca0782200c1891d463dfc20082748b17144c28390d9221643da25bd21120e5057e11e815e88033dfc7c290f720e6050c82481891d4600bc78f805121f245d437091e900fa04741b48fd321ea3c0486c424b809646b20a1c24b21ee47840c48ea32266062475190730286409c018824b21ee3c7c02891550d3e455c81090fb024643d47bf83f52176482427890051dc9050e12590f702861c2213fc1a702f909de2e6823484eb048c8484257809613f412c817c8497095c12590d884af42ec28281891d460da478f8051040b00cc0f2c07d23d21dec8af414383123a8c78f8051028608140f2424ba1f21484200420789ca4012102c1891d4642ec1b781e78066492a0f2c54521ed050e78f9073028643dc8f081891d460144191820503123a8c87c85211c5a38a40ce81f504421bcc8f49155005600c479c414383123a8c87c852100a2079412581431f0e409a0a1c1891d46050c02581231efd050e87c8521033a081c391829103123a8c0f382bd0512048c7bf814304ae162a125c1891d460816039913283cf43e429081891d4638b47148207040a0b640908fd300e609fc39141e583123a8c87c852100a238b4714909103ca066c91e8723040e081486c8019001a488c81381e705b2092c11a84c302f9079684881891d4643e429080511c5a38a413c827704ea3f4c0f28205032e0b6492f802b24ce409c024804b1dca42ec7bf8085065a0dbc27180d300fa1a7c8f4868f0ef612dc298526783123a8c7c3d2231f0d497e84881e71f0d492e03e8fd5a3d23f52260d1ab0439079e0c48ea300a2488c81381e709823b92911c50506d2488a0f2c27504ee43e429081891d4601440ce8017001a01dc86c83690a0a079481392238062093e272926483cb38b4714824f09823b940f381e4898314140c48ea306d2488c8a8424f82ee05ec12784c12433074416c45558aaa074289ac189226a3a8a8c2c4e50a023a948025151805a014403e50f9a1f24542273c1a309cd45468c28fd303123a8c90c804f00aa015c82490d922a243d290cd25f03123a8c9259218a49300b403e5185a4be0624751924b1dca00b40299248a1f347a43bd925f21f246148b590f6a4cb405403e525fa30a43dc0c4925f1d45492e8c290f703123a8c925925f86de42ea92ac37d233149460c4807d1d45492e90681891d4602fc78f8051249301f487c918521ee1404911d1e90ef6457c85d41e583ca0b62906c189234e3a8a903c25101f547ee2718756a3ef14041d391faa30b46140c48ea323ee43649068367240d483690690baa43301f40168ee4a41b43e48fb90d90a1606247519185006646841d39207818e43b23abd019233211941e983910e6a1d5a902c4ef200947de80791849e73409c0d38f38884714342115185a30a3c7a8f2c403227146168c291e19f0a42428d6c1b109ee09440be518583123a8c8c291a7806642ea8d1c50d0ee1408611f9020a30b41cc87c81fb03123a8c028915524321a828aac1891d4601f409090f51fa60d6486c913586c642ea899c1211fa5442e03a9152a1fb) (ReplayFast.packedGroup 6 0xcd439c87c503b64afc64e8c8b191e321495e820d03f232640d98c3906c621c23e2c335088a115c1d182d302620b2464d8e211b8e378c42d820d1aca07e443a80950f89216e2858039034a069c6358e1106c6015c0f24859818e0842426c3b505820b4c0f88133059204d496692d72572213496c8211041a055c014885b2572326c42c8d44a5b34ae495d8135017604cc09a92d302ae1fa401452d583f602ec63d52b9a5aa4ae464d52d788ae11141d152d583ae076c6a252d3a5a607ec0fb8d66a5a7115c226844508a632ac0fc915aa5a304d405d52cd85820b4c0f88457088a362c9668c86a59f02ec65743b585820b4c0f88457088a0ed46c58c8725964b361d18d3103ba21341c58d76a597321c6c582c105a607c422b8133088a04d40aa8c3500520e8c6bb8335071635f446f92c586c20d8c6c381b3189d4b0e6a881f7196d30d6099813518690ed61da82c105a607c496184570266111409a873903b2076c641815500520e8c6458335191e4b143f38c9325930d7c46f52c583b60cd46478c8b088a115c1d18c8505a60b24964820b18f64b140fb855d10e94b260318513018a30e40198363241d4b1664282d305820b24222820b18f607dc8988880a41f04d405d81f5200d30d60bd8155098a00a239cc2c105a607c439c485b818e1f9a426c133026a216c42e80288fcf1f9c1c3838319151f9e649838b1b751ce609981350fd21f9c01443b585820b4c0f892c3026604d41da80291b8e35940aa8d451936133c12b86cd0b5a1ce48a58de28e7304d428980630e710ed616082d303e24b0c6b28c9b0b1a04d419a8dc71bc600e42898063076a35140eb84f12326213436643b59aca0cd46f180630a26371c01c84c5026a05ec0bf83b51c2206cc635836300fa1a74426c5ad0e7348440c3920f19910ed66b283351bc6018c2898dc7007230d4169812d02620b241b084e3258a4b248ac872d2032466475991b9069e11941c083d3091a1c3439c83b5015a07dc10587c5012a2132964c5130dc21dec8ba8f8b199203146fd52c59b8e0cd46f183610a563594031803918d606fc128825300fa33d4711869f225e1732961c133026a055c0148335098a4b0c64d8dc71bc600e49628d4502f606940d38c6b1c220dbc963c0570a0a0792962c1d710b321647088dc709e2075c01c83351bc620b40d68c6b06c64b1242cc3351bc6371c1b08858a587111422b83a3066a4afc0ec84eb10ba4b0c6458c8f007e4b1c64c850506c23a943ae52c7888a115c1d181d910ba4b0c6458383258e324a961c1d9006e0e2c1c38dbb2586370c963c5b510c94b1602b8f82a587076419a8db709d614143ae92c1a2ae1dd429752bf898a0cd495f81db10ba0e2c69a8db702f606940d38c571b860da442c52bf826604c46458c8f190613a40bd81a3034a069c6448c39193200cc1b785050a621dd4897901907c2048c07e8c7ca57b327464d84df05820b4c0f88c8702660b2409a8c85041a07e495d81d9190605540148c8b066a323c03183610f414aee0998135109a212c01452b983b2320a917c1350266322c2808157256e00a419a84c5191e05ec1b081a50a6230e43bd803300ae48ba95bcc8b008a012c61c8c7d06de3ccc1f38c9f09fa048c64481a325691d2e23d82fd0e954ad61298178a567025409e45678ace15c426d52b18776117c04a813d0f724782957c30309064a5c89885df0bed4ab60ac815704154aae2318fd8a553122c326812f08c61c32953c25925214a960e68210a5470cdc1cd51e188be47822fbc56f0aca136a2f3c5e70bee136a950c44f0892107a94fc48b14853a2e8508e8b06c642fa91bc5b3246d4a761af836d1cc94a6e23e85eb252d467e23385d70cbe467c94a52998a9e0dea94bc3030ccd4a561e983eca4a3120c928529389a217ea948c4fd02fd0dfe21b837f07d54a3e18e82138c26125c33b420f84260b1c107528d8aea0e6a945c59f25054a1624a9283863a19e237bc2710e021bda940c475226149ee17b9130a4e310fc20f525f89f605ea7bfc2eb027e175c36587b124bd07560ea82448ba317447bf526f89f605e2935c6150ced49a627e84fb0cd5499e12486f70dfa1c2c388843907d9497e2ae846b0cbd49461819130a41b167c8eb51e186e60e428eec5ed0ccd46b627c9236886b10d41f651a78c3e188c8aac5730ad2136a87ac30121e9027604f809ca26b059c12d409d813a00a2899c22904bd43ee18090f988ea199a87bc373071943d623a9072833714840cd50ed8d961d3286cc16704b942ee1ea841ca123038412f50738aee44c2824c1af1fd9409e2bc80a703e1406e03a80f69ff7148c1aa4fd981ce04ea7e9c2cd03d93e1e16381ec937315744dc4f1f821a0d24205413f85ca119404a80ed027d1ee639a86c68eab1d543dc4ea38a461b22716c37b08b12ffe36186ba967327b404a895e966306341054b0d961a164459c47bb89ee05e229acb3117fe02544d5440180ea453212bc4f12009062627b804502f5050e0a181891d4638b4200920d0a6a095c3dd90728a6b3fec12bd02721f2050c1a190d90a6a095c0d390490a2606c4848920d1c5a062475190bb06c6494478f869c9f0b144c0c34f83a35e401278fc5ad232e1d4c0c38e55069e3f4c0fa826708063c7a716d0f9028606247168ea28a6b050c87c81891d46)) (q (ReplayFast.packedGroup 6 0x15c03e869f225e455c96f8c8309d64b7296fc02b0096322c63e85cd192e18d464f52dda572464c64152d780ae04d405d8209190a4056289920e800f14d41da802b05820b4c0f8800725ae015c80a9265198a4b441048d610a26483c96dc3631b85499602b84df06d214149325015a02a370c1b18832a02b137c1b48505202a454296bc3e503b64b5c6ef52d984f2367296bc457088a0e8c6db838b245f0dbc58f4b3787160dbc8cc4b2d9b86216c6a84b199faa454242dc0550a0e483a3c0c3710686377a003c535076a00ac42d84eb1632001c02b8f8306c6158e1b38dba800f001c27590050da21e040ed807b019e0d0c6eb8deb070e158a58cc85b09d6401436a91e90a6a0ed4015813522a62c647c1915100ae015465d8cff1aa92c662da82c1000e076c16981f116320d8c6e785b5088a0b04335865d166d2c6616081db05a607c41648ddb0c760cac5888d9c800f13ac80286d10d56076c01582c105a607c41648b190136001c7c18b2d0b6a18dc31a832b16223692596c07b019e0d0c31a8ddb06ce37ca58cc2c105a607c41c581db05820b243f385b50c6e0cac6cc8b1186462c6242dc53503b60ed416082d303e2115c222885b245e2c44025816d03620e8c59692d7071636640918ce0a5af04c44b88b0f088a114c96b80ed165218d41fc52d78c6a33b2596c44508ae0e8c160813108a619ac1ff92d7161e25c45968b2919fb175c0768cfca5af0e2c3f38d991b9e33842da824116252c4603d8b11036d4b568089198a45f076c29a82c105a607c422b8445074648ba965c3e7165148be548922f0fcd216e0ed807b0a6a0b0416981f110b607f4067922f8b6a2a6242dc535034e216c7fbc13519ff082405d485b90b60ed4654808503b600ac96c869f0d52026c1c58d3490b7216c0d381ab1a65216e29a8515076a0b0416981f1033a33fc42d85990e1120ce1c5883299ff34cc588c63b1a81216e00a82c1059e012c27b87bb2366216c2f1825e90b70b3c229827b10b51e0e3c191592331216e95a85d28f8b030c108477f87ce090c588453585a614d40fa83b5058207c43e2802b10b61dfc61c804519164ae464184e919fd2cbe8ab86ee8eff076c10e86ef0efe455c91f816118ae011469a485b88ae111464e8c6f03b60e8c5978dca8f8b14d40fa83b50056216c95c87c509d633fe8c984c189821b4242dc2d3059214d41068211076a0b040f88457088a0e8c02581f50056216c67f8ff7245e076c10e86ef0efe48fc670811d02464afe6858d99256f09e48ed522f99160d8c95b4ff780fa1a7c350912f235608740ed8c8b18fa13a42e68c97193e48bc31a8c9899ff07d464e8dcb03b60e2c54881a71c2a0dbc7fb485b80ae4adc67f885b1bcd4ade42d8c8e99ff076c10e86ef0efe48fc6db885b8a4e09923e2d2b91906351c10e86ef0efe48fc69a47398266048c08e8d3319fe09e4088453585820b4c0f8873925721f1495b853518924afc42d8d2ea57f1ce495b853518920b0416981f1076a1f1495c802b026a4b2c96a913d25ae06ac69992d90d4246ac95e92bea5b300ac22b844d088a114c96c807d00ae014c69c8cff06b2350296cc1211a8233fc1ac8d3506c634da96bc02b18924b540e08d4304f233fc02992d700fa0dbc69a52d78a02137c22b844d088a114c35091e923561dec95e853119520da41328d38a5ab13fc293851b1a6e350c02b84df06d24992965c135151a07ec95fc0bb19511e660638c3c8a6b1e6416082d303e21ce43e2854b257213ac0b086d10f0215841c391ab257a088c1be92b9026a14d405d8cbe8a6b0b0416981f10a6a0c840988b0d879a053a29ac131089a0b2429a867916191e6695b82c105a607c41da87390f8a4ae4222844d08ae114c3cc802b190630e427591930d9a16b495f92cb190a4b3602a8422a597152c64184eb0056464c8ab87750d9a0544009801505820b3c9658c990a3606ac6448c8b065a4b3434585c509b613d42a08c9f04ba08fc58952cd8a12142c6508c8f0bb6325a965c5010a620dbc64552bf85820b4c0f8813525aa2a3295bc2c105a607c41da87390f8a4ae495b8c8309d6152c01591930da21e048d585610fce031495e8c7aa56f111422b83b507460b0416981f10e721f142a592b9256e13ac0b086d10f0246ac91f85610fce4af40628cb6a57b07ec10e52b79a6a2cbe1c58b0981022a423e2d2b90f89213605d915a8f8b327422b84450746372c1c589e28e730ed416082d303e2115c098844500960e8c39c8dcb193a33e41c581db12e22a440b680e7161d1e2628d819c8e73111422b83a3076a012c02282c105a607c42a587890f8a30e463e8739190a067427f851b256e32623e2c13503b61f141c58b09109a02ec969484d96121134164819d0a4a19ec5978591164d1f160ed8c570f8a35440ce85270a3636dc6e18369151d1f160fc8a8c8f13012c022802b02da1e240ed87c518ae33844268d5110b707e42868055043a46940c3484d8346048c6cc47c583b604c41c584e9247e2c244b88b0f0f0607e48ac9199068a03b466d8c41034e0dbc67847898a96012c0228c3918fa1ce464281a71932140495b4739826a07e42868055030e1b743c48595192e02ec63d83b1191e04743938c7e876b0b0416981f108ae04cc1648445026a0ed4426815502ba30d496580290746) (q (ReplayFast.packedGroup 6 0x1702296d2cd0a12315c6318c3925be14b462f52df818e31bc16982c9187a08440fd8b58a5bb14249668c6f1872316c75f8c3d018e316c6378c571872115c2228c5f073a0e141d38beca59f018c3d04ebf810a0ec475f52cd800e153461c8c570072138c6318509058211142968c5f07ca16cc62d850522be1dd43b9912f22ae16b48cc820706fa312427d85810cce18ac282844d059219dc2d285ab0a4207d46258063030d4b2e33b85a48a5b138c759912f0eea14b427f85030a0a31dc62d92c9881e44e26a4cca11a923c0c8c2805500a238c46b78ff719a14b1696285210a3a35ba962ce310a4a359a932c057069d35ce0998131009603f2439c54d236520d61ce88728a1314246c388351ae6313c809c36f1aed35ce6bb836b019a3602453c1330822044a41ac5091b0e20d4809802b190e115c0988445114e011402180cd1aee34c466f8d81073a3acc1c287250d2e058c0738994914f14246c388350056360c62788a71ae601f2809c4e31aed364e28185329ae747a43bd8d7709c614cc28085051b1e0f946be48a780ae01540298d7d1a963414293871e906b04d4099883500520cd46be88a70a12361c6bb8361019a313c02b84e3190e00e46b983e1202535ce6c188a71aee04d40998835005235cc6c9926319be0f9c4055263826604c407e4835914e35dc2848d87106a0dbc0668c4e906b05540ab80cd037620d26b9c133026218e46b980cd189e048c07e8cde914f14246c38133026a229c01481571a96141c6c08c871aee48be1b58ef8914f36042848d87190e115c2228d77073a0dac439c38511bd142664384570266111409a850910e600a419a8d771afa229c6c0839d070a4b2290bc2c1088a24064778580914f04d4099850910e600a45bf80071b0616dc19a8d7d1aee134c27982d305820b2422282cf0a8e18d4317863b0cce36546b9858303d61c249628d4b050e09ac4534873800e13cc16982c1088a055426a81eb1b0621cc2db858311df18d4333487385820b4c0aa81eb09aa055c00384f3190e115c22682c9088a36046bb839d070a16142d88d8f041a19e443989010b2223ba89bc5eb0ccd2dfe0998135242d2c86279854692e3083405d454989921622284cd831aee321c16982c90a12145428d85191b1e352c1068d7d0a92313c0668d81232a0e141af808115b51526031813506c6402c96745099aee0cb40158013002a001c2798c87059e114c59080430096313c698815109e225c46c78b7f1b0216dc31a85470c5e18ec7f48d931b2a35cc2a485c70a12408434b84bc96ff0db47c6901f1afa1c941ac86a51e023412590c00712e2363c66f8d77058211341648445059e114c31a862f0c76364c1ff86791b2a35cc12f83e70cde09045c44b099b0618ec59049718026005427982cf08a61f9e2d8854d1fd2151a3bfc6670b0d0ed60998112800f001c6bb8007190e362c1da82c105a607c422b844509d20e2c1d1877f03ba34c46c1804b19be0114627802b0262111422987e712e2466438e85ad161205e427e8d9307fe0f9c5bf80e713412c260258cdf008a313c099811d024634146b991db0226068c13384111a9634f46be497186de0d8c4b88d868fcf0114627804b05820b3c3f3836f1b0e18ec584825e8fcf05b456d477f888a115c1d18007190e362c1c583b505820b4c0f8877f008a012c6278cdf0fce2c860918d72961318d46c147e78fce13f495a81b1245e361a3f3ccdf088a114c6c983ff25951dfe22284570746001c6438d8b071613a41da802b05820b4c0f88d310efe013458487e704aa19ac9318d929613313c698838b09d2058454886d5038245648cc836312e3454c6be47e7871613a409880ff07c20d14392869702c11dfe698813112e200ac0218cdf01ce04c40b286d522b21dfc1a24007876a0b0416981f108ae11140038c9b0746371c3f38c6b008a4ae45848de3164233240628dfb070a0d7c58f4b21819a378c6fd835f07522c82584c3e5000e0ed43f38c6b008a351495c8dc7193600ac710825716121b448d591531c220dac6fd92bd018a3322584c2570daa456480f885b819a37ea3f3c007076a371c64d802b0fce35140258b091c220dbc89b92651bc6216c71091ed04ca1dcc29385ad259a359242dd2d10412216c6b2526586de04d402b850500fa47a405d920f0ef635948f682091c4144de00383b51b8e00ac64d87e71a8a012c5848e1106de138c66491510d3a47a470385ad0ef645d46b285310a0614147148de3081e44da584cdc716120d8c8a98de29613371c67a8b090d3e44bc2e68e230c6a381a584c11d00fa381c691805706b2378a3f3c2570daa47a43f38e1122a6378c02b836300f91f9e12b86d523d20dbc8a8807d230a332402a8e2125a208246b2477f81d225c229ac0850135001e00382c105a607c41da85350efe076c22b84450fce0e2c1d189e28fcf0b0416981f1076a14d40038c570efe115c22283a3019a076c3f38b08a3ab011402191d5026225c407380e9161e17cc59451d5826225c41608445059e114c13183ff161e03b4594477f805630e4022804319164ae464191d519321dfc31a8c968eff31f46418c8b058211141678453193e098c1ff877ea3ab13a43ae91570eea0f94647836123a9001e29a800724ca0f946475265800e0ed493283631915499601592651932) (ReplayFast.packedGroup 6 0x314c16082c906562c423e6c63b18c512ee31b86668433001c2a685b304321f3425d4b5b9bb60d8c6df4b538582111447748e5806200b4641488ba4d616923e6c4f30b061454160844d059211142d286670c5219da25dc00704f2142464c8c671b8600b425d8d4304ae13c436a91e90f9a3e0c8a88055198a3fdc6b047cd86c60f946ef44bb98ce16cc2a684fb09761f3427f851f0a4240ec6b0807d0d3a483c1da47cd8f9a222c0288ff71989222e27d854d0b66370c22682c91c06169444586769143012c95347cd9ac201541f2807d1bbe1a740638513076b16b43b88cc48433001c13c850905a60b040f588a10f9a32640e9854d0b6613ec25d8e03005a0f946ef8057043213fc5bf804b19e2047403e8d1f0d3a0ed48cb840324c908661f28ddf16a6015c016807d11ca1a840fa91ab04312d4e0988321165f129c0a748e58b6648ca445c2c1088a18ac70c866709da16041be92d48f9b222c31787cc9117001c22685150b66153416492ca8f9b14542848279000e15342d982c105a607ac27d84bb026a04cc0aa844508a618a41fb8667165e00a43e691170a8d1f36099813102062394474888b19fa1f32597c51502aa005492248a18a1209e4003854d0b660b0416981eb09f612ec633851502aa0b4c09982c9026a151c38481691896031c0148c3d041607dc43844bb82aa0b0416482cf08a60f944508c670a2a151c3848c63036218bc7f48c4b18a60a1c19584bb18ed22860aa82c105920b3c22988a106c6377c6ed85150a8e1c240d8862f1fd235546ce8287065612ec6f748a182aa0b0416482cf08a6370c28a85470e1236fc0d8862f1fd235446cc82870656374c25dc26b0646228213cc27909760f94596836f06d23522596cc5b06c2315a583cb0718be0dac62b4b0786de0dc46dd44bb84f2142425d8b2d06de0da46458b071b9614b469a8cb703ae081c59792bc960f115c226844508a634e45838de6965b12ec2848c3918de3124583c50109ca4b0410344bb84f22c1c61c8c6f18ae14041b08c5b18c614b461e81350266055419a8029009631040428c570072138c1968b030e4e45348a58c77188a100c293805901a6312c297826f09752c1e09a813302aa0dbc1b48dbf1b6e0cd4014804b19c21c9c08e8d0a8a5b0b4c16481350176452413242798a5a2cb413c8b5b005a2d4c5838d410a0a015c03e869d23d2465c3bd80c71dfa46168f68d3f196d3bf68af8dca960f2d4c583850905a60b2409a914b0a4e083405d8d73a5a62d62661c05100a6330c38f8ca49a8300b40998de71b6e47b427187750ef644bc8f4901900fa0f8402a80531ae635546878ce50222048c96c4b53965a09e46a0852d0a122d6c0038b071a92138c2a6802d09f60f945a984ff0a0e16a46aa81f5041232ec8a8869f0d4244bc8d59199043a0df49134d4987ca36da6a0c52d04f22d6c016805724952d6e96f8c9684f32c1c284852d0a562d6c0168d4104f22b948a081ba9a83141402b922300fa47a43bd915f1a692d6e64b8c8309ca00c496683e5193a1404298841725b92cb6284852d165a325c5ad92df1906139401892dd23d21dec29884ff0a064b246a44b2d8a5a35045968457088a04d40998d41073a001c27d8155160e0cd40148efd0a9a16140b48ae4a2d707d49684efd88ae11146a0839d0a5a2c1c77e916b1b7e0e145f9516b8a5a350409a813302aa0cd4014804b25ca33846e592e722d53f564538d0a9dfb37cc9728dba9a8314242968d4104f23bf497192ea9dfb051477e8d470a023be469a4efd8a1214b46a082790686033a6a0c02d026a141402b91a11e0605147c68efc960f14242968135160e4b840168d41165a09e42828057244646840a283a71dfb0ea46a38ca9241e02ec1048d2e84f314ac22b844d088a114c69c8f03230a015402880531bce355465d8d0f03fa3bf413c81c099ff36dc9118d34965b00b42958457088a04d41ce8fd51b6e36ec28291a11f1a0ea46e58cb719fe2cb27eac02d1faa4b1c6eb4fd582aa04cc0988135070a3be446f8adb132a1414014816d00962ddc0738ce49a8314b42848b0725c2115c0998131088a114c09a83351faa37cc9758d4102aa00a46df839d00960e141fc8ced132a03a45f752eb9e06461402a80511c1635747fb8cc29fab14b458392e10a563f542e052e989a21622973c775225e047445392e6a5cb0cd49728775225e4ba4759811d114e3452972d1ed22be13fc28192c91c613f567ea92e4a5d304cc09a81550052012c6748eb319c14b9e68a8eb31a154b96016915100fa015402988a71a023fdc65252e383ae081c78186d100a2014c8d5821d03ea229c9688ca4a5c3325c5ad92df190600c47ea92dd80fa014c96e52df96b60cd4099813502aa00a40258c7d023a4b764538c7e96b7323c2828057040a322a583c52d160e2d6a966cc83191e488e02b922296b7001c2d9850916b6322c64e8c8f006647b402b927896b72d6c6e58de70a0a2d4a5adc50116a636dc75f80c7196d2d4e016915f0ef647a48a8807d00ae031c65d4b078a56001c2d985090ab20b4c09882c9026a0f341e5914b16fe149c10680bb25a625dc5518b5716a62d540dd816d02d22cf458382e7256114b628482d3089a0b2463192cd18de4b7419a852d018e30f4108867903f62d6c3378b0318ed14b629692cd0a56))))) (q (q (q (ReplayFast.packedGroup 6 0x25a616082d302ba07ac0478c390a12075c003827902da08640b9896918b631bc1d39195164d25c64b880ce89770b042228547097606da4cac4f31329023e10c808f06ce0db46db49958a9a16c45a98582811f08640478995191d2dde1d38c9c932b015c35b8c8b00fa1a7c350912f0e7e466407284ab193a468446ec3a925ae31ea047c50904f205b410c8173000e115c16982c1088a00b4047815d12ca07ac1ce8db724c2139e7c68dca811f14240b68279043205cc003845705a60b04226844508a6023c0f58d391f1a2dda047c08f005a14240b6800704f208640b98457088a0e7446e8adb034e355402a807d0d3e1a7435485ad0a6a108c273484d9b96213465b48dd80ae115c0b68445073a023c016850904f208640b9800700fa3e3434f86a90a6a2374273c1a702aa04cc09a84e724c205a446f802891bb115c0b6844511b921360fe8d5089cf115c169844d059211142298135041a2132072c3a70781023e273869d0b5a1a7c28481d703a600b40b6800704f208640b9899501ca3e340478b779a8e25a68ca9260811f3e34197912f03a600b422b8131089a1114229839d24c2372c8cc84ab096213b48d08e2f075222848ad8cf9241e359c0d3808e81cb44bc0eb81d308ae04c42228d37073a36dc930832d2332379c25884ed084637ac6aa88a1034e3394047c969011e03924cac50902da09e410c817308ae111402b80551aaa34dc0d388dd873a2b6a273c50903ae074c0b68279043205cc924805700aa014c6aa8d371a1e069c61a86e300960cfe6ce812319c905ce22b81330262111409a8c9918ce37dc6ef802d06ce0cbc02b84e702e6075c6a18155073a370c4ca88dd11be023c014804b19e2039434f807c81cb44bc34780e5067d05ce64c8c671bee377c273836708ae04cc0988445026a40ec6a18155073a265458f88df0052012c0b98cf101ce2dda81dc4e700ae0d9c01681351f1a01f47c18e150d3e12ac3548535198a483c05d82091ac1139e1c28dc28433142413c816d22a637dc6338c99026a04cc19a821902ae00a40158dc312ca350c0258cf109ce047468f44e7826a04cc19a8157005200ac64c8df712ca350c0258cf109ce048c6d4496586da259412b501f8bbe174a6a0c1571a813bf66df836d1be5350627982cf08a6153426d86370c62174a59ec07d2362108a554cd5906da3542550cdfd06da372a54ec5df0ccd2596894901e90fb075c58f4219a2a605b413c85091932319c6fb8d611b860154016838506da01f434f869d225e16b48cc84ab0ee2061c8b58cc482db09e4284821902da326470a8c6710fa25948a08d6100aa108c36d915722962dfc0258dc304ae350a4b2c50904f205b4633887d043214b464c8cc51c2a33c46e18965228235824b2c32d010a0144016815308461b6c701868f0e4e034c68f487d84f205b443e8dde910304cc098804b240d21f613c816d18ce086470a8c990a12370c1b18ebf018e33120b6c2190a12001c16982c1059213cc2db816d03d621f463788810a8e069c0d88c4b041a3bf2440cc6f05a60b2428d8c4b041a07e4631863b1a8121f616082d302da07ac00385b70432142416480c7042222044b2887d0e124b4c55149658a12031c16982190592084400385b712ca146c9698b3d155925964408509018e0b4c10c82c9042204d409982c102da07ac35b8155000e16dc2798131088a114c5508b3d033a4b4c81d802902e6012c1fc914900aa259454e807d15521a7407685ad19f2468c6515149990a359c6aa8ebf195540ee969882e967b086406388810a120b4c1648211026a04cc160816d03d605540b481a700524b4c4384aa182aa04cc09a83351541220609a813305820b4c0b681eb02aa001c2db84f311022d6c19a8519154300a40b485469103086428480c705820b4c0b681eb000e16dc38492d30592084427982cf0c7621f42a385190a2e2dfc1438173065622045508a9d05262a7a440cd9d06c6366243ec0070b6e0b04169816d03d618ec10c8509018e1c2496982c904220554099813502d200a45a988810656129c436868310f925de10692d0920313cc16084450a8e132448046b7805a00cc645416d84320b4c16488590d6e4b4410c850912ee4b4c0b6497785820b2481d424b82260a220b6c24b22a605b48a48b5b15460abc0db416d826604c409a815522922d6c4388977154600a40b6804b167a039c676514985820b2431d832a8d6f1adc09883c9029d40ee28d819d03560caa35bc0070b6e0b0422285870d6e199a699cdeb1c5e34fc6674b11991236746cc8d3300ae13c47c146b7800e16dc2c38135026613cc2c284d309aa00a401581310c6a18a42f685eb0c6e1adc3dd80ff00991ade12582190a12031c9698b111c62359c66585110d6d2c466ae850d0d6e01548968cb28d6f01443b886e123d2454c5ad807c849708646378c390a120b4c164824b1896083428692d1187a021402d86b70762454c62d424b8a12086400384f30b6e30e412585830992151c0d58c390a12069c62481d7162133f68c6809a8497315c63784f305a60b24222845319fa1eec625820d03f240ec0d892b5049631cc62083ff07ce2aa281dc5b70f76312c77ec1f91a83314c16082c906560c8c5a647bb85820b3c28d81a70f7630d439185ed00960a8412f4cfd8b6e31240eb87cd1623) (ReplayFast.packedGroup 6 0x33404740e5811e001c0b980e50a42040c0f98df7035a088439141f3811e05cc0ab81031b7604cc09a884d03e6011401483351bae0d8441b41f38206324c284817301ca2134290819d03ea023c0a2820703e61b42426c08f02e6055c0818dbb09c6324c2848133026a06940a2900522ae1dd40408029066a375c41cc36103fb14148af4103811e05cc0ab8509026604d408181fd035a069441c833510f920e641c8dc31a86377c1c2803903ae13c48c9835f2252466241cc457089a1114229883510723acc77c87250a0a1a5c1038d38907336dc69a85050f8b081c2728ea483fb1f1444581fd106b0d941b58db683fb222c3e2817301ca14840ce81f5020616340c081fd1b6e2134282805d010a0ea492b41fd826a04cc0b9815703fa00a40818457088a20d20fec88b0a121f140b9808f01ca07f408182d3058201140f58839070a3acc39087250e7e1a5c1e0820719520ea469b488b82e60394290914a9073011443a8a8e8f8b001c0b98457088a023c0ab839d01ca1484391822103fa142408182d302660b0409a8dc3070a1f1419a8029008a010c0f58d4319e2075c8ea47c5998a370c6ef835f07522fb2110c5210a9a113416487c4820705cc0728521000e153422682c902061c8c1108c990f8b16c4445422182e6039408181fd18f6023c0ab8c8b026604d41b58221008a00a419a8c8f0e770ea4471422182ae322c1b58c7b026604d41108029066a323c1d488388443322c0218c7d044209ec65085031e660f9c64f8639192d08860218c7d19060b041678c8904b608f455b4103811e05cc0ab8c8b035a06a40d28c991912320c040803f09c60dac0998131026a00a419a8c8f0a0a3e2c3ba912f22ae40640b1918907c208dc0818c7c81cb115c0478173088a055c1ce897701ca0b0416981a503d6001c040897081cb25dc047817302ae1424099813501ca1cec6498df704420cd4713802903ea01140a284c1040d08864bb873b1bee37f40478dbb192614246eb83611d7e088239dc08f02e60b4c164873b008a2dfc3e2473b8a12023c0b9897701ca0b4c16081eb2282115c222839d15261cec5758385163e0d7c1b58dde95d736dc1d38dca92e304cc09a8029098a134c2e0858481cb074c57580e512e12bae0228c3481cb21d4072836b154b32640eb8d4281cb03948a0821881cb21d41a380e50e762b72072c1d7070a350c6a38b1501c925de047817305a60b240d6851b0f8b1f140ce49719926075c0a2487590ea322a13cc0eb233d05ce13c81728433115c226844508a6323c0eb8d3882e70b4c4b881730a12001c164820b12ee0864969868d0dc6212c10386d522b23acc961484b998a07dc6b046e39a5e07dc654468d8a9a48b210cc50912ee0b24169820b0d1a0b044b881eb0432133c42581d7229634da10cc17305920b4c105868d011e115c0998445026a0e7410c86e3005125de16482d304161a340b9808f0a12323c6428c7b03ee1b8c5bf914a8dc7115c222839d01022a9c55183b915491a360b9808f0a120b4c09982c9026a1b8c13c820b0d1a321463d83a903ee2a9c43b887d810200a2346c2c905a609e41058457058225c40f581730a121114575839d12ee0e1443e8d2f0d1a32a428983a9010a07dc92b4b27875232a2575c35f12ef34d465b8d5103ae0ea40fb8b0a92d30b4c16489768dc709e4371487583ae34d2371c2c105a625c40f5800708ae11141ce81730a120b2410586e310ea4b4c930896892e305cc0478509000e115c16981330592111409a8155008a0e745bf8029043209e410586e310ea4b4c91985b112d325a46b08cab1aa20d941d4805d1dd125a628981f7196e0d7c77c8cc490eb21d443c838511bb0ea465b46e3990a31ec273c3a903ee21e213cc0c3011d086619a808f0a12323c6db838501860cd46aa82d30592082c65d81f710e905ce0478133026a05cc6eb83350432092e0aa8045005108666ac8c93011e142416982c1059207ac0a281d70186082c65f81f7151a020495d41739ab2023c0b982188443030c65f42199926023c284851300c604d405d8cbf03ee484436e81f3a356087411081d303ae0c8c0a28da1008a06bc61a417385a60b240b6c0c30415023e16982c9026a05b4273897102da023c62f82191bae015c35b8509192605cc0a281f31f0613c46dd41738a1205b413c821902e6023c62f8dd70d6e146c2738dfd0a16015c0d38dbb0e460d8c03e869d232e499420186e3049618bc6f9424b82660b24167824a8dc71b8c13d8d150ec23802273c4e7000e1534284827902da08640b985b10a2a16a40478c5f1bae015c35b82d30592237410590151ab12376003854d0a1209e40b6821902e616c428a85a90412033a273c16d0432023c6eb8c5f03e70d8c6dd408f83e61adc047850904f205b410c8173000e139c1dc873d070a323c46e873a8e7b36dc02b83a70752372c65b854d0b6214542d48209202a354239dcb77191d139e0f9821909ce323c1b3816d2342142c64e92d7019d139e284827902da08640b9808f070a07cc6db8367000e2fd42d884e683e7023c61c838518ad023e003850904f205b410c817308ae11140478c3912d231241ce8c5703e649842d88155026604d447e802902d22baa0f9cc5b06be00e409a8c6f074e142c75f80e5187a1cf439d80bb225e1e1c0fa81f32331)) (q (ReplayFast.packedGroup 6 0xb4c1608131026a01040f680aa81c713c401f91af232502660038c9b026604d40aa804901323594071810f0052371c19a8de300c6144c12580bd18d600cc907424b800e326c09a80490266043c6c5815500520cd46f180991aca0b4c1648cc90416139a087c10f1bc6038c04c8d65012233246c582d3059202b41d481f704162d52087c04f01c602646b2806b00e201d46358cc91a46371c0198d8b03ee042c03e8e110d3a16b40c381830a2209a471486311b59038e58580e300d6043a071c007193601240aa8133026a0e8401440998132038c635806904960e8619a810f9b8e0d7c6f140e3961e0266071806f00d201dc0398cc918d6348c04c8fd71bc502660d1809881c7001c64d804902aa04cc09a8029066a378c048873b1991024600380bf1935001e046897919922c5458f8965155e31ac4bc8cc9076e02345ae8e11000e00b402a807d0d3a465c2d6869f02a6115c222808d074204c4038806d1bc6348c071832f0a2634f41a781b1021e272c4a380910d1d2d765578c6b005a015403e869f225e3acc6e34b1f9aca01bc04749659a8a25946e34b15955e2c2e5878c6a92cb2abc635802d12ca362a557c97919920234557424b826604d41254979811a2c5463589790752378c035800692f32c7c6b280ad076e115c222808d07420b4c1608131059207c46c5820b03ee25e45ae809516152cae1c2835f17d92c7e58a8c6b011a01a40034b15815a0edc046807b019d2c3e1b68dc6960b080428683ab1e75093e1b88507049d2bae05c808e955f019400349f580e24b423c0c3670f0125de291913883cb2c1c0f28dba92e336046fe84231ab1222e164867890fb36041d38d7c909b361c1b48d7c90670dbc6df47e7998a0d9465d47cd8efe1e661d583a91bcd1dfe22b844d088a114c65f915b074e32ea390c63b0b810f161b283c48e3b18e4333466d85820b4c0f885770592023c03b8071041611342d992d30cf22abc55883cd0cfa2aaa110d2cd1931038e6918099824236b2001c099044215140018c3d189e038c16082d303e2031c61c8c6b03b6115c2228c5f07420e1c5954221989e0b0416980e303e231ac61c81db137d038e04c808f000630f40388c5b00de312c2898c39189e013c00680e303ae1c8462481b118a618241108c628c13312c6278c6f096307e489640e38132023c0018c3d00de312c627804f043e31bc28a80e2844302640af808e843f07e4939842282bf13cc00d801d059e114c28a87e681c716c42a680b90b5102660478003187a01c462d806f1896144c61c8c670132317c1b28ef918ad02663cc80039872313c047800d0006316c03b8c4b03ee038c0af8c6722ea1b748d5809918d61c8410e415f989e023c0018c5b00ee01d416480ad05a6082c62581f701c61f346228c4b05920b3c629828504d22a7a071c15f01c6000c62d8c4f011e01dc62581f700ea311416480ad05a6082c02782c1043e314c0d88631054e07ac63b826f1609087e0fb8c4504d2060c36e91ab2451057e071800318b6313c0478077189607dc03a8c45059202b4169820b18720b3c0eb8c490362314c142826913e9038e047800318b6313c03b8c4b03ee30e4027800d058204c42228c67037606fc28391750dba46ac10f809918d613ec927821d0642074c0a7817f07920f34129877e8133076c10e4003815a033c04c80e3189e000c0fd8c6f0a4207d46318347065e30e4042815f034e319c1a38c5709622cb4110415f811e01cc6228c39189e013c006845705a60b0422282cf03d631240eb803702be31043048c530382315c31a899518e6097463583a3047e0e2c5874609826604c40d580fd18ce0f845968f3d18ad057e01b81d702a2034c34486cd040e057c63381ab18a502666278c3905a60b0404c81eb189217160eb89be83370e043874099815a033c0718c4f000607ec63781f50336026463382670a42023c0398c45068e30e400e8c57165a12c44198c6b0a9a13ec2d391b30cda171430f860918ed02660478073001a007416982c11fbe21f40f840039872315c01c8c4f1872318c04c82d3015a0b24108821f00060d1c25886ef894e0f3a258cc570b6616d46358c67165a20ca001cc57011e313c61c834718c6038c0398c450132063c16980ad0592084410f804f00060cbc042800d08ae11141be83cb07461c7439085350d4e1a24258815123321bbc624472183a6213238ec71d0e421a243558151013631240e9925e8007129c042804f001a000c0698c4124c60fd41f08c5718e613b4445871d10931ac405746ef8e122cb4633421f815a033a04cc0ad019e27f463184a70262053c190808f01c60d1c1978c39010a313c02782d305820ec4637852112e231044bb85b3043e07c463586ef03b6212404c49779872313c16982c1246607c463581db13b525c6253800d24c60fd41f08c5718e600e4276888b0e421aac8d5821f246631ac0ed838b0a69087e2d9821f03b631aa445cc5720320d14596837d18ce16d41e740e398c602b4627808f009e04c4625851303ee033c253814f0642493a04cc6a9006a1a3c07180970132074c0ed81d706fa31ac62484fb246d21f62a6852105920b3c2798d412366183c144484d83ae497c62445098c26106a110d233106631aa0f9c133026200bc472920718f905ce19188ba82070ec443c408f81ca) (ReplayFast.packedGroup 6 0x63c3368875044201b41d0802d190e323c63f81f3193a4b3c09084e1191218b464f43a18a0e023c027807d0d3a47a42d6877b22e60e840fc915f1aed0e86047806d1bce349c7058769024238c43198db08443023c0278d871932358470a802d1679063e03c80c7031d07fe0fa8186831f063c003854d011e01e4036806f0cda088457581ff1bbe358468f8769074238720ffc66d00f20884047804f03fe1b848f486b700f907fe3368079031e2bac003854d011e01b403783a103fe355468791f11bdd07fe047807900da01bc02781fe84431e046fb83691bad07fe0f9802d03fe2d846b08d1f0ed238720f9cc9918fe321465083690ed1063e047807900da00340c7802d18fe04840f98c88831f023c027866d00f201bc03680070b66063c1108b611ac2347c03e85130d3a16b48cb83ad9a7a04341a74221811e013c0ffc3692495063e6ef8c8f1bae00b41b8924a80f319b403c818f1bbd07f61608445032b041422682c90ced063e6478cbb109a2c6203cc1950cda023c027800d03fe0da4282807900e60884016807d23421a7435091e9232e46ac3bd818f03fa461466541fd809e01cc652876119a2141400384fb003a16342a681fd23662c7c7c5418f811e01cc00384fb001a0ea41d881fd1a0a3454693854d0a4216cc2d481f5031e05ec10ec1d3043907f6027800709f61d840fe8dbb03024b1400e80071b96374c2a685b30b4a182c8d942218a0a0da40968c2d18f6088434f869d225e465c8dc834f075a0ebc1d486b723f6322a110cc7f162a048464440798d6e01ec04780790a0a0da4027807d0d3a16b48cb834f080608842738caa84430da4282808f009e01f434e9197069e100c2d682c905a6082c03d80790442352c273c7ab1a790886282836923420ea4003844d059245d48a48d590a9a16cc273421989c646620ffc08f009e361c64c8cc5005a2d8403e869d0b5a07fc68f80731ac2144c3b841ff800e361c6628c99011e2d8475f8e15032a19b403d810700f214840ff81f5161e48ca0ffc007001a2d8475f8e150a421534027802d00fa1a74358808509f602cc0ff83a903a637dc0bd85b3031e16a20ffc02d246201f20cac66d011e013c16982c9236a239443a807d0d3e455c10c819503ea082c0c781ff1b0e350c2e28c9883ff023c02788e500fa1a743589223195207fc64142199bbe35f410c875d1a6d0656047822100f606ec0ca804f11ca19b443a807d0d3a465c5bb850523422c9c9118aa4964f01ec003854d0b5216cc9118b2706b52dde047804f11ca19b443a807d0d3e455c6c38d431932095c6e1487596c2377c426c36f1b6d088647291b50cda21d4426822116c208644df4b6186d24b6a110c66d11ca21d422b844d011e013c222845300fa1a748cb8221154a34e2110c8e5109a46d42e28220954b32a469f8d46909b21346be8caf1b0e363c2808a8d8762468243ac07b019e001c2d989d48cdb023c03d8071019e01ec04780770cda06ec164807105a6082c0278007165621d46b08d2f1a9632145468d5090eb023c02788751b1e38546a38c9d1b962a361b78f0290eb23948da808f009e2d8437091e900fa2ddc1008a8d186a21d41b78aa4986b404c6c34b618a1a108c0c38881840232ba336c2c9011e01c41698077041601d4027800d00f6001c33681bf16c22cac4408d8f1aee352c6578d87190e0dbc8054881910230d46658cc519563cdc65b4c35962a1a748f485ad0ef62fb43c591a31c292fb66b08d6723da3542595c54d0a3e16cc2d4488196560dbc6858881023a3382595cb2b1a3d2dde662836f196d2d8603d808f16bb01c40674b2b91020474678410f997e324c6ac8b15010a07dc0874b1f89c217246674b1580fa45440f9466d8cda361c643808f00e232bc03b8d4b009e01ec809900b162a363a336c08f001a001c27d817b059201c41698077041601ec58a92d3019e19b45564b158592023c03882d300ee082c003854d0a3e16a4587c5b3019d2c2e2a685b124892abe8a48d4a92f3012427d81e902f5259610083b113f9216e16084450b0e161427c86668f3304cc09a84d309aa00a2072c0cd0192039239dc44d020e114c21282c905a6082c6c08caf1afa352c6c78d950f3208042028b6089cf16ac33b83a18a3a16a2125c457088a0e74047806500d636046578c871aee35f41d48b2a800f001c6e3410f90921a72003c10f049601a463580331b1601bc66480771bc60e84027800d000e37ec16982c1026204d403e869f0d3a44bc8ab91971a7e388427384ab0a0a4664708837d0b6a1c246a281ed232602ac95c44e7821e092c03b8de300de33241d0806918d600cc027807d0d3a465c69f8e2123d21dec0038dfb08ae111470384a709ce0f3c06583a289cf001c6fd85b522be3842125cd8b0742043c0278d65049631ac019873b1bc6144c27380071bf6041c06380788e77362c6b2824b18d600cc1d0810f009e001c6fd8071199207dc03e869d019621240428c9a89cf348c0368cc9096e1dc21d0c24b18d60dbc1b18e111bc6381c08780751a46048431d8dac8497001c42d410f800e37ec04cc0cb011d0246099813502ae01dc0144007813235146e3803f076e111422b839b012233240038c9b026204d40878c6b06da014403e80e30d3e074c89780ab008e33d409185cd1b5a381c31c8e22821f))) (q (q (ReplayFast.packedGroup 6 0x4c00a8195858211140ca85a48a5b0604015800d12d20ed465d8cbf0e5e332a1dac055030201f434e85ad232e108c4b88ebb1bcd093e006808f0092093a1d7c00d011e012403d81e5049f16dc1cb89010c7606da0f2c1e506c60db46eb41e58ac636da054c5810152160a0c7c00d22a504b6006915300f301ec0038079025a30d40c7836906e20dbc5838833074236dc0f2800d008e338408e8fd483cb0cd40038131026a02440558d510182074c0f48507196e34d43b880310eda1d720c7c12d00f2370c1b680cb1bed04b60968d871b8600cc1278d61075e377c0f2851300aa01f40c783b50d390796096824f1ac2015403c8dc3006601ec00381e500fa350c34f84fb12f207a40bf912f037e09441298cf10b9a38621d7c12d049e358402a80791b0e370c0198007026204d41d7800d00e20794662807d1a861a7c34e81e9225e16b4055921109cf0df490a43af866a04b403c8133026a0ebc6a18155009200a21d7c079049e04b46b080551b8600cc03e869f22ae44bc27881e52032058c02380eb19e1093e0968079075e0cd4048804719e2048c1278da900a64adc68f424f825a01e46e183af066a0244023824f19e10ebe6e18033000e04c409a8ddf00ae0ebc6a181e9009202ac1be839700fa37dc34f912f233202fc2558cc508af0ea48d043af80ae370c0f2804719e2015c127c03300fa048c34f8da9225e173470c86391c0507966e181e189e200cc098813500fa038c34f81d3225e4954055412d80f201ec00383af066a171412783af00f2115c0f0812d068e35220f0c079075e115c19a81e10122011c02486ce83c301e412784571aa2079402a807d1aee4b4c336412d800e0e84046812d026204d4006804f00ee01c405581e91a6a01f46198d5103c232da22bc24f075e01e400382d302620b2409a84e708ae00340278071041614b41cb8b2b0156074c0f4807d01c634c4371866c8a5b36043728d5888af139c12783af00f2001c22b86a51ab2015429646a585a60b2459580c1041514b635285070a5a483c372ccbf096e1e2a296c00705a60b2429646a5800e0b4c1648d4b1b020154283852d9656483c105445789ce138c12783af066a01e403d82d30592083422b8d4b1b02363c02a86a5009206ec296888115451a960038397026604c409a8029015605540e980e31a61115e0f292d308ae014403e866d8d3a47a42d6877b22e62fb222bccab08ae01543d041e580f602b422b80c10a02356402a81e489cf01e41d7833501220124023807709c6093c003872509ce336467491ed072e33e42a68ff70b66328c02880e303a6216a273c3af00f2138c12784e70d3e44bc8ab901900ee0cd4048804909c61b92273c3350122011c02484e30e4a149c03b807d00a2330c7fb91ed08af115c226844508a6456c0608dfc849f0ebc03c866d09ce00340238049049e1a947fb86cf09c614dc392c00d0eea1dec897915723d2406403e80530dca33544538cec8dcb1a2c39c46cf9a6a33842728dcb0a0214c43ba91572312047495f46a58092011c19a80070d4a34d46708cb709ca014403e869f23d2455c3bd81630a62090c28185011b9e374c3678dca8d4b012402386e50e4a44bc352877500fa457c02880530a063294668828323b51b9677a84e32032455c29b877b23d201f40288ca90d16328a367c54d0b9213e48d9468b81d6058a127c4e7001a19b41d7824f00fa01540298d01114e3572127c07909ce012402380130cda0ebc8f4877b0d161b3c02a824e8d9f47a43bd869f225e0cd40038d5117da336c2a6851f0b9a457c6b5850309f235bc2e484da8d1734d469784e30c9f141c29844e78cda0ebc19a8079000e04cc09a80910c9e0df434586cf00fa1a7c34e912f0b5a139c8c78d351aa205543c5802900e232da367c133026a013c02a802902aa34ba345c0790cda193c1d7833501221a2c1be869f23d244bc3bd918f0dca3542327c3af066a02443368079026204d405581d30c9e1d7436a91e90d1701f402a8051017e32aa327c007026a04c405581e9066a02446988d2f00aa141c03e869d23d216b43bd878b22e6457c327466d875e0cd403c807b000e17160158033006200bc04885c48c9f32dc0fa89f48b8b34d467084fb12f207a40bf8251037d0ebe03c8007075e00040158033006200bc6db85050b8a33fc67081e9254e373c05f8cb71dfe0ea48fc45c5800e04c409a83a1015607a469a43af8c9e1714003866d00ae01f434f912f075e0df410c83a0875f015c03e869f22ae44bc003808d026204d405581d303d21d741d78d348cdb001c09881351bae0e5c06080ab1976074c0f480511a6e01f4367875c8c9f1714327869f00fa015c328c051017e32ea327c08d000e115c098844d088a114c09a912f22ae193c8c7837d0156074c0f4875d075e34e2327cdb70a0a468405f88dc8b8b0124023808d0b8a1a7c03e805700aa014c6728d551a1e048c95b8d9c8b8b33fc89783af19ca048c2e68d9d1bd618e46ed43af89c60cb409680570a0a01f48d0869d23d2465c3bd834f075e193c3288c3102a21a2a273c37d072e36048c78d76875f123428284e31f1646641b9875687430e5c6dd4221806635da0f9c1e90155063e02a800d0056483a03cc08f009e19b403c806f031e21d40f98c85005a01f48f4877b17d907ce047807900de) (ReplayFast.packedGroup 6 0x1a412592d300d2019403f82c905a6082c4e0407981c602a45ad80e3015201e40f2410f8762375a03cc10f00f104b61d88b62815301ec054808f00e2033c03c80a9011e01d428c844d08a6043c0968631083e0d52096cd1b02423692087c2c1059218ec1958131165d02a605f8007066a02a4048807905a60b24105821d00f2442c19a80a9012204b496982c905a6082c071844d059e032c5548efd15422c0c33d828f021e0db465b8d0b1ba60eac0cac26f1685043e68a8e0104de19bc5a340e3825a02a4003807905a60b2407185b7021e0cd4048900f04162cac6b9410f800e01e405480e303e616dc0ca812d09e636dc087808f003a006c027807d0d3e1a7489785ad03c201bc6aa84231bce153428a85a50b5207f40fa858109ce061a0f0c195000e01e405480e31b6e043c647812d03e6023c027807d0d3a1ac465d827f010a379c0fd80ae821f001c0988135072e03040558cbb03d201440f08d3681c7038c0ca800700f2043c12b833f1a6e02a46db865103c1095e096819501c6043c054800700f213cc1608131059204d46aa805504ae05544bc81e91b6e06c405580331b3a0df403e869f0d3a44bc2d69199084646fc2768de71bde37ac2a685b10a2a172419184db0656234a12bc0e3032a355402a812d021e001c03c8d37006201f434e85ad0846379c2a685b10a2a02fc16982c92321038e08780bf066a02a404880e300aa014465540e385920cd4054809105a6082c09681350266095c01481550f32043c03c80070a3248940714257821e01e400383350152024409682d302620b2409a804f00ea01c4105821d25a6038c4bc81e9036202ac1be8257006601f434f869d225e16b43c3919912e212ac0c38cab1ace12b41d5859484af342c0908d98843b146492040e381c608746dd8971006612da071c131026a351c6e5803101c601f40e9869f015644bc87e421d826204d410e81d301560df412b84230dba1b8439f91e9078201f41d58033196d095e6978d5100624044811421d843e34bc0718d50821f01ec0478b5d015204b40ca808f021e0874027801b003a001c03c84f300f6323c016807d0d3a16b4067806f1aaa108c6f3854d0b62145412b410f809e00746eb809100ea01c468a810f0242368210ec37d011e01ec5ae808f009e06540968079000e323c110802d00fa1a7435085ad0e7e013c6f384230782355403787cc832b065435b8195006200cc10e8d3484af16940fe8580843b001c03c80a9032a00cc0968131026a07a419f80ab0742354413e80bf196d07ce0188033026204d435b8d35072e07ca0cac0570152001c098813504ae065410e8397018202ac0e981e900fa1a748cb8aa501c632dc69f8dca843b065412b8057068e04b40548079000e087419f80bf00fa1a748cb8aa506b61dfc3e68d3f1bf90d6e02b807d0d3e44bc09881352342171428581d301560df48118dca867f069c4bc421d817e0cfc1a391a10efe1f341da8d58832b095c003807909e615342d881950b02029c2c1419580f2145400385b10a9a095c02b80a909e601ec1698131059204d40ca83ad00fa1a7c89785a903ea02fc105821d01561eec1be8397075e408c8cc8ca906b612ac22b43af80ae01f4350873f000e13cc2a68515075a0d1c6dd873d0781087602b807d0d4246ac10e812c875b00748de41958a2a16c42a684d709b206520fec54d03f909fe28a854d0b620b4c1649191011e006c2798515003a153426d85b1059e114c1d685d30bc6177c13f91b50b050eb600d84f30a2a0074585433f8a16144c6b3425780ae01f434e85ad011e01e403d80070442095c067806f00da25c480091970b5a015c6b38d270a260eb212bc00700f2023c110805700fa1a742d6812d09e616dc063833f0a36015c03e869d232e1c24552869f22ae0d1c2a381ab162240846998635192e095c6df433f868e2abc9698f848443006c00e84f30a9a16c428a84db0b4a113416485f4825b001c03c812d1b1e14542d8854d089a0b246c185a50c5e19da096c221075e04b46be833f0a1621f48d043af800e01e46bb8033025a35f419f8057075e0e5c047807d0d3a360c8cb815f1b1e34fc0638cae875f001c03c8d830b6e1bba19fc3631aed04b66c1812d00ea341405480790a3204cc098811d19be03f42148354825b01e419a80a9012204d40998029000e023c3cc8d77025a360c6a582c9059e176c1ac8d95051e341413788a2825b13cc1b68d811b0616dc1cb92168153003404780470152337c5848078815300340478047005601e400382d3059204b4054851b075e12ec2b18211033a06ac19f86a5024600340478047005633e43368ca28d4b36c4659866d8a162a322e2c69f0d3a455c8cb91b90956142c8c98d468ac70034296c0bf011d12ee006808f16b607942db839716a6027c2c343af80f202a428d800d011e001c279854d0b62158a054c0a9025a0034047800700f213cc336800d1aa235541b1802b1ace25a42858a8d195502a6096800d00f2001c0c08055075e2d6c05484bb12d24b4c296869d0b5a108c0c385131bcd14b6015807c897716dc006808f09e615342e240a9801a023c09683af16b60604024800700f213cc03d852d0a9a16c428a84bb01510ebe0c0812d001a023c003807909e601ec1d7824f0a5a19b62a685b10b8b14542b1c0a90a9a)) (q (ReplayFast.packedGroup 6 0x77476141918322083a595c6010ce12c9e32c921c963f0bc48a34ac988f22b2258cc2fd23b92c5635e81268f0317cc3c04b098be611f45844b11863649aa587c25b09fa097a585c075022d2c2607c8ac8960f097427d8716960b0cec1f4843707192c0e0dc81c100d244f2575c04301f92b262149104955f18541444aa98a8a3f7a552c6c50d7a0492550c5450b85228e36588a2951b0c5c19541a1825e06824fac59b0ce9268e5ff812a92e311a44b8499588d20b844b8c0e9027525a62bb8f87065524ae26684d30b49240600a802701f923962bb85ba91c30bbc88448dd87b218342f1873e914f0d8473e48a38f62197a440c53b09b521f61148615050d05d60ba825690f31d1435d487780d21c8a43ac1c1037201a48e3486f80d23bea35cc7010d711ac623e86b08f270a5c56445dd8f26177242dc2fd0f9921362bb82769097147431348358bda0eb2419c5f102de09823f3c57724a11f362ba86688f77063414347ab8a8a16ea392c15b0e491e860cc91228f3319640e582d88f1715140b381b881eb01cc0ce40ef81de03d4014478185f647223b8c30914051d862a681ec8ebb12fc9294757859a0afc12e473f845a174a38bc25d04be012c0bd46bf8d7e1c5a39ec92b1252136a39dc22d0bc645ea39cc46b08de268a397c61322f11c9611580288ddf17c431f46e58b3e1702351c6230d451ade10686b704211b8e88e8eb505b11b3e1838a2a8d6f01bc39146b181f2051a352c5a309b51a8e30f84da8d2b064c0dc468b89b618640cc82868c33183c30c84da8cf705bc0dc466d82ce07022ccc5990b3a136a328c35f1dd1182603186948867016c582437f88660dfa2fac2eb2561176e1b291f68b9b14147c5410b86d6042a2e2c36117f516562708d92812313bc048457f876e1f3213cc2e904f1158e1dd91e089cf0b9c7ec44bb85f2436225bc06d022512b602d921087430bac1d0427785fa09da127c2ef049d115e0318f84807b00f42e643c180ce47421dac335160509360308760832b13ec0ca4135849a04d21d7c2f725010eb62419296831306cc0c443a188da4aca1cbc46d22324aca1adc46701d20bbc09d4359831a474a19fc60f0c32159a167c495063619da13fc473078e12a20f2c54503c909f618c8b3084f70dcc232843a84ef17b4332425785f23f4c12e424f88de04f2125c57f0cd1088618e859f0ce90876308924283cb028c17f8167055a445c0e082cd00fe020412d80ef2381065602481e902fd063e0d1827a82bf13e4439413581ae09da071c05522e502a6033915c8123090c0b1407980da02ea001c0790006318c001809101ca01ac0668ddb1b7e0d7c6f94091843a0392001c003015201ac0724047814e1602001c079000602a419a8007026604d40238c67012231240aa8049067e25e40f481b10052312c4ca8c53009e31bc2868608812301e400180bf00f2001c054804718ce079462f8359188a313c001833505a60b241678c3d012226546378211075607ec8a98b0300ee31dc1478195189502461ac8c4500b2001c62b803f09e20cd40e9809f232602443668c4b0b5a4844211851118de31dc0af85da808f01e4001804701962c1a023c079000602a4003804718ce02fc0c78c3d0006032c62f8c4f066a0b4c09982c9026a0244625820b03ee21bc014815f18de0eac5aa404780f2000c62b8c4f01520cd40238091189602fc0858c3c808f138c00680470eea47b42988c6f0a0644fc2078c76815301e411080030196088403c80a900062cb462b84e318b6141462f8f8b0eea1dcc8cb80e3008f455c89784e30056011c024901918821a2c62440e380f2000c125804f01c646e2125c24b01c70ea4071422184420392125c133026a238447180288443033405482211bae20d410e42218152033410e836106ca36ea10ec07f139102a6054807918ce03340548ddf00f2319c6c382d3059237dc072806900ca08743f3820b10960ea403f8aa6843b01a40328d6104fa33120fec0630d450796065800281c702fc61e40a9800e13cc03c82c105920b3c05480e30a361c242a38635035a06ac12e8c4f18e63124629832b047e0c8c5b940e38152001c27980e30a2a08844ca8547011e07a431d81e1819206da071c0a9000e13cc03c82d3059208340f281e1001a013c071806525a601fc4e040e380f2001c0988135000631bc625842318ae038c36d839722ae02ac0e981e9189207ce01f84f12325078603c800709e602a40f2808f03c2010412780e283c3001c04780a909e601e43cc8b530b020e5c0f041e585a60b2410682cf08a6313c6be8d8f1a9607940478969008232bc3cc8b7f076208042a3887710f23fa20f2cd7d1b1e01944b28cae815301e400382d3059216dc2d880a90a36145c29d820d03ca023c001806500ce2704969873b1a090796054851b000e16c42db807903c902a600385b10b6e01e405481f303c325a40f08d7d1b02363c6a58d77195e018c1af86a283c3078404741f383fa07cc62741fd811e0b4c16480bd035a08440ce41f385820b2462d8c5f18de315c1d3835f15ba06ac629832b06462eea054c0070b6216dc03c82d3059202a40f2806900de313c62d8c5f18de315c61e82110f9a0d7c0fd8b5483cb07840648c4e83c30324071cc5b18be31bc62b8c4b06be1cba054c0070b6216dc03c800300ca) (q (ReplayFast.packedGroup 6 0x2e860618cac8dc306940d7853303fa16b437080c30f3a355c02e8cac8f3b45d40318cbc8e5b147c2d746e1836606bc715864483fb16b416582d11a9a35d428381fd050e365c13591bf1a7a061402d8d7f196219541a18ba11b2216445cd41fd8b5a35d41a58d07232e07f41ae8d7e83fb195422b8d3d1bd607d41338403240236440fe80c3196114ce0d281b30ee61b846c48d4d0a0e14cc2718d788dc31dcc0d781a503660b2c16885371b56358c6688de100c61e742fe8769237e0a1c69086e10e5a484c6f54e9b819a37e2732c6590cae055426d8dc509fa00f470d479d836606bc3b985371cca1e746d54e658366387c0d28d630cb219540fa81f91c2e38be28e85ae99a306cc6688e1f07c63812668c1b3034a06bc6e2832d066a358c6d586590cae0b2c32a82d102aa17f4288826b050e389c26d84dd09f613f47098e1b0b8e334470b8e2f1c6307d42d74e2f9ac609ac288806b030a1b7c3ad8e29a3ca181a668c1f90a963342713cd6304d60b54165851f041a385c0fc8b409c47480c77f8e249c4314142838d569c3b465c2d691751ad234fc6ab4e199bc237141b18c689c2b138c2708dd09c23144c256876d8eda07ca705c1d92325381e0ec8ebc9c070aac8a34e018a2a14840dd4dfb86be0e0c27491b9000246626fbc47923d60ffa36ec0e9162a25c236ac2fd08ea47721a2c4f106891ab601b81d70a6a1aac35684ab0daa4012355c4ad0a6a1aac36e4df380c607e421191a5043537be02a807c9bd7144c8db4783871600e43c1923e9bcf47d41054de3828a42346efc2431ea5059601f8164980b0d8c8014b33966615746024ddb88e2487c1fb4345a3360d125aec01916b9374e18b8dd29baf14fc2a189d49ba70bc41954dcf9d2e197474d4dcb8272371e895849c9b870bc46b5832a9b7f0bdc3324dbb88ba121c93f92949b6f15d46294db185ee1f326d6c31d0ce936a628c83549b4b15ac80e4d9d85ce04ea037c06f0f1105de0bb8179001a12fc391487d854221f23c5c2ad0f150f1602e83c49a030c04680473988c21ce2048c03b0121366617392aa87bb08cc1ee4d9585a6000c2ac82c103e10a0603182809b2714f47f4439785d60e5a6c7c30f167d05d627a81749a6739cc1b58e949a6334c47838f1d03f23c2a698cd331a6240aa6c5c2bb0511361e00b800d0155360e245848714fd35f629384da9aef398c1b08e649ae741ec1b190849adf35546acce731ab23a526b5c2c50576097206cc0d901f935860aa8d608d630bec3584d67845a3f826b2c36f213d35566aa90ab06c643226b0c15903d935766aa8e731ab30d8473f4d5586d20dbc84a4b5f88be11745af4d518ab2000a6a5c1d903ae3b726a4c4f509ee09726a3c46108ba2f624d0c46308be11744d048f588be117447a472589864ba2077c2fb0e4a097c12e815501dd3516240839a9a8305546a04d4393c20e844a84549897e15224d3c46108c6117c4d343f987f209641fb49b388c2118c22e89b29a83055c0db4d39a17a436c1b48e88937f26fc4e34d3788c2117c52f4d3588c2117c5e24d3383f607dc8224d31840241ba4e0cec903ba3faa4dfc9c1042e26fa697d04d1cc2048c7a44d279f3e398408e8f488bdf17842f74c5388f6314a0eac12f01da07545f64d23875a46b49284d1f89f216122f2c47b0bca199a68dc2270d21317e17a8c5e9a2b064c0df4b2f965e28aa687c2a7031a067c13e4d0b89f605fa682c53d0c89155600f822f0aa920ce15688329a0315f42f4866499ff08fc11e8f4c99eb04bc4ae4cf189f217ea595c30f1655228e2ea88a2935f039c4d74ced85ee32161898c8499bf089c4514cdb85ee0ada66cc2dd049133560ae824499a3054c90d8184999318346644ccf8c1a185c8aa4ccb81d60922664c6170acd3316291919c998703ac94a4691838a0b943484cbf85d2197a65dc4bf09f62c0a65bc4cb23fd32ce14a82488dcf003c00f81008477126422c41df8dce1a4411d81de995f186c2148640953b0c0454e4cab854e0a1a654c16b03dd22062a08880994b15140df48a385ce228c5f64c838c26320a650c29504e5327e04681ea993b449c2734b7785ce039c5bb84e699370c5c63b4c998aee2d843324c9784620a1a649c227048d323e33f8a8287bb0f742e94c8b852a0912595c48f1655322619d83f0935f03ac4d7424b8602092a643c15502ae06e2642c2a506550ade23d913684070adc1128202914703b44514c83885247ca63fc5750cc5313e1978c4e8af711fc2bd4c45837231140df4c7b862a31de157832a98e70bdc333457b8af631be2f4866298d711fc33486670ad615ec77b4c678626317e151832a98b7146426d4c57857a0a22629c5eb0cc5313e031869308ad3126624827c98970c4c30a910298930b341ac4b15962a1b120eac6c10d8a1c2c37d81d4988b01149484203850e06041014c418baa18fa616c4fb185930f611782d89873012461ac4f702f930ce1188c318bc234ea616c04502f92ffe27b81ee97f713d42fd4bed85ce11a4076813a96ff18442a34b778d8a1bec12248a3a24e09222f7c5ef09b5093e23782ef1146093a5b0c1f103da01247f246a58b421a925aec00d01f919ae12f804b04b917e617e85f908f619aa5aac5f321211e4e3c98ad2967b31d432e8c6c96630c1c1924b2f821a29e2596d04f1fc6) (ReplayFast.packedGroup 6 0x3192288c50709c614ba017c02f0b5a1dcc36d912f082205cc29885110cae194c12984fd0bf60f846e0858b89c60dbc91a453182e618e401785ad0ee61044288c5070d2510061be84fb01c707a42c4402f80aa1044017836f06d235e42118db909be3732017c41102e6038c200802f0f351006019853081c71044303877b23d21444017c0550822162c3bd91e90ee6465c21191750a0e395413380e303ea373465c864f23e2343403684011b7237ac201915d00fa00bc671464f9b9a196432a8e2f1ba9181e70a864e8b17141c02a82051af114c627186570ca6094c27e85fb07c24064892864e882f14c420b8dee8a2300cc6f744df8cb20b5416586550a3e0d0c10585ae882305cc0d88d630152104469084df18d2015470c8e050c6618e470f8e1b04de14442e38e550dbe1d6c3038605080619bc7548e1689bf0ab40d880a918d201546c486590cae05546e2803300fa1a7c34e912f0b5a108c70b84df1bc20cd428f84db09ba48d41f083e51cca05c400c810119e5137e3b48e1f0c663812208c173054e0ab40d880a90b16137c208477781aa3e22208ce0508221c7c58584bf002205fa26fc0a902e606c41538c690b160cd46b180551b12196432b815503a605ac26f84da8b1731a46e280331ac636246f08e190a261ddc663858b09591dde019806d1bde1a7c34e912f232e37ac201915d19e600f470286391c35137e28f821f1c2d05ce0548173037d0f8e0548e1900f905ce29e815509ee1d4c1f184df0152196432b82cb05a2136c0b98d570f3a05b431782871be209ac3bb479d968235fa0b9c17306c6151447341738f3a37546bc82c3059618bc195816d02e51e763ce8d5287c70f8c26f80a902aa31a427b853d0ea6196432b84db10e231e45d0862f02d92e866288b4185860b2c59bc32b02e521c6626879d85960b442fe826b050e1dde2a288b48ea7196432b833518b51cb632c845505ae112c2218dd51b720cd466246e1824633ba321d1ef247114ce28c81be89bf366c05481bf0152315426f8d9f06c6353c16a82cb02aa13dc6ba85330a7614541068db303f22d62299cd751a9e196416a86570596136c299820d1b6607e443845338a8a195449544df8cb2195c0aa833507c636ac27b8c5a87c702a429581be805b00b426f8b368697103c313418598f237c41b18dd4830731346ab83631aa505b66328ddd06c63702054c1a5035e02a40b681850a663a8c0c183e31c42190c1b08d0d1aa6366c1a585ad0ee618ac349ce150a5d190e71086e08a6706140b680a9035e069422584510a663884212818303fa190c34986e19b3e355c6888db90696138c8f7469386c234346a98d9b069609a420284a70dbe047c217875b19c6181c1fa85c71ba1190e6f883611ba914ce0c2816d015206bc0d280cd00d60cd4022865905aa1154165865502aa0324061820b011600a406886430e5a14ca321c32d06d634646ad8da3192a330402f834b02a600e404286928a67354c6468dbd197237340428432830b14cc393853306ba0cd40b681af034a06cc32c865702aa190c27e84db09fe147c6af8d851b4e383c7068dc104d607e427191ef030914ce0b680a9019a07f60fe836506d636e20fecdd906c236f20c1cddd06c237020b6c0a9036605b46f08dc506be3a6a0b6c1b31b1206946b181af030605b40618d631b56348413482d105960a1416a820b080203340fe44018cb219543964183836606946b181af1b56196416a82cb0caa0b441ae8e1f050e09ac0c180c30416033439681fd9bf2331c70b818787562d0a0c1c1b31b1206946b1816d83f207dc70b8343198d02a60d781a503660b2c16885330b5a02a46d58d631b1205b469081871bc2060c1f18e1f050e389c38f4187815206cc29985ad034a358c6c491970caa018c28984571a7a37ac21184ad03ea099c20084032402385a0c1c1b3015238120b6c6590caa017c3a98269084613fc0c18e311c2d02a629991970b5a06bc0d286590596195416881fd01520a140b685070dc2061c68e46e1a2ea141c3708d09194e1ddc696826b1a7a061468881f9068634a23bbc65507c6344403184571bd6108c0fa8403240234a2370c5070cb219540c3c05f0ea647c40c384231b6636d40fa8e2e82db069416882cb035e02a4142853303fa465c32b86551a0605b47108d5700c209341a791b91ae2100c313851d1c3a35a465683a7018a356a0b6c0a9034a340c0d78d4f05a20b2c142853303fa48ec16a816d0a46147c6b8820d1ad209b45a081fb174105b6370806b066a196432b815509b613f46b6816d1ae209b42e38e288dc3140c6b8816d87c6357a054c1a50a6e1dd4897816d09fe141c0548e2082db06940d7853303fa16b432b86550dc205b48ba8e5504ce10043bb85230832189a3bbd1970b5a108c72a826722ea115432b844b0886195422887770c4e1474061915a8eef100c1a780c3197910060d78401018632d2200c5330b5a46fc0618cd282db1b840d281af0a6607f48cb82cb05a210046ab834f08061ddc0b68287022905b632c82d50596195428e816d0b5d1dde70e8ba08803069420084111abd02a616882cb034a06bc1ae8287066a011432c8657088611440aa84db1aa613f40b78d6d007a337405480d508221dda370c6e106ba06940d7853303fa16b466880c30f3933460d28d5700ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c1688727188e0a3c1378c71189a0b54165820d00a23142054c0011fd901f6017836f09fa13ec25f84e3065a0b2c16882651fe6013c03a807700d6311c6268c6518da31d461f850709be31c42a5820100fa31e43198285000901f60a985c704de12f4943818a805f000401e802f18d2014e0358fec807b055427b8752805f000416a82cb1c0a00bc3198e1f0e4e348401e923d1ac609bc26f8e171b120834028c1f9153d00f631982cb05a247d4147402f8e4e02d2002c6570caa148c1a54001805e47d40028001005e069c0548c5d1bc200b61b78db8800b000401781a3034e001407180531b3e378402884fb09fa05c40b78de51bda00b429b8775225e162c01e83e12396339a028c0e3005e069c00080531bc2138c06a8dd91afe068c002803302e6079c0f482191bd247b43bd91e900fa01440608cbc8433196432b91b31afe2d046cf41e99bca196422a8657088632441d1878303b60e2c6f4885d2365079e017800100a6069c6f081a31b3e038c00282d5058607c429b8775225e162c09083e1024634449048ce682e700bc0d3800100a637840d18d9f000a038c01980a90cb2194c0b98775225e162c10c812107c20df40918d110b12339c3368169239505ce0008053005e069c29b8de080a70554017820502de05c427e84fb0a4e038c00281a302e6014c01781a7034600140aa820509fa149c0b8816f02e602d66d581211a41014e02980b502423492029cd0900a6079a05ac02d024234aa016c5370eea44bc2c5803d005a04841f08cd7016a32020b9c44308a21c7c1fb8da723961b82071c005000200bc0d18db91b36149c0908d0d0e3e370206ac001005e055406a84fd040a36e40aa802f01aa13f4102800101c637940d38de1000a1964329817306fa0e142c481e9192105ce27180331d624662071c02f034e00040aa80d509fa08141db865908aa195c2218559073636e41c188df17e646cc2de40d5805e47d4071855901aa0014000802f034e37847118775225e36e4019875e81c705cc06a8005005e068c07184fb02e205bc6d78dc91c4a388c3ba912f0b1600f409083e119ee472c69240e382e603540028001005e19643298155040a37b46dc8eff006648bc3ba8c91225e463c1be80e31bc9081632c8657066a35f20b9c001005e069c32c865702aa378470983350a4e081206ac005000200bc0d181a70cb2195c0aa84ff01aa05cc6f08e13066a081627d84da82e700bc0d381a30002001427f815501aa196432b82c30596140c0b9820509f6136c19a8b371b3d08166d78143024238241028d2482e7000432c845505ae112c22181551afe365c6c6833509f6331206ac0d51b3637146dc85031baa0484686841904a1035627f84ab00660e0c8cc912f0eea14dc6d58de100ee048470291711a410016000802f015247d462e4001850600bc0d380a902e631a42828c5909c647f40aa86570cb20014054802f02e6069c634828318b2000463080d5188e0cf412684db004e01cc0638117187e063469f869318e109362908c711a7e093219ec50508060d3c02e824d818e30fa102c41304a103560028283005e069c054817318d2141462881a318aa196432b82c3059619540aa8061049a45dc1a78c790806149431384db06560634191869311b621b42c88c70800b00bc0d380a902e631a462c84e30506141462881a318aa0cbc32b82c30596194c32a84bf09f613f40b8816f18da31d47118775225e00f46218205069e100c0028c47049a31e4313832b031a0c8c59e86930b762f9a002d12f007a310c8e1825101aa31e408085c707c2176419e90190ab600143b742058a0a01848a78777188d000601781a7015205cc63484e3050614142e6922f0eea1dcc61d912f232e0f8c63882051bf6000427d8c6c840b148432c8655075216bc1048c3e8003141432c865322ee37ec0008c6d040a08621f1c02f034e02a40b98c6909c617343b991970eea44bc282922f18760a0c32c8653074e176c6fd800118da100410c420583d20812141c02f034e02a40b98c6905030d8462c4173868e00bc0d380a902e6386401781a702e636240d18dab00ae0d1c6e2803305061a74350919723560a0470b850b1a7e46e466383a7018e37e2141c02f034e0f8a140c6590caa148492e85ae840b0df42c4417386d2141402b802f034605cc1028d9a82e705cc1b4850500ae19241408033050630dc091841085070a0c12c803306d2141402b8649024630bc208c8390b8a1dd43b9912f232e162c10c926508ca0f4c1f68373091a1d62141c4fd0cae194c2fd83e1107244942c5428182e6374409181211b82338c68683f50dad094632b86550a4a0a0c313417386d2141401781a302e63bfc3b9919724ca100c6cd81230242338c686807323a105ce1b48057006649e493e402f815205cc208802f189a354c1b78d5f0c7235b43198d710b2a1dd43bd912f23d2162c1f08033007a33740258251020203547808d02805f02a40178c59005e02a40b98c51082214c43b985ad22ea30fc3278c5d00c6108c638845703ea1a4c28e8c7923e2311c0368775225e138c1b0828118ca035431c8c430c0e31d2349c6590caa16ba327c02f0152314420885310ee616b48ba8c3f00e20d0c638842300be311c3ca8c648c0f0d8401e4531805e02a40b984110a0e14bc2708c750c72) (ReplayFast.packedGroup 6 0x22d40868810881f00b419a8fc106c63eca1a5c4c5099a0a14269834a880300b419a908306c641e219ec1f900c6493a016c4010cb600b416b84c5002a39cc19e85b70b6a151413b8e971cc23a640be84e90a96395c01f81d90abe1e1434b8e0a88030a1419a840f082624d410a8923080239fa209c285081e24bc01682d7067a16dc2da8dcf1d3218a43378e9c881f103c2098419088719f4423441988320c5c01682d7067a16dc2da8dcf0c5219d220cc3350cfa1a0c46d8215119639fc20bc3491181104e207884288230bcc8a3440f805a151419e43e38552374a1a2c03f06890d3e2628015049a326c178817e867b0cd46ac402d850a0cd473f802d07c60d3c49c868311a60c5c109833d124d10061a4890a87c7134c26684c509ae1cf41e7c93f0cfa24e2016c2d7050a0cd46ae8e95005a18dc73485eb0bda0f3c2628027002a092c0bf8e570202390411e8892869f134c26684c50697135c39e402d866a00b473f833d86922432016c927099a0cd42698339067a3a7420d84970b4a00b474c433d850a0b5c1e784c5099a134c26b86130e7a24fc340867d11a624e417b847f0ccd0b2e8b68350842b125c10a4285866a05b416582d7066e0ce414242d7866a0b5c7398e7f06be3a2216bc33505ae0d9c1b6909485af0cd484f836321790b2e19a8b5b18c50a3e23992a2850b12942508458850703240618ed50d5a3c4a140c36f114d09d60648ed084a308a417c9134849b0bcc64d421985e2380a10ac33506721422106c6c50e8e0faa102c4a303fb195424a911283d341c42028f9e83cf03340648ed9028a075c83241878a9a15441084185897e13242c2418381d6039c4b54179957203a44b3406f83ea07ec0fc8f0f00de40d20b9c06924d905860eb8037070e05848c6853482e313bc0eb84c1200905be898925108ea053a079c47518e5038e1d483a7199903562838416816b0eac65e40a980aa401a03ed1f509bd00f629085ae800b01741d486508003001400086530caa2b9c574867d0cfe3b92017cafb15b22b4c33e8ad6805b19bc49f40058002001401e802d09ee00bc0b6862f030a02a406a8053016a01f463880f318da038c31a8c7481e7196432985b70b01038e33780e280fb00f401780a9005a00140b680d5016a000427b80530c5e061432c865306c63734337807d1ba205bc2c080f282df16dc079c0e31b9101f601e80a9005a00140b680d5000213dc029862f030a0b0c1658639065601f2071c6530caa197429c8c2a81ab03541b383631b790356630835f18b102d601e80a9000a05b4016800109ee18ec31a81550cae196426d862f030a0b0c165865300a601dc195807d18a2315459e832311ad02a601e8005005a000427b816d0c5e061432c86570ca619540aa8c5d1b720db46ec80531bd219bc054851b09b618d403b89451bda19746f240a9807a0014016800109ee05b4317818518ba36e41b68dd900a637a433781831bd20b541658655041a491c6bf407d8caa0d8c6e68d791b3619bc1918ad880a7145413a402f805a000427b803d000a014c0b6862f0896114406a84a7085e109420186350c76061416a82cb0152012c904817b00fa074c2a387090a2a060c106802f18ba367c2578dec805f02d4638802f18a102d603180b4815300b401e800502da0354161863b000213dc31a837d0cb2195c168815504be30d40bc8c39002a00ac0e9807d09b61c2427f8515018e060c0718055016a02a2071cc3b18a21aac61f40d58002115422180d480a7000422a844300a603561ce89790735014e029802d0002012c27b817b014e00f40028053005a00040258c3501e613dc0bd81d305aa11540aa807d0a8e1c2426685150306031c0458029009e02a405a8c71043e314205ac3631b9a087c6bc40a99bd2087c6bf407d88aa110c1ce85b70745014e016803d000a110c228917d02d900b6016803d000a3862016c03d005a0da4140402d800a00f40168c5c807b02a40328005019a019c034801d0cb20b5432b82cb05a20554105803d03fa014c6ec8cbd1aae34446bf8de103ee13dc31784db051e37c428a826f030e37a2029c0a9000a03340fe806900ca007400086590cae055402984f709b614e416582d5041619542d5807d196235344b28d9080fb19542d5807d1ab632b46b483a903f62d8a03ec6550b5601f46608ccd03f20e9c5b1407d8caa16ac0fb807d1bfe0ea44fe407d83ee0ec455340778b6e151a029cdc506be37e2028c153189d00f66e08ddd06be37d2002c00500a20004029402f83f22ab2002c02f007a3714017807d0002370405a8dd1000a354c91e8077239e099c1f28403081e37346ea85010a5e171c3bc40058a0e015429787730b5a39541338727000a34341378dd4816b0cd41a386590cae055427e8639040a136c3968d9b1aa613fc321407d805e0cd41a380010cb2115416b82c308960b2c22182d102aa13741028cc51aa6370470a872d0c720a1c6cd832b1af209ac1918abe80a33164017c3350cb20b5422a865705ae112c16584430caa0b440aa832d005e138c1b7807d040a331426d84ff0a3e0144027807500e201ac1a98c47051e085461f8c4d18f231c4137820102a62d145a18b470316163c2ff921a80a300bc1b7815500fa08140548c4d0cae196419a84db0a3e112c221845505ae331463c8c650002)) (q (ReplayFast.packedGroup 6 0x13342d781490dba07cc33e8911120a1f8414d886a83e7169c47f89450fba219c24581ed9b8e0e820c7c8470cfa210a058c007079602c400381ff1086001c1a784430163063c003834f03fe00c405884d3099a0cdc2a282af03da1734064839d08b611e42d785a5228e1274178876510461b0c33e8215123907b6474867d11d9063e003834f03fe00c405884d3099a0cdc2c98481073a16bc17a8c7b0192173441b40318062251434188da80631a0401840b1800e0d3c058867d11da0ef448840b1876e07fc47483bd121d001e49586a1000e0edc49581f3031e02c43ec418f88e60a3c6a881fc816307a449588fd11ce10b40f98919120203a419d8ce10409001e303818f125607a400a833700461b440f981ed000e02ac1e480b083db11d40f682c12261181e0f4892b031e134c26285830d5a1a743038495102d1ab626984c50d5a161238fc4890939001e32a84950946134c2628583066e444c1d180070237046c49c46e1829a205a36ec1c705e6032c0f841ed88ea07f20c7c92b0d4224ac0f484d3099a16a425381c7063a1b7405f820b092a007410282c1000636042ac814d03da19dc469818f0646368236ec4950caa007404786dc8dbf00040f646dd8946444a36bc2f706551b4640b869d12551ab623f85828d431a7440b469f82463cba34ec34f10391a5e23185948d2718e41d6465185c21b72327c835029d192615787e48c870b9c36e46279b8e2fb220bc4171195181e32a911305920b0433b862b0ccd17fe1de890c882f105c45d45db88c611743ea45cd866a173474583610bb30da473845cd866a424c14090be8b270cdc2da85b11a89137e4b880e913450d3e1a784df0a130c843cb4339804e005419c847b0bd6142226fc34f09be164c18185cc8b2720141a785930baa0eb42e6459389ba200440883bb0b26173634188228b2720d415b87ef0b7a202a108c31d0421163e170849d225625c21a7c7f7069e03342c987e4869f1fdc013801d062e084c089858f0fca13342a2834f055e17042cf8b028b8b118422f88d709d622fa2dec0eb1b75169e230845f11fd169624488048b2b12748958d988b270abc2a2834f0381163e18d82a50c2a315c642458b821a1b722c0c2f10abf0c5c2a545378a6e23c41de88de8ab70bc42a5c2ab065514de1df83bb11c5093612688be8a63118c22f87ce8a4f15d492845098e9603ec1ff4507860215dc3324501860241ca27ec2b7020113ae1e581ff88fe07fa1f6cbed21da0fb2274c4011ae639aa26fc335004e007419c8625092e184c088842489bb0cdc24083cb09af02941ce44c1814a1ac225ec74b01f912c62bb927a8423167c108441388260b1419544af862e084a246c481014a051a22bc48301961156181814688a3032c358444d8906032c0a3444b853a3bb220ec47f1631104e2f682fd04bd103e114831b155d10066bb836906de41d21ccc6530262120c88942d7855a059c130429b8aba17d2142c31b10f909ee0748dca849b0eec460421b8d9609ea0ffc337251902662268099095107ce098847703f907a601687fa833b11d48d4411b91fa1574432407783d2417a037c493083901568318fe703ba3b12018c67d11ad00b608d821b00aa06742a2811b005a067410d8055035a00c481a8063036a0b5c0d9806f00ee07cc469824d0c5242cc8df918703fd09368588dc3047e224a0ffc8d3004e0054135829b116a08dc11e83131ebe317c07d41f3805a067408d821b00aa06d416b832300ed00c608d821b033a00b402a81b505ae06cc037807706be0a1486e8031064606b481e851300c6134c26688d3073207cc6f988650d9a437c12685ad03fe169a1ccc4d3098a074c0eb85850b063b641cc82f719da199c45a862904d6438a018c11b06be086c14290dd005a067402a81ad207a144c03181b505ae01dc2d884b100610a1608d821b005a067402a81ad06be40f40d9806f00ee0a141a0c0c31e290b5e83c835f210d0a160ec8e1082db22fc19d88c4823700b419a819d02da40e40d690c902364252141c0c91da905b619a909502da4024016821b217a417c0648283070a3b5210dc0cd005905b619a9095033a00b40d9816c833b00b400e8015010505b608d90c88183030482f411b86d6033485e40c1a0d60d8482c4077a0ca0d7c82c406f866a1ed40a2405580aa427c1b090da80ab0d941af90aa8063437c1af90ae805b13342628335050a0b5c0168d550236014c03b840102da103c018883d00aa0d8c85690af09d60764285854b00de464c36686d10f0e46ac2c98681043501562668335003a432c02a81d90e4606744168319038e084406081ee82db0b5c19a802d1aaa1314266811b080201dc0298b5b050a05b400e801502fa05ec1a0827705f2112c1b1903908264332225d035215e104e0fc8843107a20bc3418e031061015619a90952072432c866805503b21db4211411b866a00b46aa85450235103e0168335180a4022200c02d066a0d2e82c836320bd046e016834b0826114408d844b0802009c00e81210222103a225cced079d085644d87e101da367208dc4cd05ae134c225802d042a104c2008027003a046c090840e88a3104c200834b099a0b5c26988d30d0224fc14b88b5089718548b785a9018e343a209c34b055e104c20cc8d30d0224fa209c2a7004e007410a8117081e) (ReplayFast.packedGroup 6 0x5e2013c00509f621ca011c01123b100761df83bb17e9005600a801d1db20e0c768401d870e0e2c84f4015a1ba3b8c1c290ac800f1d1c3994005800a1a7440b81e90946127c0fe4005800a001c21481e8800f001401681e9085a205c0a78499003900160028817031e001c1a7802d11821a044884007831e001400383cb102e122447a83b7093a1d9439880b100461b0c1a78015004e21343408412804f02c4003818f000a00541e58817091223d41db849d0eca1cc4011834f0d02085200ac0b1000e009c00a8303106a04042264023902e23d41db8489005a05b445f8373071a0ce42ac9250800f001440b818f069e00b40188005102e063c244802d09d602d40c784eb000e10f40028023102d043e1d88eea804723d41a78027002a1a0458c891d120a040444d83bb053203ac10a8f530d263db2003c005102e12240c7834f000e116c01180b109d6043c34087e1120a06241dd8dc721fd043e0c780b109d6001440b8489005a02d61268752816300140168817031e0d3c0184023800a205c0c7834f005a00761cc8030800f063c00384d3098a0074098839909ba444c01180bf0c0e02c200ec005005a053a002c18f000e134c262833703d2128c253849f03fa00148898653003a008c05f85bf0e5a0e742c44023800e02d200ec02d11820814488400583d2128c24f81fd094e009c00a814b01fa063c19a801d00460694296810f12221f44102890701d213ac87a8ca319ca338467480ab000a31f2102c67f121d0696013801501fa00b419a88c50f96230407481a519ca0e9c67441fd800e07f20c7c007031e08140f484a3093e07f644581fc840b1a840c7c027002a063c0f4814b0946129c24f80fd040a1f640748918840b0cd40d2828f222633941028ce8851f0cd46758ce7040b0e9c48641a5800e33e467d9112831f00b420c8816831303a448e417d892a19ca02bc31b0cf100b6016881c807f0c5c36b402d80ae00fc0a68817069e131400a802d02fa21340c7402d807e0bcc016814d102e0d3c4b4818e805b20dc003803f029a205c1a7802d0c7623940c74103814607aa02bc01d099a00fc1798c8500ae44f400382af0a8a170406681be80af00fc1798c85000e133418a81c718f61ada01fc14d102e00fc081834f00ae0c841e585c502920edc24e87650d860f1a081c14d102e062466d81028313053440b869d1232053440b81490bb600fc1db8057093a1d9436187d912e20bac432411b85d625c2081c69d079d02f617b8c7681530c5c33a403f8152239c01f80a9029a205c34e80bd08fe0f3a05ec03f0152040c05e802d09a6131419b839b0b060bdc47740bd817a1732081c03f0152032419b839d0d5a0e7a05ec14d0bfe205a054c03f029a205c0038db1069e17042a2818e80af122c221403f829a205c29b8007099a13140d2828f007e16fc2a3403f855e046c14790a30152051401f84f1066a43040d280bd035a3a34834836300ae3e0c1028edc817b046c14790a301520514278800721d60cd4860904100c6062483481f908461b6c8ab90051dba02f478c820f020506260db80a9800e046c14790eb066a430428590a3034a069c0c4906920823a340fc8363006602a2147c1a509a613142c28545029a205c0d284d3098a16140a4828f005a14c400a817b0c6a18ec6e185a50eb50a3e2a28836834b134c26281a5051e16120d2c11b066a430485190e506c20a3c473411b8ebe1b840038559023616e447385cd0dbe053440b8321098a0cd400a88fd0b2615fc0a2817f034a17e48e6891906764294849833d20651d7e37080070ab216e441f411b8dc20a3c08d46e18ab2001c2df8559023636fc31a802d11cd1b7e2ac80070b724284833811b0ab2131400a88fd11ce219419d81d9123205142fc817e8aff0764432441783ba075c83444138fc224141d0886a878f20043e183a10fd1081605f801500460814067428f800e1702102c149015507fe16a86de81c70d941b88e6e816b02d40718dff0762330205ac007066a37a405a8dd8821f001c19a857f0efe043c6fe40b18b1216fa003c0b1102e052c2098007040a02c440b83c7051e07fc2398559000607f441188290cfe1fda102c205082702c43704205840a22fc20988c1077222ea209c0b1102e001c1e681e9066a10ac2168416840b081420988290cfe208a396c1e9094602fc303c01d011e444c16182d5000207aa209c0b1102e07a424f84a3000e007400a80230ca643d488980ab011d081600380b1102e12541e681e9040a0b2400186770ab218bc2e141f387a603a41bf870e8163181c33e8823000e02c40f9860709161cb434087530b8a0bdc0a48cdb12021d6c15584128eb712743b286c30fde36643e147538b8a0d3c0138015006222fc19c8303106a0adc44488c5020203ac0b68f5c86731f2c19c8595118a222413d884d012a215a2e2c5310292171220bc16d082e424a0b6c16d11751cb605885368e470aac2f68dc28dbb3a9c1c28f288da3120c2f586498202051a303c007069e20a22d3d08920ee0d848404593866a0efc225d06720ae0d8482e44438912244214dc2f1089507ce00385b3076e02c41a781f3006249442988277042a122c34087cb0b2a222210ac9110fc2226c244859483e7001c1a784d3099a16bc0f982f70c92451a0f9c007069e16cc1db80b109a6))) (q (q (ReplayFast.packedGroup 6 0x23c26a84c702ae004c012815b02aa00142c18585075a11fc3338b1905760bd407d8cab0c36024c67f8890800b321c6a0854504d20334064808f02ae004c00d802502aa008404c862f0a5a152c17a800504c209dc07e8429073e1a8c8dd86e103423e8402a8143080a22b217ac68b05e9152e643862f0a8a055c009802502b60554655828b057635ac351866507c232bc0a78101091a22443708cff1fdd14b60ab815b02aa214c2968299195635ac4274099990e35042a28269019a03240478863190e15141cf906d0dc209dc04c83ad029d09a606180cd0192023c26a84c702ae05640ad86350c5209a419486210bda0aec2c1820b050e0e7c0ee904d0a5a1b84836452d90a60a5c4284329811e0f840a742f591060a6444e426981860334064808f09aa131c0ab8159003600940ad8155029609a415d830305f6082c143858303ba04440d0888310a2227414c8b2c84d309a419382f510c50c9e00980250da10bd604784d5098e05542c1839f0dc21b7c4488299119d09a604785ed119e24dc341892883bb21fc4318217119d06860d081dd0a5a3e5a0eec26f04d240a20d0d05304d23e92047c08f064e1f8c350881881cb11bc27340ab844e07140d0408f811e039415780ab07c2194c32a8841108a19f441d40e5811e0b0c19540ab811e0b0c2a5408f8026056400d815b0042039417b861d05b2000c04785590cd202aa072c1dd0d4a056400d815b065203920eec6a503ba218c17a85450d250bd60ab81550bb5077635281dd05e91b8649b855d11f51a4e009801b01050bd60ac801b02b6039607282d883bb1a94349815702b6055406487e3190e151437081dd0c5218d465588b105ea0bc4009802511221f5c07d80e7052a3d52370cc870a8a197449b41dd8dc207740ed8ff08dc33b040ec8eca8d4b1a9419582af0fc51a4e001869322391b7e7fe904f03ae3b32349c7e305ea0bc416d8329190e1a4c2ea854511221f5c6438545126e11bc32f87af0d32139a349cc870d26135426385450b062244009802502aa03ec0738f571efa08fc79f46a582ae05543f18329036d1a8e00d80250225181e30085f887f719fc49d43e182960f8435183e1029605341fd86df01ce2234443889508e210b430384950d491b7e1fd87d30f921f6c238842d0cfe1f7c3eb84950daf0f3425443e1829605341f083fb0fe6201c40f8471085a19fc412849509520f3440c46ad88e210b425446a589520f3444843e1804a004c07d87bf07c21faa303c67f112d0f861fd83e10bae207a1f0cbed0d961ec423484c709b20fec1f085fb0c0e1a942f387f28d4b0b9c1fd889d116e0a6432f8f590ab228b415883cd1541181e2348bed0d8a1d1c94a84d30c0e231c2158f7a8c0f0a647ac82a70c0e21021fdc099085a10ac1fd87f90036133c89c8013004a0404352807b0296129c351869c8d4b1fe400d84cf2272004c012810102aa052c253814d0d461a7406180930f7e1fac23482e717da137c3628299047e1d1c94a88c68d4703a407587c68d3b1a743518f6506da3d6a351c36306ce3d7234ece3d1c760d7c71f43fb813210b4403409982961efc012801301f61fac35182e708ea039c04c88070bd60fec34e921e813311d400d80990ca61354010846912e21b143a386a5092612a41e4837b0ffa1fe422c833b07a20faa352c01b004a20340898f551e5e04343f882a70fc51a8e14c814d0fe51a862a28c868d3b11d426a84c70cc643ec1e683c90b091a4e2a287d68d23125c641468b852a0a5c4434621802600940ad815504ba096c2f980fc8c3b04c432983032239186624a928a8c0f19fc42245ff8d0219fc49645f9844e32822abc6110c160a3c62944418aca110433c843d089244c415f855688830aec16391310882155a2fbc39b22dd17be310857e8bcf0a4c66f45e58bca393c7d581231e5917962f28e3f02423d4a2f2c11f023a399a2edc1b91055173630d8d0e8b8b2c54470443788da03a4018833b0d8e1b1439a8747071e10dc1f545b9839e36922d2c6110b4636b22ccc4651609164e310861d0349077e0ef8cbe804f071c89d820b2236009c0f5457f892e19ca2b3c48324a20eb426e8d1e8a6f0d247e043ed88d203b41f6453195aa2c0433f8afe84d309b4134902c8a5b3e941358f8e8a17199c21e84450cee447410e409b83b6026a275caf915aa1a0c57f44dd86022a7468091310ada069226dc51d2262153408244d38c2a0b3a266c51523011316038914c88b7153428f81a4889b0adc62982bd057645ec33a859b051d110e2a285c088471224536435787a6121c20340ef89260d5a044c54f01120dea002c00501dd106600285e4882700142f743f7800a33221e7c005199d0f1e0028c6a8757001435243a7800a1b8a1cdc0050d450e6600291a6843b001410e433f800a0cfa1c5c00510e5057e002815e83cb00140f2434f800a455219ec0050d150ce60028598866f001430c4335800a4aba147c0050bed09360028566842b00142f340f1800a03c204ec005013908160028d9283fb00148e041e9800a46ca082c0050209069600284da80530014014418f892e184c339418983123c741d490cc83130e9c1d58f1283072e44589855d170105e60028d41110105b603481ad24d904e628d81ad10ed02d6348871281630f5421383f6806303a409c402d8306) (ReplayFast.packedGroup 6 0x1b4444f88b91166336c26e88ab01da2212370c6151622111c36b811923ae166c2cb815718de017a36bc231203d1b463fa8ced10410e4e33486810d060e4a357c0ed0fd913763298b1904ee0bf42f6843f087a15bc2b2850b043a0b142e986730b36055a076c66900122fb407686c50e8e0e321c9c4dd0d5e00243348463065a0cc44a1893d08f6314c3a58db70a02156444c890310d2366404a83930d8d1abe41083f71035137626e8008800b314c21480050ade1594352c6170c1a017a14ec29d163d1a8e2cb84408d270bfc05181468d13072c0e48e2c8c071a0446844b9831e494428f84778606063c19c81590a9a0e6a004c7c10292002433486810fe90e36196833308ba0faa197c0cb0b8100263e0868900120cbc23b838d096b12bc3fa4477904211dc3418814865f1a2423b89330f8200244a181490d062362004c32f24a20024481857512790026181832f001223dc3e6892480130eb49288303090600221c6c14911910cbe1818483071a49441d6893d124a00262ef84f909720cb400484b5065e184c0c783cf02be427484a90310c061c743cf9075250e09ac72a438d86fa11dc19683330662494494d83ad02b2156434985d50d4a0fa43a48735071a1a8c49086a112651a9648986a112351a8e1df83bb121223ac350c59b031d1a4e23b8693122a119447c469388ba117c47945fb865a0ccc198845d0bf51a263e081490d1219a43e0869306060adc404469390421a0c3fa46898f821a244108477102a1a0c0a487f48d1319a422e8487065a0ccc1d685d507d21d143b2849d10060eec40d85270ffd19a640a8477829a11dc3fa4621879212a2218c333065e10c230ec5bf0bff177c0f04477903619a42ff861d0c42125423b86d68cd3187424a862108e21b5a30ec6890cd21874310868b8bd6376a344c3cd103519a6413867f10411886216861d829617fe26e87c08bf71d641f54007871a001c1f445f785c20a6488c84e689bb137440445dd88ea12a226ec32d066611a623480e9041a2652218c4dd0ea2101a1c9c73507250fbe1f7843107e1176e28d805e8b27071c0f087ab16c1160e0e38211044202fc308860b042a07c22b3c16710e9155e1798c7689bb0cc4199870c881f11d431c86330cce0aec379407180e2459212bcd4b081d05d629e8167220205d412b81cb0bc6017a26dc5770b7d116e8b7857f0229113622680e701d62662226c97f01d22dea20cc2430bba058a20bc4f90a9e017a209c4e50a5d0016002844c87ef001420b43ed800a0fb21f0c0050bed0f3e002845a878f001426d43ab800a13721cdc0050acd0e660028418869f0014209433f800a0fda19ec005079d0ce600283c6866f00141d54335800a0e6a147c00507310876002821c849b001419f4215800a0d3a102c005067907860028338834b001419b4159800a0cd20abc005051d0556002824c820b001410a40f1800a03c204ec005013902660028204811f0014082405f800a0692014c0050051011e02f920a800b023c0028047029d00163f1800502b20554081404781320f843f18005008e055c3c5404787c21f8c00282f9008d023e3f1815702aa023c15781e0811f05640aa925b011d15563578784806f021401b440d881a11622a5c227052a2dda296c5c10a9a170a275c54509b306fc02281b889ab034c02c868880170164042800a899f183c1188288889b11ec2f58c530ade1594333863d057a14e469d81a4884f06a404141ff84a63f9208bc011001a045a013c319255a071c1058197004e07fc2268d9505b20bcc13e89c706324ab40e3842704fa275c33f89d504222762226c319089a071c10892ad0416065c01381ff013a04cc16c82f3084e09f44ec89d70cfe271a226c319255a071c1058197004e07fc04e813305b20bcc213827d09d6134c29841ff8632195c32a913b0cb2071c10581e903fe15cc890402786320af41178231013a009a213c319038e082c0cb86530602109c04e81331879109e18086530632071c6ca9169004d105e2ab85eb089904767aa811d1cd1103e20b8ec6806311a4018428186d60a020a1c471028503be21380ee816311c405842eb8542103a0b9c1a902e50596278816481130e5404441ff858607fa0eac2eb03a9080e15a8202867b0c6419e44c78266155222ac4f3197505d6279817487f70a9462543ed892e164c33b43978462174a193c2fb0919040e17f8102808f1354263815902aa07ac0238d60806f00dc67e919285eb0a4c1138cd884d30f7c71640998daa0f8203bc2e108da04ea012c0e70b89008693884a880370f4c1f64005898e055c26c8155000a026417a814b055a0a9c31686370c7206ec06483270bf6006c010808f0fe5006e012801b0222023c26a84cf098e136446685ff12621cf43488221123e44e41348076864f0c0c1934329842e0c9217ac005055a0ca2134c861042e21ea0eec47f18fd056e10b83968287124c21384a88133023c3f9808f000a0ab41f0814f075a204c010c683103d004e2418454800b321c2a28d41011e055c0ac8155018609a400281dd041635ac18e83e1029e0eb446785ff07f62502002cc871a82151413480c90186033426a84c702ae056400290291d86412c78480850866414400985830b0a11fc33382bb04161a32009c155165a218a002cc871a82151413480c3019a)) (q (ReplayFast.packedGroup 6 0x165618785948daf0b743e74593909a164a303c60f0dad16560868606873705641cd40d586e2035225cc2170bed11de1848a04848b11dc1228a45077a295223bc24508030efc1dd8a4687e30bf45df83bd17710bf61df83bb1775041617e81050ccd091612283f10d06281c1f88681048a2824122821305760adc5af8a050d4213744fe815913e612242ca894a87e327dc122c3f10d021a0c2008a8b08021a0c31283091a6e2a1c5178613031e084c35082970b2e0b1c5358691091229d424e87650ed61b0c38c899512c2275c2a2842314360b741138325048a085c0ae810313dd108e3f882ad0c7d1006340840114c22a2422f800514ee11dc211849c88ef0c243b2876b0d861c644ca8963106a1f9c50e89f105320b74194440184260aec15b877f09361fec10982bb056e18945168a7308021d943fe849c88031b0c37c899512be0eb441a85d50eb628621f8c3f108021de221acb990cfa2e5a200c3f104260b1c15d82c5031e184c3128d35146a290450f8a3f0d42165c3d38a370d2228e424e87650df21cc420083d900be28cc19d90f70e36157404687d313c110062ea87f1141a0ba4075829522210fc651a845f08024a7c51f849d0eca1b0c3a283f11465100651a845f092e189450f8613031e084c15d82b714721e5c1d69251097220d42ea85e90bbe11dc50687c7030a14540758295014610d41ed812b0c7201ec2008a3287e3001451c833b0ffe28343fc80eb075a17541f847ff909a20d46a147fd891229a23fdc6a102b2053a3fcc95109ce28323d3c489146d09ee22f827a872710a41c9458f88be1d4c2c78507109a175424e87650d861d143fc82e10f4d1fe64da8985133e03ac64447a789ce1e9a2c7c9bb0b1e308a3fbcb4f0cfa2d421f6c1cb07d909ee04a827a8feb03a45b747f38c96175c14a822701d6499a3f8c8dd0be2017a024c17f0096012400945d38082174a3b0c5c30b7e14e461a87610b5d10d635d86bd0e8a1d9c21a849c83fb07f40f545418a82017a3f7c51306a11d860e5876087b7108420d91db07aa0f6a11fc23f1bbd1fb6231827a8fd313cc5ff41c9859a037c0fe408b8392022a0b5c16b037518b630686170c5a1fa23f5c6a5069e19023f4c70d0cc91f96885841a8fc712fc5be47e189ee151a3abc1670eae445a36cc6d9238e10823efc2af1a091f764ec867d13ad1f6e2e0852d0b5d1f66504867d140d10062008d728faf3d24826811f1f3d1f5621f86492036106a3e9c1f109f607aa3e8d18b17f51f3e17482e71321189e23186268f97089c0738cb28f932f1433e8bc68f8f1a84351805e8d370ab4196424581d61274122869b0ed51f0e3e186810d0630aa3e1cbe90cfa2f9a3e0d1db23050e4e15683928f7f0f5420d807523e51ed64a98959067625523d3c97117111a4621483d5092e184c348879f8afe1e76886841a8f37118c22e898c8f3347d481e479582ce2c0a11ac795046a478a276d0e921ce3dbc85083e709da171c20c4795899613448f1478b82ce4402324c43f1fe9095631e82550c890de604592a106f21a922ecce8b05021764849430b86160c446c743db887e0f6c3244235846a1e623c3d1f50686448a2e9c04300250f661ec85d28f0b007c1ed8e2c8f07003c08080128ef711743bd477f88ba117c52b477b88be301a3bcca430cfa2902397c59f0e5d1dde544876f8cfa2a1a11dc08904750cd619a82208edb006400681008ebf08742cd80a881af007c06b92188eb703ac17a4759852e0a645b5475386020ada2c9c3010aee141c68085df0b2511062cf8441251610f411086110c161cf40ab8c6e8e93340410e473d843a36b2399cd0107562a7419b86111b591cb6305833689fb0c0c41a84fc8e1f03ac093470d8afa15b402f46d197be1a0461346af842a16ea1c7c33b071d1a3e2448a6489ab195c8b4400980121352005c009001519a6004868e8c0719fc61345fb8cfe30322b3c18d04fa030c0df44b585e63212218c0e701d22e121f4c4670bae32fa1d1c29915750e4e2a29166871b19f43418be2870f2f843408c28866719f461243318c2205f2196c5450ace191208cc6410c8a16fc2ef853902ad03b61db85c0801303b441380090cd219f44104009865a03b408c86c50d961d1c0048cdb070e246a004c0090cd2118c097833306621934245843a82330cb466d80090cd2118c08c89171b6223cc1d0885f109a139c447411981da00245f68119113209dc58c847f12060e84434857712790e1e004866901d20e3208cc0090cd2122c097864d02310cb60768393001219a4231812f06660cc446c864d091619f4301870f11aa1b041c3832d11850e1e004847b1b6e140445e83a110a90cb60048669025e046607485fa81db0e4c33480ed090e1fd4257880e81db0e4c076881b0232192c3fa882119b613743578808823312d408c413d877a127208cc80f001219a4231812f021a10c2076c39301da1b44196881b1622121422484470c2a04648eb859b0b2e04f2196c2a50fe904f6004866908c60bbc19883330c9604bc38786c1027a1e9c3b187430dc61c342ea865f0ab2175404680090cd2118c1968333074612741f4838711e51c3631f853f072e017a371c34f0c7e14fc619805e8da30e4c076864b113e22a4004866908c60cc4199812f095e22bc243870f0ec612741de88a481db) (q (ReplayFast.packedGroup 6 0x2ac0f689f1151608e44b141ed9b06117c33e81ec83c7175c66141cd821a009200dc0ab03c60cb4283884d0baa140423d857724a2117c0e68a0d12a2006c51c41cd909a140423d857724a2360c25a8235076e12743b187650e021d3c36181cd033618040868595221e284a11ac4b50a0e177c2c9884d0a02111421e83010aee194c26d8aa10b86212c64c87610a2a0b1c0088234865b15dc928850108f6213407f8d8308be126c218842f032e117c7bb8f5f070612720f1c7cb065a02ac24d8a7d029e02ac6c182f3096a2a2c22f87cf043231ec3e9876303c51f4e3808a2f0b2a286a3e7c45f0f9e1d8c404849c8f9f1ecc5038a2f14d61644595432d81560cb43e5c14906250cb66c1832c804b0a54012432d8cfa0c4c22f832d093a1ed61dd8a6c865b0bcc3b286c312c607342ad82ab058a0cb23d0c10d145d0cd635183350ade44c23bcc29f226500c64af803114e51dbe2cd805e8e5f0eec60a458396663082218c431130203ac4d643fb854a32141fd861523ae0af429082210b2e142e37183eb885e02f20cbc7650d86065a1c0c2f90caa17b413b8d010ada142a159c2f30b05066e4a784e7141500c609783d312e200c4074819a849f11f41ff41cd92c6139c50e419b87d60acc0cd41998e8a1b0c22f83d301d200c4954838107d5065e4ad84e7142903d61278764817b191414482870a8a14e407a40ab833202ac9478723033202f451a40f1839a0afc23e8147032e02e407847238d02298205ec199017a297238fc67d14bd02f60558199017a1cbc53040bd8156066433e8a5f062a02f44e5470f92aa139c50746e98dd22c743418b3a8dd31a0433e8b1a8b330a543874437856a1a0c4de41918b3a06420e1c9ed0aba2a1a0ccc0ab251e070c2008199086e070c22f80ab062605642ce85390b820edc244849c8333070c20087650df210dc0e180ab0626066494d883502b20eb4928859d0a7217542ac85c1076e115c07085990d0228c417a8a1c8b331d143988a390b3228ca0ccc1590b3a14e40cc8665841e031c2e0462d863204c417f81c70146446c3e984d5042a07843d04439816e02e401441978632083c952819701e110de0e18796880328fc3408a8886271de4188c6810d062a2a15ac9910cfa264a0e1c14901560c54257855b0386257c544848b1432007434b41c381560c540e182b512c202f44a342b581560c542ad84af03860ad417b8cdb19da02f44ec845f0156164c12286c50df6122c1888a1313ba09ec1dd8a108623122c055859306260b9c2ea86650ab20c442fa89cc86230c444f243138156164c4ef8a2704f60eec51242b5862a156c2578a8b143629ac1dd880683c7078c578424f8d860916273862c838702ac33e84af12c619f425781c313e208e62ae85f514d9070e10c84af0cfa28746cc86c50df61b1c39a845f05e6071c25a8411038628c414882b514da0b9c5bb8373077619740ae8c9f0721078e1dd849c8157091425780ab13f602ac50280ab141209140f180ab09620524245845f047212741df89f884731d9436187ca83c71f64055c0ab048a052440140ab848a12bc0558a61048a12bc0f180ab1511078e12284af048a078c0558cdb096229dc52989f1077e05244b18095086d078e0f180ab048a12bc53041e3815609142578a89048a12bc055840113e2071411c82ab02922a2c4b187c70aba0bb404a86c7049e1ba42ea81e302ba370a11cc4af151612bc4f8814904720c345188a53143a258c1df8f7f0d2e29dc24287ec847312bc4f88149038a08e45188313095e258a189c2ed0c9604bc1d086c10e16089c50e4239895e27c4176855d0c960c4c30d82a5190a052450e82bd12c61f1c144812f012a039c3608107049e1c2c11c85c4880312bc17984b5151628c418681c30556156c0a482c512c629b41dd832d0d861d9438f432d86b623845aa8a76838712d417984af143a1ffc1748a31044e0a54325812f1b322ddc36086c70d8a057438587350df6070c17381eb0cba02342b18a6c86230eec34b40ab865a29741968245080212c430b8ced19b60c44326814914ae288c50789e312aa03ac17280ab1b39100633e8a5f065b0cb4122840102921dbc00e848b093a1d94361895f0ebe1a5c50c81670e4510064ea832d848a0524122832d19b633b42588617080210e41df83bb132d10e6200848b093a1d943a28949129a1ed44ac894f01d6201421c83ea8c2f17b446e827705561f940ab85450c2e18fa200c4010916127434b87650d8618b61d089dc89630bdc2838577109a12c41638b6103e2032c55044b18a0e177c258843d087e340442682f718ee0cac64c862d0c72072c20d87cf0a3e017a404c3bf07762fda196c32d04891fb621483130c360a9464286450f7e0af42a28789050d0cb633e848b10120cb44b08a6b14ea0eec3f68697011a286c2ad82c7222e275a404c48b03db258453589ef077607b2196c4b50852258453583bb100e286c155832d13ad201e2458696900b0c443268d1a9007269c66d89a0900305244cb44898912122c53647ff8292258a3fec52101e91fee0638d308fcb0bdc2f68277109a156c15582c5160d1f3e25888e5087e10f43f286488f97276c1d0894a8f8f27c41d089628ebf27b41d0895e8eb726ac4bd8591137518b6180862c82eb0ab40ba42e785ce1f2a38dc4c90ebd) (ReplayFast.packedGroup 6 0x23416f8087015629640cd8303056e288c22087e7052a28d44fd89e314ae0acc35f8598810f49442b787e709061a8c18181310caa0c6c0828335010d0c1e29f805e85bf007416f82eb829209ce139879685bf297c3418a3484e709cc046801d05ee0c5c63b89ca84e7023418b855b0156007452c89a704e604344aa8a0f04f70a5407c4273803a288c055801d011a126c1128a5c81f303e427342258c2a0a948eb83170b36167c2cb8c850dc60af41f541cd89de10620cdc10d144504163518105033312fc2cd83e0811b02340cbc01d14b9023600e8199011a065c2308c1325361dea0ccc199032e023494d877e832f0074530808d033220d4046819909060c0c33385d50d0200740cb929b033633b451a419b941e295c5118cc30b2a1c143a641978d02023400e80ab032d0666340808d003a05243e4419782922f02046c08d003a1c8a046c01d032e0074055849b011a28d453082350e3d0236046801d146a29843878a0f0cfa1b0452f870119da1654511419788c6200c4c5408d8156296400ec1cd0156023453d819906060eb441a82b70baa00740cb419980360234076c683150d023600d80ab044a066435181cd0fce49441d685590ade175437084dd08820fdc0ac821d0b3614e43398485033603b4046424f85320b74192408d88be12743b286f90e621d141278563011a004c0708dbb144e0bd4509424f9422330c531419b8eb2066c22f83fa83371dac38c89e9056628020ccc22500361a0422f80ab1b06066c1d685d5106a4a6c53f87b5093a1d9450e819914ed091614c82b28337006c0cd83bf07761a045fc419b8156360c00d868108be066c0558d83044a006c340858e844b02ac00d8683048a0734404845f0936093c53e8487093a27bc3b1876b0e021d3c38c827b0566281c2cf822123ae17f45178307021a17e48878273143629d411289d7055a1e02159c2df06120ca213dc299052e286c17e8a2e849f29f422f8487093a1d9c35e8a6b049e28bc14b832d01c2043417f80a3028e11f453a8599143607944eb424f86e6117c243849d0ec61cdc8eb858d07660d2452842458622006a0e6c509003503d614b858a806317d460a401b803600c40a48a3e8063006c07a80ab14f600744af848708be127434b87630eca286436187450e9600c207ac01b01ea1e5c0e680ab14f6121c22f875f0d861d9400e849c83e7475c14287fd05d507360558a7b096a16044af8a871432073451640f5803603d40a4840083331d146614197943216f453940f58156006c3bb8d83032e066407a8a8908be1934200895f0ebe336c36086c503e629ca07ac45f01ea066e24e87650d861f1a07ac40119b603d20cccd830da22cd417b82b7182e26dc397827a832f02ac00d87771b060c0453d84011512257c15b84b514e628b41e98199021a18043a8840881f3039c58a40f588be257c5398199244100961998c26803702ac00d8025032e066c24d82fd029200fc243845f146e0eec24e87630e9e03d42438357080e03e451c419b829228ea0cbc0ab003600940a48a3b032e00fc243845f048a066c11085fd07e212743b1874f0816091e07a8a36848b052422f83ad0baa0fdc1c1419b829200fc243845f146e283450f89f714820eec14a8227061a0ba424e87630eca1d9c380874f0df21d1435e827103c6049c09489c7030228e4070807b0a8a11f40dd815d048e175451983ff06920f4420341978292065c51d408787c2166c263839902ae1354043878303a1065e243845f23ae163451b8373077612743b18737076603d61a48a32804b006c24d80250b02053a012c24f0036126c012814e807f043450f40258156009401f82910882065c2438cdb01ea0eec122894b0d2e27ca07ac957144a2844531810d0c8500960558197090e117c0cd82b3044217f407a849d077e0eec40487a3173620040128b7881eb1d8c07a874f12ae253c78f89528337066c1dd8a6b1422255c0e68a248337121c22f849d0eca1b0c0cd810d048a281c4a5802513e5091622f8487093a1d94361819b021a1d9c35e87630e020c34122894d052a089c094827100f606044a382af1949091622f8487093a1d943618317048a1a5c2ab89c287f7292c1df849c832f29941dd845f032d093e00d80ab0936093c14d814e85fb08a418d861523ae0a8411085970b36142a127c45f049e1e9c1fd82fd09390fee3b286c30ff1093e18d849b07f5065e3478197093903e61e885f301f2093a0eac10d0c02443a00dc1d50292006c41a8312803707540a480ab08be28ec00d8313075a4a6c2ea8383943e28e4506810d0b3221e4661401b8156006c0ea814914760e0c1d6929b0baa28e450680eb1b760edc11c89c687071f2c0ea437f838a499a196c7a1024d07ce3a381f28473151415385c10b8614b42b781a50c7e177c0af8c4483e704bc0f941d5803607543cb41ed834a18fa0eac0ab1b0607b40ea8cdb093633b411a8a7f0f8e29dc5188a1d0d8a043435e859883ab336c055849b19da08d40ea823912b2253c4a6810d0b2a1ae42cc42398c9a117c097824501ea1b0436286cb093a1c043a3832d14260f4c0748238865b04bc32680e70b2a289c1e9823986fe10ea11accdb0bda0aac3f28545085e191a0eacced0c9a336c07f843112b627a45378a29142a0c3c14a822703aa27441578f4283db))))) (q (q (q (ReplayFast.packedGroup 6 0x174400980bf030d0e66181839888bf0524076830d08bb108c04342e585ca2dca186c149062602342938400827b04f4502430b86162d441868b9885fb134c17e433589860cd20f1c46703c50666264819886fb12fc38d4247846e091a00dc237003500761be801c88af0ba43f94445887a1f52220c4290fd507360998784807700ec0e6443b84ae051221bc9c103b6381a211c3cb0b3e088430583828817167c372840b09e61cf2192c3251409106675582431dbd102e2cf85be87f715242dd4381863a0e02124c249010e092442d8237048e0864189831d0b3e1cec1e583828493092420383fa881305241fd4407829203b21fdc237048e08643cb43f19ade272215ac4370d020ad21e8c36721910c9e31a826085eb352438b42df819a03241ce429ba3be062a123c2470536006c12383d104920b7c1e583270b02100c2ad82c504920aac17883f10be6370c33582f524022aa42e043f189361f742a285c10fb6480421787de87df28c433e8a2e87a316041248776865f1a7c728432785e2156c1639026848f0f4400d82d70936021c123832f0d06021c42d849b062629d417e8a2f021a0a5c193865112c10c9e42d8327014e03844f781270d7e0aca123c0870936091c1978a38848f126c043885b06260bf401f8a4108c2121c123849d146e0ef4519424787a6121c3b1874f048e101a1e8c0ed0936193a08dca7d0cfa29fa00dc3d10236006c1f78a7d0cfa160453f43ef9b62021a1e8c01b023609241788c250cfa157c613413d94d21644544411b80360b5c1e880ab083a12bc0a4855b060a0fbc08d813c8727151432343838b7e1704126c53902a9046e33e848b070627bc4b08a5114d616441de849d0ec61d943d986c30ce2046c2fe89d7072629d209ec0ab07062a2c4b18a53049a1b0c3b28489027a29b2126c35b11c229dc070824c87a302ac20e84af0eed0e0e1c18b0907d5006e1f8801d07a20fc41fd801b08121a0c605440989ba1a04606401b80362f021fdc0ab07e30f4442d83f107ef28ec3418a7c87e3216c18988dd0c261a840c7859700be14fc21189c70d06275a1f7c2c70576409a1f6c8dd0c261a840c785970fe2017c29f863c87d71184231896087a30f445ef8683049230921e8c0ab083a03b60768a3e8707118422e8a74865f13040a7432d949e0ef45344325947e085c4f642d98b2e1fc216bc2d713e5035e06b808685af0b5c12482ab05e22a343ec42d785ae023420e82d90fed0b5e16b89f70d06137450342d7969a092416b42fd8c4a0bf218fc1b909b2342a187c591179d0b963e1847f05c90bd631f8aa91ad50b9658c87c285b31a043418b6885af1a0c5b342b98c1e30ca126c5f3159109262f68b19075a11fc13940a78796029c2bc839e846b11bc2fb422b87960a9c2a28aa1049a18fa111c61523ae18fc2cb859b069d080e375820283bf0ba432587a903bd01e615e8f8080db01b48b0807883ab34cc74441d3801e0c920a3c4f92526162209ad08f1ef2048c74c40c5826a1d54595409f828e031404f884d15f1074616383ec813f051c06285ed055a0b5c25d87570456028c04f84bc8323147402f4147818a051c0a4832119b633b407f8a81096204545978191135e285a0c8c1d30cb63c9434387bd0dea088a07dc00d01f505e6124833b0dfa1c441f74147950203143f3814e8203017c0bc8d14818b031454081010c2e08d209ac48f03a9040632780c481af11fc2ba86630bbe1f3415d857b0d4608744fa805e816f02dc95240c593d6285c54080d7018a04040a38db119b60bdc5428135140631ec4e9414785ee326c4e94135844e0b94187864d19ea071415c869907a22572062ca8101ae36c40628ba719b62ec4080898907420254363873517560e0c5ce41018292035e0a78a17147a2a0406b81590a7216742e080c5053203340638191065a0ac42748ae281af285c54081590a7249442b2929b075a012418184830262031432982f5063e035c0a380c9065e056429c83eb1c020ac206bc13501ae0b640e8810087d7274c0e083eb03710bd61d685d502b214e4928856509f24a6c10e86a10b36116c5978675060a170421784570c8a03843b68291229a14a40c082f5179a2f7429b8bbc85eb28ac11386f705e90e662cf83990442145c292866487d721bc06685c0818b33b406243e188fe15d41e5857b0c3a198a0adc217155503164e98a8102b60634153854509d608e40df8c450372342c062864718a61734217415b9502056c1488545047203340e08049029d056e1f08a8107d60a9c2a28239079603340df91f509d22ef4591899b16ae2d240ad8bf087d72a0402482a70a8a1a540ac43e195021b8454243d182360e8460143bb8a7a017a19bc31d0af60eec19c82bd077e0cdc2dc805e877f177c8bd43bb8992168c39e43b38532445412740498606120c934804887331a8c110928b087a023a1c7c31d0e6610f494186770b421d221c1c46506e60ee41c743578a7e078210dc59f0442184435b413f825e04fc1e9821a83a3003c0e843358632063415381a5192d0b3e29f85730b850a3e18d82cf0cf20a3c30f86230b2e15042e140b981720d52199c42d0d150cc62cd83308173147c8e7820f01724532196c51f065347d41074325801a02ea188c4f704c50416309817c810f023416f84dd003a283c00e82eb04e6) (ReplayFast.packedGroup 6 0x926156866c848f127c22c42379eba08267b783611ec907ce2b98ca883db11cc31041d589e60d320dec6570cb2017a0cbc2e1223226520aac155030d065623a83aa830f0c7437941558e5a4a12097c2bb1e09049636f81d903b63ada06ac4f70366151a019c03309c60352055c0050155046e0ea811b21b60db4855411b86e2359207bc00515a503b600289d281af099419440ab991e2a12052c60f072d023633f8a88810f186c3dd4049861e2d32018c71d0515009630a8024805f0c6c26740258636475c0f982850e76165c2a286ef03d1007615381ec80370a4c16e8b308027030c04940058026092450c80050036004c0a48489032a257a009c013003600140558db104920e9c0028249002602ac1e5801d0a8a14b45508571055e029c18f85c103d2006c012818d196d00960028013015636c40a483cb003a15142968aa10ae20abc12480a7063e1704290844113660cfc31f85d50ab2006c24483eb1b321b1436586fb0f620b9c65f8bb3175a00bc5cf401d800a004c0558db100361f72009c01b000a004c00e802505ee09245c5808d029211fc4db86671b32175436286fb05ce2ed46338af4803b006c002801d1b62023200ec01b0026046a00dc013000a12bc53d800500360c5c257801309360f2c211855b044a029c1be89d080370bac002c005080200740028013251e006c50c8087003a4a3c018800501ae092c02484630411012600280870062007406b818f04260aec19c85150a42147c23f824b056e004c947801b0c26125c312895f145a0294024848d05260f6c3b680f70e3a109422782df037a13a457240d781560072018c00501ae00c413940d7806200740028013251e006c5b94031806200142004031846e0074043818f0c4a125c309821305760adc055824b08fe0ce433385210a3e14542ea80310f3625441c78d9d0d8a1bec1738a1e806311fc0528049091a0f6c3b680f70e3a109422782df037a271a00ec087000a004c368801d1716006c41a8277083a0e044db8559181200c459a401d80260014368808701ae0074604833704962d9459a8309042e093c38986c31b32065c4db40d7802600145ef4087800a03b2017c3bd0c4d00160438005005e0f84046402f810e0c4a002c08701ae02ac1e580050d021a0c0178b690aea2a84558402f810e004c00d80050d0228740aa800506121a0406b80ab014e0f2c043802f0aea2a84092896d08c617da092c217153500be18486e9024a0ad2002c49b029e0014009801b01ae02ac05383cb010e00bc2a282a71542170418f85210fb500be24d808701ae02ac293802e800b035c0558087025e0b5c3fb8b3f000a149c0ee8227052a2d2c4518974825f004c00d8a0d02aa021c18580130036035c05580a7079604bc00287cd0aea077416d8aa10baa061c3268abf0f36091c1c78d9d0d8a1bec1734247844e1e6c4c6896f061a0a541bf4187973225b45ed829519bd04be21a86e9056a1b5c11381c5025e3664360870b0c9a192c5f54155810e035c05585270625049623184b881af004c09283cb010e035c2ba8aa102aa1a0457b415580262b42092c0870119035e1c68386810f117406b80130036021c09280ab0c261a843128213014e0b141828691030e0b7434180ab014e0f2c4f78a07145e29d410b822701d60ecc2ea83d902aa2a844eb41879a8e27dc52089e11472287c0e28456824b0fdc009c247030e0c542ad812500262862139c2e50119091e0928013048e2862009c013024a257c2438194841311dc19285f6832b0cb434b413b857a362a092c1870812061c00981251b6209ca092c013080e004c1cc8195030e004c201849b079e09cc22f846307e20abc2a28c7b154214b42e082db057e0b041618571063e0e2c2ce82090ace40942178479069e0f5c11d83ff019e038403d813b0d8a1af4092810d07dd117e009819507d50f3e0c380130806126c1e782a504e60fc42a2822b15421704622815f204a178421743f1832a1f721f5c9630cfa25821e7c195030e004c1be83eb07de251c05a83a7943a19f450d437d855e151455085c1063e14841d34195832a004c203419580260fc424d8403030e08941be8013032a0f3c24d8403030e089423189c5016a270a1e7c01307e20f3c203c0a704e50fc62118272879f126c2018187044a0df400983cf032b0abc2a28b0304e60f2c55085c1063e06544378f39019d0f3e0098946874f2c0c18f845502fe003489e43078b2e0c1a1cdc5390b810e661e58272871f1fd4186c0e701d626320c3c0130f2d02d6086827a810f28343418a1a802705240438401016a061c0098087080628fc0cbc47706061234070824b048e0eb42ea8a19064a065c16e83b3044e28b20cbc303091a4a6c3b691d124a215ac1d684f9043a177c12584830ca60c6c8eb84c70d1a0f3c1c584fd0516174c153871d07e1061e0cb8087816a149c04341318b36170205ac4070f96021c1e58481014a061c09880870026029c1e58403022a1a0c1238a0714d628bc50d8a5113de043414b8309077a089c1598d131a2e02d2098c087079612040528131030f2c44224839c8263021c0a48a37080604541e58a33138e00fc1de83490a8a3efc2e0859b06a902fe30889f480270c3422f8337073249441d684f906060c7432a8131106a16941c785df07360e9c6918dad23ae)) (q (ReplayFast.packedGroup 6 0x126c0798076822f04540118067054e020a079cfdb054e2722062c3d1000e00cc061800d033a11d4333863d0c8e0aec15f851d2512082c3ed403380360f44003814b0aca15bc00683f90daa0ccc75480ff054a1134019863d034a04547ed8f2e80671b541e8800702960ccc00683f91d520a9422680ff003615bc0ce90f50b1a177c1a3838b006608e40dd81151fb6342c0e98076806749bc0628f4b1e8e3cd49118e38803700341e885c2801b15142d886ed068e18dc003847522620aec15e8629017a14e41e88333075e05641fc86d521ea03fc08a89bf0fad001e00385b10c6a1bb2003c3d107f2003475489c9001a0f441fc80e305020034216800703ba1bb41e886d521ea49bc3a085650ade0eb407f83f9003602e421881170342069424784050916090c50783b91421006e0168236801b11d40038667057e0b6c15d81dd0dda15942b786d5075a03cc1e883f921ea007400681e10066045400d40b9827e3da41af8f60803702e408b80e300f610b407f819b026e08241dc81a1179626a45d48b83052e006a09fc365027d04de040863303520f7421c820a822f0a8c0f44033800e1bb41e883f9001a02e42b78565003a11d433382bf057610b436a83ad01fe43d42268fdb022e082c0618032822f3ce408a80779e5a3cc479583c51dcd003600386ed0ade159400e84750cce0aec15e842d0daa0eb407f83d107f243d40b1800d01c611347ed80330a420e2c1df85ae8067038c0dd831f1a1618cc08b80771e5a3ca479880331e4501de71e8e351c6e1da4723400da39e44fc0dd800d1a15006e26f80e702561aec35e86c30df21c5409b80770812006c0eb8b2882c743d400386ed0daa15bc2b2801d10de0c7c20781af085a0eb407f83d107f203240b1844d0fb613fc08a8fdb1e4a3cc475387c51e41058e06483d107f23aa403d8475000e199c16d842d03ba1bb42b786d5075a03fc07990f50472020408a886f02fe0c7c3a082910c66103c3c8848f0fb613fc12381a1089613b420984e50eea455c0b182070831091e2188a3b02561aec361895b09be01dc23b41e99f9e3ec41b08fbe83430a8c086819b0772289209fc36b1eb5001e12383d107f2177c2f486390c56175421690f50daa14b42e1805f03d215642ba831f0662001c5708adf15d22b6c55b8a8f15ba1934248813f0296254a003c481051606845628ac31582001c563424787a20fe42ef85e91d5218e41a3842d21ea1b5423a858d0ca614b42e1805f03d215642ba831f0662000c06280e307be020c00b8019048d0f7e23a8653001e0044123c37b07be091a240c023090503165708aa315be2ba454780c5042e28846768aca87a30f3404f43b38dda027a1a3c5e90bfd0b9e2ea85eb05ce179c2368bee862b1e7432442ed868e0c542028fd106ca3f32171cbed223e0fa216bc2e305da0b5a1acc0eb07650b9e64e82e6865707940a74315a1c643cc1b290d0854b34e41e884891cfd082610485a6854712041b583651f5d0a76576810d144909f60a680ed05460634152829d062a0cac20882bd057e0d6413e80c3037e06dc27b817f0c36008a13bc09f04ed0f6623a809e854b0a9418c832b029a0af4143818d01d904960928b2c82270f641ee8112893b297454c855d15fd0d161f3824303ae0d121c7c54d0a9216ba186c38f061a25f2230ca1901ce118224dcf671eea0d847af448f891e126c874835f2171126e1b283612151123e863909d06d6435a245d0d5218a0dac84d44699f82420c0908e7e88bb41dc84083631ccd082622e82091eba047c7d8420986c20dac104811f1f7d0f5e14b829907ad0c2e29c853f03790a7e074830a82f30ba42eb80eb02f1094614f825087f3124c21585dc87ab0f541fc42f987a611a2116c2f9045a178c12e448986ca3a521e8c37107a1121e5568aef0b222c02242cb7f02f901260248be889071c9c8f380e288cb40e482384051f250a0601191e681c711942ec828101c512067e78fc306be3ed223fce3b1c7e0dac721419b8336296223dcacd052e2b0223bcc0117461804603408d811a2a1a232c5d908ca0db41af8e8088cb39d41b39096876b0ed4754817c87d70fac19642d385a61a22003c3d3000d118e1aa8ffb0a3e05f2230ca1901d626c2102c2a70409117e156864486970d2c730445d9f9e422408f8f6e8883129c197c32f1f59070e0e18a5c886b25cc4dc89a4884b0434516441d85a2000412d4409844e039c6454407829a101c14a8338880f0a4454682f1029a0cda1edc7e31641013604e804d0051093e1ed867f049d10061aa91cf0a650bd630585e30e7608b431f82bb0a8a0bd2003c37308ca0cec1dc8006800b00143b843f7800a26ba0adc00502b5027e002809e87e3001459743ef800a1e4a1f5c0050d9d0f1600283c4878700141e143e1800a280a1edc005181d0f5e0028b6c879f00145c943bd800a2eda1d5c00514e10e9e0028bb0873300145ea4397800a30721c6c005183d0e1e0028a78870300145ee437f800a29321bec00512b90cfe0028a5a867300145154337800a285a196c00514790ca60028a80862700145f2430f800a2f0a185c005170d0c160028b7085d700145c642e5800a2e3a16fc00513d50b5e0028b168583001455e42b5800a2a5a149c00513050a160028a6684ef00145414273800a2a12127c0051821) (q (ReplayFast.packedGroup 6 0x2260a5838680e7180c6124019803203ea029c08902960224215849702ae12bc044928f079a014c10982c701960aec039810507921d741a681f1064901ce0448213057604142158475033a44c487c85e9001e0f2491b40538112084c16482bb251e04142158073092e184c348811d0952022c28a868d0b6a03d42d491310eba154c029810b036a03fc693910b0695022e044842b0d22041403980ff0115047604481050856125c309843f0629022694782770c4a0ce408e8073066e0a64044832900e60cdc1138691014e0eac19f817901e904d61dc80f4823b12bc1964089895e0cb416f83e100e6027c57e8277011200140398691066e089c10b83ab0bae0d62044c625067101ce039808901fb0ab407640c182b60ad205ec1d3034a03f2044c21305760b140c7807311ba184c044863f06521a8416c40898a2a352402f8597065101ce24b861309a610ac0398089088a12a2044c613085601cc12a83ed020a145410982bb058a02246a485470c8209642f9928f09a6052c06687c116ba023e36c81b68113184c215807304aa041428a83ed251e0ab493a40738856125c0f68613095e10ac94783ed04260b1415d82c7020a1b54044808f017a18f432285f100e60d3488089be817b14542a385f10621023e309842b251e0fb410982c50576041436a84d3092e0ab422f817f04b605d40d9814b0066442c20d80bd0196023c771842b07da2ce452e408f88560fb436a81c28113084c16382bb058a10ac1f681050daa0224131825b0be20ab41a69101093a41b2045c0f50182147c8a586c900ea349a044c21305760b1421583ed020a184c0398b0f0c8a14542a381b31a5d01ce15682530c7a14543f0404da5321162019c11d03420cba016c0e306861702014c58509a2153c206400f80e60334007401f810201fc014400f86020adc04f807309420f64180866707b2027c0398301079206a400f800f0296194c89885590ada000c019802d0daa03fa019c7a506f6005c8b0402d823a0684220401f813e01cc2538301056e003c04f8073029643d41ec8301018e44c42b6857d032a1b5435280ff0c8a14f428a851b090a04d41078486801f0f6418086671a02027c03984a107b2027c0398301079200b40d480f50ca60b4c0198459226215b404480c706f607ac0078017003e07fc0d88d6f229a0de41538110806701cc0658d94805b0f641809131089e01cc04f844707b206a406580c701160f242e5870d0ada114c07a814b0ca61d4c36a863701fe00cc6b7808f039a0d4c026802902d200b20d4c09f094e01ca008c0110032020a04ec09d03f9047608e832e82b3056407a41a5803e006405d40b987b20c043334073813e0c041ec80730e3a02f487d86370daa1d4c0a580ff07f2046c064917f017207ac153808100fe04540e4411b823603d205cc09f21ea2752039c09f0daa1d4c0a580ff04960f64180913107f243ec0ca90f5034a053405c85190c52146c07a81a9185a03240f5819f022a01ca0d4c02d0d3902e60a580ff035203d48e2802d017106a607f8078834b027c29e81a480f301e407a41a587f21b5407f80f500f24714200407988c201e20d0c11f024239020cbc36901e905fe22a834c82c70d2407a405580aa058c75c81d91dad058e0eb81db2019039e27380e71345056622e929d1cc60d9c83a40e381c603d209bcd6f01e9046619d80f4821f0ab47cb40f5821e03d4519411382ce370a087c14d06fd03d60878a5306fe03d42168471026e46a207ac0f50232044c1bf84d3220e28840a58953052e065c5244157817a056209fc495051d03d60878a5302ae04fc1bf814b12a6134c510899d092a1ab40b1842b01e9058e1bf84d31442125435680bd02b203d652480f514950566309879f083d055e089810f06fe001c36a8b5917fa286410b84d3164a052c1258a2121f60b9c4a9413f86fe04de1e68a4e8227044c08cc10f14a5044e1bf8619149d043e52780070cfe2942085c6410fa21912079c3cd088502f621f921e8043124c010403388ea194c08d8d6f09420d5426584c9006502e623f80b91eba0dc47b040b986de0db47b7408f9eea39041b78f5e8067453400b801904d1001e019865b04ee1b5405c814d017a0ac41e6814b08ea0fe408a90f5000e16fc2e081190aca14e4199808f01fe0aec15f87d70d6e26fa05ec65b04ee0f3400384428173196c13b83cd000e1c8432d8277079a11d400380b90cce18d42e040b98cb609dc1e680070b82196c01982770daa10b418180ff05ee0f341fc811521ea151431a81dd0172361c039c0bd005a01cc062c9c5021a274205ec19b08f600b479340b98cb600cc13b86350a8a001c21681dd0daa0c0c1e683f922ca272c07f89c9005a045434e80c9018601cc14e83b91eca043c7b840738dba3cb2019c0330ade15940d2809f08ea02f405c85390c6a18ec0ab866704620aec143828900e6044a05cc09f079a001c2e04079817208da018c079006102f6019809f079a11d400384a9088e181c1cd81568067027c00385bb0b7e11d437691310c6e18d431482bd05760afc42c80bc800f001c04f401b81ee0a64160400d87ee0a7c1494007800e003423a801b018a19841e386450ade177c1c583d10066030c0a583f90daa0ccc75480ff022e03cc226843101820bb423290c9217a3c4c085909481e7) (ReplayFast.packedGroup 6 0xf2c1db8285067e0dcc0e680a881e30f3405f82de81d70f3413b40a982920df200dc59f063a0f3400280bf013e0f2c06380cd0422083c15f81cf23ea006c2c485b709f213ec8a286790cea04dc223843d07fe1e34906863307e22a340e083ef1f52065c0ce8e4880370f3405f80c7019608442cf820f040e0afc2cf801b151a02a431885ba8037167c002814f0d6203c400d82b102ee049415a40bf879a02fc07640c1838e1e1c10540bf817e16cc065812f03e60f3408082ff03e20b340e580c1000a166c0e8847d00be3aa434982cb07ea45ea060c10f021502fe0668545021e04141e583cd04920304002805323ae02fc13b83eb0b760b1416385730ad20874618821503fa0fc429483370672060404f81ed044e09c438186f901d6040c1be873904f503ae0ae81a31882324a060c5450492043c08283cd013e0f2c07e85bb0ab215cc2b48101026e03ac13b81fb018207b4113816b03a610a423e83f109321a4c07083f3024e05e435d81030df233520b5c5d707d21eb437d8cca81d715140754101821e2c32075c2a7003a04040cb85e101d503f62a2810f079a0a44336809f01fa0cb2087c2af07960f340878545029212d413b80cd06fa1ce40e0814782ba0ce42a58336820b47d40668ca5019a47d41e682af0a8a16ec0b585690216087439e810503220f82085c3cd0157027c055832c820b09942f784c481d7084c0758119049d03ae075839681fb03f433f829905d503f614c82e481ef15842aa809a81d719fc1c640c185ca19fc18240a386aa3aa46d483fa81073e7c1918fac800b001401283cb0106374c02982fd085e0fc408a8f9f1f5a3ecc1918212804b001401280a301060bd42df85c30b360c1a051c00505fa020c002802505ea02ec2c080a28177151437285c10a5a11543b740a380a60454051810b0aa2102a051c02500a60fc407b80c1085e3e7a041c0fd000b009413b802f02920b5c02980830636185490691d70b1a0cb405a80050c96119c16f8387066e0f8410b829901d6078c2eb81c501da1d0c93382a70405020e076802f0292009413b808307d6028c19b40838a8a009413b865b00a6081c2118147085e020c32340a387c20b7c19c81c5020a02d2041c54504421b943198ffb051d00be02980ed029e003407f82af044a0fc408a84071e4d00960298277005e009405a83f1070e0ce4076832b066e078c43c8598805f009402983f104ee0c5c0a4855b080e0df400685c4804b009425a832c804b0c840a7862d004a2c4421e86930eda1b9c05d805323a2066489c91d70b2e028c21782cb059e033c02f804301060a9c01742cb8b6a0a3e066813683db0b7417483128117022c0f6426984d20a3a0cbce6320ea065c83d42c99522046454a41fb83f60f3a160c0cd074a0ade86e90ad031e432a155c5151bae151a154c2a90556434c0c790e4855706a40ca90c0855342d484c81a12145096612c8e8e85270a4c82b42a58cba2902151ce6920f20674841429f80c61fba14ed09f1d12067485e428f851e428a12cc25921490806100905e8527397c0ce905c851f43040ce8e8c851347d472c426984d2063c0d28e7684d342640da8e8284c709a413181b5035239aa134d0771cce03d484442639cc605fc83d425b9f9e06d47da4259833a06d486142558c760c9a129c19d1f7d07760ee90c51d220674853424ba1ca06d474f4247835203d47464235846a422a121ce97047b42b407a90ee84733a5c856819d219508de0da90ac846b39b40da907c83bb077484d81a51cf107760da81dc846302d407480eb129908b615d9162843713c40eb803684270e6408c830e804b0a840124209a11241dc0ca9080839b11b41d087b90399081e2cf87aa840339840ce905883ff0aec92641fd87ae0f3c14a8304817f19d405f860b0d5d07ee33f83bc83f308f47b9402d87060d5c01641ed957e0a5455a41e99cf6063c74341e1a152431c0ce8e9283bb3a140c78e90837f06fc8e780e283b32f2408c8bbe83ab003c3f1414182822d720c8c45b0afe45bc1f8819103aa07ec0fb8f9483ab3bbc0fc8ef283233e3c7d182011de101ce0398bde821f086425a814d021e1a6c07641138c8e19140c885c0821f0bcc2ad82c7204e053413b814905560b14089810f0f1603b2089c14d0be6044c076410f8ab21ce4087842f067a18fc2ea837d02cf0bbc32f87af0d320d6c05a413fa272038a087c6350c5e14e412f866b042a036439f40b594e6043c51c800714ea02d433f8a76821f05341d540b58756052c0a68a39139e25641d5810f13ce43d453a846f079a04fc0b382ad144e284c02980b514dd059e1d5813f144e0a5c87a8a7508de18640b38a13044e2ddc198854502ba2c0a0b3c3ab02ce0cc4550822d0429043e1d5861913fe085c184814b12b2134c0298007144e29bc08a8a75021a08d414b8a13021e273a0e9c38d0cfe0e620e6c0950aba0e420c8c5c90321072686790e1031e42c20ddc1a1032a429a07ac36f01e906d61b680f483530dac07a41a586ce03d20d0c36501e906761b180f4832b0d8407a418f86be03d20bfc37101e905e616a82d2810f0c6404340fb8a2603ea089c2a9022505d602984628027033400941698b6207520adc4d10669055e161841c823b1b5404f410b863a086a082c46708ad03ee03182cb0315022e14c82971565)))) (q (q (ReplayFast.packedGroup 6 0x32c14782ab021e01244f680cd003208e40d884368093001400685ab021e0aac00780cb03de06c400c4017801a001400b812f0b55005e002800d01e20f9400b877d01d601fc03a8ea9020a01f434291f50686003c04480cb03ea07fc0b7911b0386000c121841505561efc5ae80331a4e06c431b82ad08c23df475781711e7d003e00680f1000a02a49199143063a049c00792610b0e0f641e382bf004a0a3c1a18de6801f03c4002800d015248cc8a1831d001e05a40248025051d01268fa80c0801b0094006804923ea0a3a024c7fb018e083c0028a04801b0014006851b004a031c29e820f1a622ab2006c00d01fa015c09286310c5e0066029812f01120014066811514f611a4212816301062f3a006c005011203c405d80cd011a0014044802501c201fc06380eb0092013c0588033001a47d48a981b716ba0f5400c400d801a496485d80d916ba012c04740b1800a442c09e404f800a03c4044802500fe031c0248a5d052218dc31882ad035602c450c80ff08c2013c083910b02ba1d6c23680f8809f03c40028a5d019610846938ead22a6013c7a08f790eb6025410f40499b5201240d581c6827b04f40ae41c7827a34c48668b6302c62d92024c15d0402072c024408d838a071c0468025019a031c10781ab0402072e19182a2838f001404480f1017702ec2a384f5076614c20e2c0050383022451f415da19a057485741bb821a256a0d1c119144506661f285c0832f3d840bf8e3a82f305e40cb81a9031e43520cbd09b034242da0c8d05720b6068482a416b82d63dba0c6c1a11f69061e7278e4b0352394a0bed05d032a415a0bcd0e7037643120bbd0c721d206548544175a06e0654819416b9eca06547ae4037870a00da0b3d0db20ca3c548ba903c82bf3b440d48ee081db035c1ce844901d9056e14e815b1ce6063c73f415d833a3a620adc29d034a06d484a4155847e07e20a7d043074a40e2085c105021505368439079036a39a20a4c14917ad052e8419087031e41e20a4c11914b9051e82f9065031e41620a1c143213e42540d090aa8287050c85e819521b5050e0c781a9219101be0a2818f20110036037800c827f1bfc0064137a1f20032079c0f300190086010800c82630ed4006412f82ea0032095c485001904a60aa800c824f061c006412582fa0032089c6f30019043e269800c81df03bc00640b181620032085c27f00190416249800c820710b400641018856003207ec495001903c61e4800c81db12a400640eb894a0032072c4a300190386250800c81af11cc00640bf94ba04d45e740bb81522c82055c027152502a60ea8184813f127c006409d82860032046c51901ad02260a6800c810f021c0448e9303523a82044c0f5036a43a2043d0b91cf605fc854400180020b4431d863504b901fe0a5800c80ef3ed485c8405212d00be7d88fbf032a3f3a012c4a7001900760468a3e80370034253862f027d003619480ed001a0c84055801b054e151400282230049006e0068321015600142a280f1003a02a410a801b03fa014c1f885c10dca3aa4071807b02521af438a82df05660f8200ec0050152003419080ab0a8a14b401280f1069e007402985c10dca19543058c3107ba3aa415e82c523c610f4224802f01c601fc04081af013900be190809f0e4a135c0a7401d8a8a02ec305863e803703c42a286e5055a03ac17a80ba801b02a4002801b001a0ab400e80ab004a02ec3058d66803b0034156801b04ee02a42ac8545000a05241f182f10432156c1be84550b8214b4162858d003a18fc12f86a501c2238436187b704e60ce45958386803b09dc23785d50be6059a006c01b04ee02a42ac8545065a0abc0a4837d05de11bc006863f0baa197c3d7869901ca0cda006c01d02920df400285450a5a170415782770152156428e802f1096017c27d84f90382022403d8429001a238436286bd02560cdc14a82e3074d00be00285450b82052415780a90c1a173c2e483f1022a021c18f802f1e72473c00680ff00ed021e13b814906fa11bc2a282af0822051c43a402f855e15141f88657003a05241be80050b8209dc05485590006027c18f87251e7211e411d8df7019e038403d8aa511c1007615780a9000a009464d80bb057a182c618401b80360074017814f054e02a42a2800504fa12d418f85c10a5a064c0af863f0c2a16ba017c01d0036151400284cb02b60ae401787da803b007400d82f1029d0076642832c80370a9c05485590006151400d822905f6007418c815b031a2c9c33d8204803b027c00d82a703ca0bf417d80a90a8a00142e087db071e064c115848d114206e200dc545054e05240548559060a027c5208087070209e41cc822308fa0ae4002852d017e12fc0c9801b003a31141fa8692817f1f6c10a80be810f027c15380a90a8a0014029861b010e170431f8645085232dc67840878c360a9c043818d1a1e08bc275843881e314ec09840eb855a1e5205fc18d063d02a60028aa08147063c7264089855e0e4a00dc52d022500161e680050152053a002c3cd01d603c433f827301e2006c18483cb01d60f3404f80bf000a014c22880a3050a0b7c19f8337011203f40e282170aba11ac0b187131af6077a07ec2df048a0cda00dc3cd01fa006c1f040fd81d603c433f83cd04e503c605483cd065902a607880eb079a) (ReplayFast.packedGroup 6 0x39404f80250206030c1409017078201fc064813301ba036c01e811d02ae20cc1288459004206cc021803905522a8421a80e90b0500860ab84591066095413081b90bc6064c02f84170a5a008201ec0c900fe02240818087011a06cc04481030c5e06b42a28d0f050e067c23082bb03d60c9401e4087804a0224081808d0366021a046c07f004a014c021803306460c32043c101012618d42a28a1902aa378a041ce451ee206947b5407d8a2a48aa03ac1011b5101c62f2806f9c7606a4721405780ae3ec41298e4e80af015c0d281b51f5d01ae13180590516021c13689c480d306a40c78fc280cf3d7471f819d1ec901760c6802e80b7016c08082808087010c0b5405b8e4e038a02cc18704b603d40bf8fb080af028c725405380a60822028cea90b8100160028051052500ce00280330322063c0d490608073153c2c44019800a3f3c78b8edb214242fc81f8513010a07dc01c801880a7014c0c781a92109015600281be80a741ec0d0907480a301440c781b51cb9014672d81a520a9013e0c79060809701fc07f40498092001413440498096090c012804b0092091c125404b9b5204040044049809239dc85a910b000a428c7db8237024218ec11a40499cee05fc295823d004a428a00fc0050a8604fc227837706ea007c06f82330775010e02181a103523d6a021cf69031e3d8201ecf45031e3d1a01bc1e103d206d40d2909c806700140be9066804f046417c402183de001452e89ed0876008409a89aa8043001402a843b012a063c0d08ed2802b31247178014802f01a42134015989200f4145400f8376261a005cc1b0cfe3062004c00b0012001400780c3074a0052007c009000a003c7878f15036a38ca007c00b000a0122005c005023600241a08005023600240618f1b03523c3a004c00f000a00240a1806b0042002c00b815f010a10cc1f290f1035242ba00bc0c9001d002600783a5001e00840058005028e002484a83a90a261b4c13a4009800a051c0078009004e0354010818f00de005c14140278042002c0c080ad0012146428a820f1a6206245b14021801606040568009000a41940fb80270042146428a90bd041e04b486f4021804e0014832909f0012003c00580d5028a00cc01090bc8067009c1d2800e804f002c002909f000a060405681670b5a1dcc28890da8043079c708400f815a003c002811b02b6033c010809d0282454a010c005023636a40ad400f800a046c0ad8519001e00cc318802106a9003e002811b2216056a005c00500161e64005800f0352009c8fa9042804f002c00781b5074a0a2200bc4f103ae00da007c00b23ea40d2005c009000a050c0ad8147001e002c81a87090a3606b402b90031642010415b816100a1002e007800502b6050c004818f20721c2428d81ad00ae151c5908041008613d43f4839f00aa002a007c00502b6050c004909f207a1c2428d81ad00ae01bc2a38b210082010c12b84f50fd20e7c005c3fd05910026002801700a6012c00780c9009e002403380150016016484f903d1ff206b409c87890de2079c14080ef004e0b2202cc0050096003c064804f002a002c0288017028e14ac02c9095029e0e147fc821b20110166002804b001e03240278015001601440048067002e051c0c783a9206a3fe40d681390f12400c0eb80aa802b3c3c789818f1e29002e002800f0192013c0288015010a002a028ced91da2063c76a4015801e002400b802b0a8a479a005c005001e03240278147002e002c25984ab0a26143485e90951daa43341c285b10582076c07b400b800a003c064804f028e07dc02d804b002e002c00a90951daa0e141e181890b620b040ed86aa802b063c1d486d31da1002e002800f0192013c0a381f7217a002c06880508017001400780c9009e42f476c814703ee016c0048067002e405c088840304ce03ec0c583b10db6437c35485b10582005404d4009800a003c064804f028e012c00b800b213e3b6478a8fcd217a00e4042805d001240f40fb851300330064084829a8033054c33486b3015d002600280c91db2021401c807b1ff2015c03781e7008605447b68009023e1a9c3668535012e05941c480e68017001400780c9009e051c025801700323c3c7688fb3212a02141d48059206a01a47fc81ad0f12015c80181f50056010c0a8800b01a63d7a02cc3a900ba07dc30480b3021a1ad4395829e8033001400780c9009e051c0258017031e3c4c76a8fc1010a00e41c2805900323d9c0218057207207dc1e181890b620b0404d88490d4d015e03487068033003c064804f031e3b541c2803900963c4c00b8005028e14ac08f814b0032053c7fc863720120d140e4401981a60214002800f0192013c0a3804b002e054c0fb800900161a9c0c4809b0031003e00b800502b6003c6d44053800a03b408580050192056c6d48016809f001400b804b019e003c8dd404b802e0014061804982b6003c03840198b620b0200bc0050286046c0358198801f0064002800f0092012c31880168097001402540498a320a44320835d074a01fc14880490065012e1d2814c80932d748a54019800a18a400bd10b0041004633f8af2801f001404e8da8801b00445754005804a003c0e2800d0112001400b8019051e0aac06682010646150c09482a30c6e0ecc00e4019801a00142d58017001e)) (q (ReplayFast.packedGroup 6 0x170c31c81790c6642840bb90bf0b8e002c81f806307ce00ec0a281af209225e402d806500310036000810300960ab403f800c8017005c0b98ff9005613b40a24007804a000431d80e3000e06840ca85050c7205e4270852f0eea1dcc8ab85ad001e05d40b98ff900163d72007c0010c760094319817701c604040084007800218ec31c802502f2138407186330202001c0d481770a0614bc3ba877322ae16b400790370023011c08b802e801f05cc7fc8f65001702440a2400781c642740c8850309c214bc3ba877322ae16b40038017018640c42568f0c800f01040228ecf240a3ffa001c0010c72000c1d68029023a009431d81010206001c00591c500f1002e005846100dd002e03d81b508c2065a003c003000a000431c83ad005204741ec80250c6618ec080810308c2010c79691cf0062006a001c10100060224098801c800b0094000863b02023f7402d400380060094000863b01c5000e04480010c7600940808117005e0074087801a80030094080800f1b5218bc31a800b0112040c000807f022a008c087918300060a040ac81dd006e00f400880070a7e029c002817b0cba09841348acf061a01f401c866f0105004600781011b5200040018281007a0702001c00f000204046d480890a8a000c01e8a3e8007002c0078101202e032406e80db027e0dd404c4001801e00040808da90c5e18d40058089020601fc001813f073e113c1ba84f3002a004408e873f049a017c29e851502560072008c04b0022007c0454015851602942ed401184620122001c0c9000304040078da90c6a022408181dd00fe00f400a802901fe290432e809f00420004001801080030b0c0004021801e04046d4863503ba022401e80291482197413484f3001601fc08180ff0c5e04fc067844f017a1cfc094802d003900560ac80570242047c2f28e3d031e38ea008c00b0142003c01e807f0c6a077406b8089020600a406c8a4108b219741ca8268801f0404007810300aa016c02c80e3239e098c08f812100e201fc5ae89770099003e08091c500a600440818101238a003c017805b010201fc8c18043016a0224074895080230c8c019400f820247140818053023e010c007807f16b9003e080800b00a6047c02180c30206012c08e810701120324936813f00660dd41918a3b007e043c00a80f30039002e0128021001601fc007400b8042009c080800b239e0044026401b884a29ea007c027001e002c0808103051a148c00d826316ba048408f8070809b0154035402182020082013c727001500866d4800a8023002c08091c4801f04040058075238a009402c400b8112004401280270c5e002c02b804d00ba019c7de800f0a8a06b41458f9104d62e52007c00f0022002c0338faf02c6009c31a8fbb004a013402e808900d200841d982a51f6d01a63178fbd0c6a3eec0448007148219747db85b1024a3ee43378bd080cf009c01280110016013402e800f0c5e18d4044810300ce063c7e48fcb0292001c520865d1f8a16c40928fc70cde2f6c08c8bc680cf040c0438fbe80bb0c8c7ce8f9b031e3e62007c011004a002c026802700ae18bc0448101020601fc007805d00d20a5c191828b175e2e9408c8f9880bb01fc5e08bd3131e04640748f28809b3eac7d4818f1f4d003e080808900fe18bc31a810300d9002e013862f0c6a009400880890202040c02e807f0016013401e807b00d20a2c007806700db03fc0148b5d24da06cc2a28d6b022601ca033c2e100ce01b408f83231e8901b681784df04de2eba034c101007a040c7fc81ad02da095421883a30091013631786350206043403480b500520be44b0894f021e19fc4b1400b8202013402e80270c5e18d4008810300da043c09d8137001604642fd8c0a80db066c08c80b4809b040c086804d034602d201ec03d02b1013602e80270c5e18d4008813b026e040408180b502320132034c067080a41d408f8f5a80cf41fc08f8f6280bb01fc013862f0c6a0044044810300ce00fc05a8951027603a409b805d1481019e04481011475017605a8951146a0f4c233835b02320832026c19b14be043c33f8a60805f013401740278066009403f805301120404081805d064628ec013813514690176029803300fe01741918a3b02c602d451a81192125017601383231795009e4ab80b5146e009c52a404d80d201747d740499ea63d3c0c78f5080732dd413c8be28053040c08e83ad01fd008627983db0a8e02e40c24011811204040818025022a099c010815901c618d431781dd006e171c0148039009a019c09182411cfa39c428783e724ee1e3c91d86050cde096426683b30092004432e8bd8809b00a4012802101c618d40ee81590112013426683b300921974002c00506462902026c1030202022408a810f0042009407186350c5e00a401c803703ba0564072809f00fe001419180bf000e0c2c2df8a41009a033c4bc8255159e0c342eb80830cde2dd2026c5590006045403684b7063202dc06e804c8073008c01c408782c60762014c1010046040c014803980fe460a014c0250042038c29e8543037a151431a81dd02b2040408a80e5013e02240818039010e02345a98029076502362c380490306197414c8be6810f038c2a28635021e022405c801c807b0c8c00240398c5e18d412a8779034e08b2010c101022a) (q (ReplayFast.packedGroup 2 0x18e40bc8103000a0f9c05a40058016000431d802501c60034021800f005e034c0038633212e42e403b850f00c2030c0648f111da60ea4042803506a21ca433481510009003e0008101022d00160018001004a18ec07185c30202004c00281af185a00bc15080c48017000431d802501c6003402180070006) (ReplayFast.packedGroup 1 0x90002009431d81010006014401280010c76001c0028191009e419a002c025000218ec071800d0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34176 : (runProg 6 (evenMask 217) (s34176,get4 s34176 0) p34176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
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
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h44 h56 h64 h72 h79 h80 h88 h98 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4220 u15 15) u79 79),(R Z7523 u98 98),(R u1 Z3 1)⟩,⟨Z1167,(R (R Z5229 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z2188 u98 98),Z5796,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3018,Z6622,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z179 72),Z4416,Z7697,(R u72 Z179 72)⟩,⟨Z1404,(R (R (R Z5303 u15 15) u56 56) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2364 109),Z6040,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3274 64),Z6850,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4618,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5414 u20 20) u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,Z7089,Z3572,Z3572⟩⟩,⟨⟨Z936,Z5121,Z936,Z936⟩,⟨Z1931,(R Z5621 u56 56),Z1931,Z1931⟩,⟨Z2781,(R Z6462 u88 88),Z2781,Z2781⟩,⟨Z3813,Z7307,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4247 u15 15) u79 79),(R Z7549 u44 44),(R u65 Z29 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z5248 u15 15) u79 79) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2239,(R Z5848 u56 56),Z2239,Z2239⟩,⟨Z3042,Z6674,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z286 72),Z4472,(R Z7742 u98 98),(R u72 Z286 72)⟩,⟨(R u124 Z1443 124),(R Z5329 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u80 Z2470 80),Z6094,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3353,Z6872,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z573 12),Z4675,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1606,(R (R Z5465 u100 100) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z7174,Z3635,Z3635⟩⟩,⟨⟨Z988,Z5158,Z988,Z988⟩,⟨Z1974,(R Z5671 u100 100),Z1974,Z1974⟩,⟨Z2828,Z6502,Z2828,Z2828⟩,⟨Z3861,(R Z7338 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4306 u20 20),Z7607,(R u65 Z62 65)⟩,⟨Z1323,(R (R Z5266 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6757 u44 44),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4524 u103 103),Z7771,(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),(R Z5354 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z6956,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z708 80),Z4730,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1735,(R Z5522 u100 100),Z1735,Z1735⟩,⟨Z2667,(R Z6374 u44 44),Z2667,Z2667⟩,⟨Z3696,(R Z7220 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z5194 u15 15) u20 20) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5719,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6544 u44 44) u98 98),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨(R (R Z4123 u15 15) u79 79),(R Z7363 u44 44),(R (R Z4123 u15 15) u79 79),(R (R Z4123 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4350,(R Z7654 u88 88),(R u1 Z103 1)⟩,⟨Z1357,(R (R Z5284 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u45 Z2332 45),Z6000,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3202,(R (R Z6822 u44 44) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z459,(R (R Z4558 u100 100) u103 103),(R Z7800 u44 44),Z459⟩,⟨(R u29 Z1503 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6194 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7016 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5071 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1821,(R Z5560 u103 103),Z1821,Z1821⟩,⟨(R Z2757 u56 56),Z6426,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3756,(R Z7251 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z1119,(R (R Z5211 u15 15) u79 79),Z1119,Z1119⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨(R u124 Z2975 124),Z6580,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4188,Z7499,Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4227 u15 15) u79 79),(R Z7532 u44 44),(R u1 Z11 1)⟩,⟨Z1193,(R (R Z5234 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z2212 u44 44),(R Z5803 u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3025,(R Z6636 u44 44),Z3025,Z3025⟩⟩,⟨⟨(R u65 Z227 65),Z4428,Z7706,(R u65 Z227 65)⟩,⟨Z1409,(R (R (R Z5309 u15 15) u56 56) u79 79),Z1409,Z1409⟩,⟨(R u45 Z2384 45),Z6058,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,(R Z6856 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z515 12),(R Z4627 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1555 29),Z5422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),Z6252,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3585,(R Z7107 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R Z960 u20 20),Z5133,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1942,Z5637,Z1942,Z1942⟩,⟨Z2785,(R Z6472 u88 88),Z2785,Z2785⟩,⟨Z3821,Z7311,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4252 u15 15) u79 79),(R Z7567 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 Z2271 124),Z5862,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3080 124),Z6682,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z292,(R Z4483 u103 103),(R Z7746 u98 98),Z292⟩,⟨Z1450,(R Z5333 u20 20),Z1450,Z1450⟩,⟨(R Z2482 u128 128),Z6114,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3373,(R Z6907 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4694 u56 56),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u80 Z1644 80),Z5474,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2626,Z6280,Z2626,Z2626⟩,⟨Z3644,(R Z7178 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z1023,(R Z5166 u103 103),Z1023,Z1023⟩,⟨Z1984,(R Z5681 u103 103),Z1984,Z1984⟩,⟨(R Z2836 u103 103),Z6510,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3874,Z7344,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4313,Z7625,(R u65 Z67 65)⟩,⟨Z1330,(R (R (R Z5270 u15 15) u79 79) u100 100),Z1330,Z1330⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z6768,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4531,(R Z7776 u44 44),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5358 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6150,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R (R Z6975 u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5058 u15 15) u79 79),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1770,(R Z5532 u100 100),Z1770,Z1770⟩,⟨Z2681,Z6394,Z2681,Z2681⟩,⟨Z3712,(R (R Z7231 u44 44) u88 88),Z3712,Z3712⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2071 72),(R Z5725 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2921 113),(R Z6552 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4146,Z7367,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4367,(R Z7662 u88 88),(R u65 Z117 65)⟩,⟨Z1368,(R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2336 45),Z6008,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),(R Z6832 u44 44),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4584 u100 100),Z7806,(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),(R (R Z5381 u20 20) u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,Z7039,Z3531,Z3531⟩⟩,⟨⟨Z921,(R Z5079 u20 20),Z921,Z921⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨Z2764,Z6436,Z2764,Z2764⟩,⟨Z3763,Z7259,Z3763,Z3763⟩⟩,⟨⟨Z1140,(R (R Z5216 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z2157 u44 44),(R Z5749 u56 56),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2983 124),Z6588,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨(R (R Z4196 u15 15) u79 79),(R Z7504 u88 88),(R (R Z4196 u15 15) u79 79),(R (R Z4196 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4232 u15 15) u79 79),Z7537,(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5239 u15 15) u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R u124 Z3030 124),Z6654,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z256,(R Z4454 u56 56),Z7725,Z256⟩,⟨Z1413,(R Z5318 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2396 45),Z6068,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3321,Z6860,Z3321,Z3321⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4648 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z5436,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6260,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R Z7131 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z969,Z5146,Z969,Z969⟩,⟨Z1948,(R Z5648 u56 56),Z1948,Z1948⟩,⟨Z2807,(R Z6480 u88 88),Z2807,Z2807⟩,⟨Z3843,(R Z7322 u98 98),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4272 u20 20),(R Z7588 u98 98),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),Z5899,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3087 124),Z6694,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z4498 u56 56),(R (R Z7751 u44 44) u98 98),(R (R Z322 u8 8) u15 15)⟩,⟨(R Z1460 u76 76),(R Z5339 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2494 49),(R Z6124 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4706,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5484 u56 56) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6354 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3672,Z7182,Z3672,Z3672⟩⟩,⟨⟨Z1030,(R Z5174 u56 56),Z1030,Z1030⟩,⟨Z1996,Z5688,Z1996,Z1996⟩,⟨Z2867,Z6518,Z2867,Z2867⟩,⟨Z3879,(R Z7354 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4322,(R Z7639 u88 88),(R u1 Z89 1)⟩,⟨Z1347,(R (R (R Z5275 u15 15) u79 79) u100 100),Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R Z5984 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6772 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z406,(R Z4539 u56 56),(R Z7780 u44 44),Z406⟩,⟨(R u93 Z1495 93),(R Z5367 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6162,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R (R Z6994 u44 44) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5062 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,Z5541,Z1791,Z1791⟩,⟨(R u113 Z2714 113),(R Z6410 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,Z7239,Z3718,Z3718⟩⟩,⟨⟨Z1091,(R (R (R Z5202 u15 15) u20 20) u79 79),Z1091,Z1091⟩,⟨Z2083,(R Z5731 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z6560 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4160 u103 103),(R Z7377 u44 44),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4384 u100 100),(R (R Z7671 u44 44) u88 88),(R u65 Z127 65)⟩,⟨Z1381,(R (R Z5293 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u109 Z2356 109),Z6016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R Z6840 u98 98),Z3237,Z3237⟩⟩,⟨⟨Z492,(R Z4592 u103 103),(R Z7819 u44 44),Z492⟩,⟨(R u93 Z1527 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6210,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,(R Z7056 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z925,Z5093,Z925,Z925⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨Z2772,Z6444,Z2772,Z2772⟩,⟨Z3774,Z7268,Z3774,Z3774⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5221 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2162 u44 44),(R Z5756 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z2987 124),Z6596,(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨(R (R Z4206 u15 15) u79 79),(R Z7509 u88 88),(R (R Z4206 u15 15) u79 79),(R (R Z4206 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4238 u15 15) u56 56) u79 79),Z7542,(R u65 Z25 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z5243 u15 15) u56 56) u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨(R u124 Z3034 124),Z6662,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4467,(R Z7736 u98 98),(R Z269 u8 8)⟩,⟨(R u12 Z1425 12),(R (R Z5323 u20 20) u56 56),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6078,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3337,(R Z6865 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4660 u56 56),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1590 93),(R Z5460 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),Z6264,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7147,Z3619,Z3619⟩⟩,⟨⟨Z980,(R Z5150 u100 100),Z980,Z980⟩,⟨Z1970,Z5662,Z1970,Z1970⟩,⟨Z2817,(R Z6494 u98 98),Z2817,Z2817⟩,⟨Z3854,(R (R Z7333 u88 88) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4284 u20 20) u103 103),(R Z7598 u44 44),(R u1 Z42 1)⟩,⟨Z1311,(R (R Z5261 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u45 Z2308 45),Z5954,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3094 124),(R Z6752 u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4507,(R Z7757 u98 98),(R u72 Z332 72)⟩,⟨(R u29 Z1483 29),(R Z5345 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2502 49),(R Z6132 u98 98),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3432,Z6950,Z3432,Z3432⟩⟩,⟨⟨(R Z693 u16 16),(R Z4716 u56 56),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5505 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2659 124),Z6368,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3682,Z7206,Z3682,Z3682⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5188 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2031,(R Z5708 u100 100),Z2031,Z2031⟩,⟨(R Z2887 u128 128),(R Z6536 u98 98),(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨Z3885,(R Z7358 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4332 u100 100),(R (R (R Z7645 u44 44) u88 88) u98 98),(R u1 Z99 1)⟩,⟨Z1353,(R (R Z5279 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R Z5992 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6811 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z4551,Z7789,(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R Z5372 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z6178,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z7009 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5066 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5547 u56 56) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2734,Z6418,Z2734,Z2734⟩,⟨Z3735,Z7245,Z3735,Z3735⟩⟩,⟨⟨Z1108,(R (R (R Z5207 u15 15) u20 20) u79 79),Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z5736,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2967 u60 60),Z6572,(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨(R Z4176 u56 56),Z7492,(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨Z139,(R Z4392 u103 103),(R (R Z7690 u44 44) u98 98),Z139⟩,⟨Z1394,(R (R Z5298 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2360 109),Z6024,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3261 u128 128),(R Z6845 u98 98),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z504,Z4603,Z7844,Z504⟩,⟨(R u93 Z1531 93),(R (R Z5408 u20 20) u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,(R Z7085 u98 98),Z3564,Z3564⟩⟩,⟨⟨Z931,(R Z5107 u103 103),Z931,Z931⟩,⟨(R u109 Z1917 109),(R (R Z5609 u100 100) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,(R (R Z6456 u88 88) u98 98),Z2776,Z2776⟩,⟨Z3797,(R Z7274 u44 44),Z3797,Z3797⟩⟩,⟨⟨Z1155,(R (R (R Z5225 u15 15) u79 79) u100 100),Z1155,Z1155⟩,⟨(R Z2184 u98 98),(R (R Z5767 u100 100) u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2991,Z6608,Z2991,Z2991⟩,⟨(R (R (R Z4214 u15 15) u79 79) u100 100),(R Z7515 u44 44),(R (R (R Z4214 u15 15) u79 79) u100 100),(R (R (R Z4214 u15 15) u79 79) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R Z7524 u44 44) u98 98),(R u1 Z5 1)⟩,⟨Z1170,(R (R Z5230 u15 15) u79 79),Z1170,Z1170⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R Z3020 u60 60),(R Z6630 u44 44),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4422,(R Z7698 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1406,(R (R Z5305 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2365 109),Z6046,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3280 64),Z6851,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z510,Z4619,Z510,Z510⟩,⟨(R u93 Z1536 93),(R Z5417 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2577 49),Z6244,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3574,Z7092,Z3574,Z3574⟩⟩,⟨⟨(R Z957 u20 20),Z5122,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1936,(R Z5626 u103 103),Z1936,Z1936⟩,⟨Z2782,(R (R Z6466 u44 44) u88 88),Z2782,Z2782⟩,⟨Z3816,(R Z7308 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4248 u15 15) u79 79),(R Z7550 u44 44),(R u65 Z30 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z5249 u15 15) u79 79),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2240,(R Z5849 u56 56),Z2240,Z2240⟩,⟨Z3043,Z6678,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z287 72),(R Z4474 u100 100),(R Z7743 u98 98),(R u72 Z287 72)⟩,⟨Z1444,(R (R Z5330 u20 20) u100 100),Z1444,Z1444⟩,⟨(R u80 Z2474 80),Z6102,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z579 12),Z4676,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u64 Z1624 64),(R Z5468 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2615 113),Z6274,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z7175,Z3639,Z3639⟩⟩,⟨⟨Z1017,Z5160,Z1017,Z1017⟩,⟨(R Z1975 u98 98),Z5673,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2831,Z6504,Z2831,Z2831⟩,⟨Z3866,(R Z7339 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4308 u20 20),(R Z7612 u44 44),(R u65 Z63 65)⟩,⟨Z1327,(R (R Z5267 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3102 124),Z6758,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4527,Z7772,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R Z6142 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R Z6971 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z709 80),Z4731,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1736,(R Z5524 u103 103),Z1736,Z1736⟩,⟨(R u124 Z2669 124),Z6378,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3707,(R Z7227 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z1042,(R (R (R Z5195 u15 15) u20 20) u79 79),Z1042,Z1042⟩,⟨(R (R Z2054 u8 8) u56 56),Z5720,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6546 u98 98),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨(R (R Z4124 u15 15) u79 79),Z7364,(R (R Z4124 u15 15) u79 79),(R (R Z4124 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u56 56),(R Z7655 u88 88),(R u1 Z104 1)⟩,⟨Z1358,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1358,Z1358⟩,⟨(R u45 Z2333 45),(R Z6002 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),(R Z6829 u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4560 u100 100) u103 103),(R Z7801 u44 44),(R u12 Z460 12)⟩,⟨(R u29 Z1504 29),(R (R Z5377 u20 20) u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z6196 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7017 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5072 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,(R (R Z5562 u56 56) u103 103),Z1822,Z1822⟩,⟨(R Z2760 u56 56),Z6428,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3758,(R Z7255 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z1120,(R (R Z5213 u15 15) u79 79),Z1120,Z1120⟩,⟨Z2145,Z5742,Z2145,Z2145⟩,⟨(R u124 Z2976 124),Z6582,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨(R (R (R Z4190 u15 15) u20 20) u79 79),(R Z7501 u88 88),(R (R (R Z4190 u15 15) u20 20) u79 79),(R (R (R Z4190 u15 15) u20 20) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4228 u15 15) u79 79),Z7533,(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),(R (R Z5235 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2214 u44 44),Z5805,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3026 124),(R Z6638 u44 44),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z244,(R Z4432 u100 100),Z7707,Z244⟩,⟨Z1410,(R (R Z5312 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R Z6062 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z516 12),(R Z4632 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),(R Z5423 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R Z6254 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z7111 u44 44) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z962,Z5139,Z962,Z962⟩,⟨Z1943,(R Z5639 u56 56),Z1943,Z1943⟩,⟨Z2786,(R Z6474 u88 88),Z2786,Z2786⟩,⟨Z3823,Z7312,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4254 u20 20),(R (R Z7571 u44 44) u88 88),Z35⟩,⟨(R u93 Z1286 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2274 124),(R Z5871 u56 56),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z6683,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z298,Z4487,(R (R Z7748 u44 44) u98 98),Z298⟩,⟨(R u124 Z1452 124),(R Z5335 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4696 u56 56),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5477 u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2628,Z6284,Z2628,Z2628⟩,⟨Z3645,Z7179,Z3645,Z3645⟩⟩,⟨⟨Z1024,(R (R Z5168 u56 56) u103 103),Z1024,Z1024⟩,⟨Z1987,(R Z5682 u103 103),Z1987,Z1987⟩,⟨(R Z2837 u103 103),Z6512,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3875,Z7345,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R Z7635 u88 88),(R u65 Z69 65)⟩,⟨Z1335,(R (R (R Z5271 u15 15) u79 79) u100 100),Z1335,Z1335⟩,⟨(R u109 Z2320 109),Z5978,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6769 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4532,(R Z7777 u44 44),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R Z6979 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5059 u15 15) u79 79),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u49 Z2682 49),(R Z6402 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3713,(R Z7232 u88 88),Z3713,Z3713⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5199 u15 15) u20 20) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2072 72),(R Z5726 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2927 113),(R Z6554 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4148,Z7368,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R (R Z7667 u44 44) u88 88),(R u65 Z118 65)⟩,⟨Z1369,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2337 45),Z6010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6833,Z3209,Z3209⟩⟩,⟨⟨(R u12 Z475 12),(R Z4587 u100 100),Z7808,(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),(R (R Z5386 u20 20) u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6204,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,Z7045,Z3536,Z3536⟩⟩,⟨⟨Z922,(R Z5081 u20 20),Z922,Z922⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨Z2768,Z6438,Z2768,Z2768⟩,⟨Z3764,Z7261,Z3764,Z3764⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5217 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2158 u44 44),Z5752,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2984 124),Z6590,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨(R (R Z4202 u15 15) u79 79),(R (R Z7505 u44 44) u88 88),(R (R Z4202 u15 15) u79 79),(R (R Z4202 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4234 u15 15) u79 79),(R Z7539 u44 44),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),(R (R Z5240 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2225,Z5816,Z2225,Z2225⟩,⟨(R u124 Z3031 124),Z6656,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z266,(R Z4456 u56 56),(R Z7733 u98 98),Z266⟩,⟨Z1414,(R (R Z5319 u20 20) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2409 109),Z6070,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,Z6861,Z3325,Z3325⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4651,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),(R Z5439 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),Z6261,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,(R Z7138 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z971,Z5147,Z971,Z971⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R Z2809 u56 56),(R Z6482 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3847,(R Z7325 u44 44),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4273 u20 20) u100 100),(R Z7589 u98 98),(R u1 Z39 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),(R Z5915 u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3088 124),(R Z6741 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4499 u56 56),(R (R Z7752 u44 44) u98 98),(R Z323 u8 8)⟩,⟨(R u29 Z1472 29),(R Z5340 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2495 49),Z6126,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4707,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5490 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6358,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3674,Z7202,Z3674,Z3674⟩⟩,⟨⟨Z1031,Z5176,Z1031,Z1031⟩,⟨Z1998,Z5691,Z1998,Z1998⟩,⟨Z2869,Z6520,Z2869,Z2869⟩,⟨Z3880,(R (R Z7355 u44 44) u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4326,(R Z7641 u88 88),(R u1 Z90 1)⟩,⟨Z1348,(R (R (R Z5276 u15 15) u79 79) u100 100),Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z5986,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6773,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4540 u56 56),Z7782,(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R Z5368 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6164,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R Z6995 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5063 u15 15) u79 79) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,(R Z5542 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R Z6412 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,Z7240,Z3719,Z3719⟩⟩,⟨⟨Z1095,(R (R (R Z5203 u15 15) u20 20) u79 79),Z1095,Z1095⟩,⟨(R u45 Z2084 45),Z5732,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z6562 u98 98),Z2942,Z2942⟩,⟨Z4162,Z7390,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4386,(R Z7680 u88 88),(R u65 Z128 65)⟩,⟨Z1383,(R (R (R Z5294 u15 15) u56 56) u79 79),Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z6018,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3258 u128 128),(R (R Z6841 u44 44) u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z495,Z4595,(R Z7821 u44 44),Z495⟩,⟨(R u93 Z1528 93),(R Z5401 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3550,Z7064,Z3550,Z3550⟩⟩,⟨⟨Z926,(R Z5098 u56 56),Z926,Z926⟩,⟨(R u45 Z1873 45),(R Z5604 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,(R Z6450 u88 88),Z2773,Z2773⟩,⟨Z3793,Z7269,Z3793,Z3793⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5222 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,(R (R Z5757 u56 56) u100 100),Z2166,Z2166⟩,⟨(R u124 Z2988 124),(R Z6602 u44 44),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨(R (R Z4210 u15 15) u79 79),(R Z7512 u98 98),(R (R Z4210 u15 15) u79 79),(R (R Z4210 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4239 u15 15) u56 56) u79 79),Z7543,(R u65 Z26 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5245 u15 15) u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2236,Z5842,Z2236,Z2236⟩,⟨(R u124 Z3035 124),Z6664,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4468,(R Z7738 u98 98),(R Z270 u8 8)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5326 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2435,Z6082,Z2435,Z2435⟩,⟨Z3339,(R Z6866 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z564 u79 79),Z4671,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1592 93),Z5462,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),(R Z6266 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7152 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z984,(R Z5152 u100 100),Z984,Z984⟩,⟨(R Z1971 u98 98),(R (R Z5664 u100 100) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2818,(R Z6496 u98 98),Z2818,Z2818⟩,⟨Z3855,(R Z7334 u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4294 u20 20),Z7599,(R u1 Z43 1)⟩,⟨Z1316,(R (R Z5262 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3098 124),(R Z6754 u98 98),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4516 u100 100),(R Z7761 u98 98),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5346 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),Z6134,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3433,Z6951,Z3433,Z3433⟩⟩,⟨⟨(R Z694 u16 16),(R Z4718 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨Z2661,Z6369,Z2661,Z2661⟩,⟨Z3689,Z7207,Z3689,Z3689⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5189 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2032,(R (R Z5709 u100 100) u103 103),Z2032,Z2032⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6538 u98 98),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z3889,(R Z7359 u98 98),Z3889,Z3889⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R (R Z7646 u88 88) u98 98),(R u1 Z100 1)⟩,⟨Z1354,(R (R Z5280 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨Z3158,(R (R Z6819 u88 88) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z446 65),Z4552,(R Z7797 u44 44),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z5373 u20 20) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7010,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5067 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5550 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2742,Z6420,Z2742,Z2742⟩,⟨Z3737,(R Z7248 u98 98),Z3737,Z3737⟩⟩,⟨⟨Z1111,(R (R Z5208 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z5737,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2968 u60 60),(R Z6574 u44 44),(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z4182,Z7493,Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z141,Z4402,(R Z7691 u98 98),Z141⟩,⟨Z1395,(R (R (R Z5299 u15 15) u56 56) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2361 109),Z6030,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,(R Z6846 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z506 u76 76),(R Z4606 u56 56),Z7846,(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5410 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),Z6220,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z7086,Z3566,Z3566⟩⟩,⟨⟨Z932,(R Z5111 u56 56),Z932,Z932⟩,⟨(R Z1920 u103 103),(R Z5610 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z6457 u88 88),Z2777,Z2777⟩,⟨Z3799,(R Z7275 u44 44),Z3799,Z3799⟩⟩,⟨⟨Z1158,(R (R Z5226 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2185,(R Z5768 u100 100),Z2185,Z2185⟩,⟨Z2997,Z6610,Z2997,Z2997⟩,⟨(R (R (R Z4216 u15 15) u79 79) u100 100),Z7516,(R (R (R Z4216 u15 15) u79 79) u100 100),(R (R (R Z4216 u15 15) u79 79) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z7525 u98 98),(R u1 Z6 1)⟩,⟨Z1187,(R (R (R Z5231 u15 15) u56 56) u79 79),Z1187,Z1187⟩,⟨Z2209,(R Z5798 u56 56),Z2209,Z2209⟩,⟨(R Z3021 u60 60),(R Z6632 u44 44),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4423,Z7699,(R u1 Z195 1)⟩,⟨Z1407,(R (R Z5306 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2382,Z6050,Z2382,Z2382⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6853,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4620,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R Z6246 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3579,Z7093,Z3579,Z3579⟩⟩,⟨⟨(R Z958 u20 20),Z5126,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1937,Z5632,Z1937,Z1937⟩,⟨Z2783,(R (R Z6468 u44 44) u88 88),Z2783,Z2783⟩,⟨Z3817,Z7309,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4250 u15 15) u79 79),Z7555,(R u65 Z31 65)⟩,⟨Z1254,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1254,Z1254⟩,⟨Z2241,(R Z5858 u56 56),Z2241,Z2241⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z288 72),(R Z4475 u100 100),(R Z7744 u98 98),(R u72 Z288 72)⟩,⟨(R u124 Z1446 124),(R Z5331 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u80 Z2476 80),Z6106,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4679 u56 56),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1627 u16 16),(R (R Z5469 u56 56) u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2616 113),Z6276,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,(R Z7176 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1018,(R Z5161 u56 56),Z1018,Z1018⟩,⟨(R Z1976 u98 98),Z5674,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2834 u103 103),(R Z6506 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3868,(R Z7341 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4310 u20 20),(R Z7614 u44 44),(R u65 Z64 65)⟩,⟨Z1328,(R (R (R Z5268 u15 15) u79 79) u100 100),Z1328,Z1328⟩,⟨(R u109 Z2317 109),Z5966,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6760,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4528,Z7773,(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),(R Z5356 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R Z6973 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z710 80),Z4732,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u124 Z2672 124),Z6382,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3708,(R (R Z7228 u88 88) u98 98),Z3708,Z3708⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5196 u15 15) u20 20) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5723,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2893,(R Z6548 u98 98),Z2893,Z2893⟩,⟨Z4136,Z7365,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4356 u56 56),(R (R Z7660 u44 44) u88 88),(R u65 Z115 65)⟩,⟨Z1359,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2334 45),(R Z6004 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u128 128),Z6830,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z466,(R Z4564 u100 100),Z7803,Z466⟩,⟨(R u29 Z1505 29),(R (R (R Z5378 u20 20) u56 56) u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6198,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3527,Z7029,Z3527,Z3527⟩⟩,⟨⟨Z908,(R Z5074 u20 20),Z908,Z908⟩,⟨Z1824,(R Z5573 u56 56),Z1824,Z1824⟩,⟨Z2762,Z6430,Z2762,Z2762⟩,⟨Z3759,Z7257,Z3759,Z3759⟩⟩,⟨⟨Z1127,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1127,Z1127⟩,⟨Z2154,Z5745,Z2154,Z2154⟩,⟨Z2978,Z6584,Z2978,Z2978⟩,⟨(R (R (R Z4192 u15 15) u20 20) u79 79),(R (R Z7502 u88 88) u98 98),(R (R (R Z4192 u15 15) u20 20) u79 79),(R (R (R Z4192 u15 15) u20 20) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4230 u15 15) u79 79),Z7534,(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R (R Z5236 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,Z5806,Z2219,Z2219⟩,⟨(R u124 Z3028 124),(R Z6640 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z247,Z4442,Z7709,Z247⟩,⟨Z1411,(R Z5313 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2393 45),(R Z6064 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4636 u56 56) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R Z5427 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z6256 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R Z7128 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z967,Z5141,Z967,Z967⟩,⟨Z1945,Z5645,Z1945,Z1945⟩,⟨Z2787,(R Z6476 u88 88),Z2787,Z2787⟩,⟨Z3830,Z7314,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u20 20),(R Z7576 u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5254 u15 15) u56 56) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2280 124),Z5879,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3082 124),Z6684,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z300,Z4490,(R (R Z7749 u44 44) u98 98),Z300⟩,⟨(R u124 Z1454 124),(R (R Z5336 u20 20) u56 56),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2491 49),Z6120,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3378,(R Z6910 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5479,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6288,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3649,Z7180,Z3649,Z3649⟩⟩,⟨⟨Z1025,Z5172,Z1025,Z1025⟩,⟨Z1990,(R Z5685 u103 103),Z1990,Z1990⟩,⟨(R Z2838 u103 103),Z6514,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3876,(R Z7346 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4316,(R (R Z7636 u44 44) u88 88),(R Z87 u98 98)⟩,⟨Z1343,(R (R (R Z5272 u15 15) u79 79) u100 100),Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z5980,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6770,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4534,(R Z7778 u44 44),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1493 93),(R Z5364 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6156,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z6987,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5060 u15 15) u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,(R Z5538 u56 56),Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R Z6404 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3715,(R Z7235 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z5200 u15 15) u20 20) u79 79) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2076 72),(R Z5727 u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2928 113),(R Z6556 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z4152 u100 100),(R Z7370 u44 44),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4380,(R (R Z7668 u44 44) u88 88),(R u65 Z125 65)⟩,⟨Z1370,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2338 45),Z6012,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z6834,Z3211,Z3211⟩⟩,⟨⟨Z478,(R Z4588 u100 100),Z7810,Z478⟩,⟨(R u29 Z1509 29),(R (R Z5391 u20 20) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z6206 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7054,Z3545,Z3545⟩⟩,⟨⟨Z923,(R Z5087 u20 20),Z923,Z923⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨Z2769,Z6440,Z2769,Z2769⟩,⟨Z3765,(R Z7265 u44 44),Z3765,Z3765⟩⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5218 u15 15) u56 56) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z5753 u100 100) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2985 124),Z6592,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨(R (R Z4203 u15 15) u79 79),(R Z7506 u88 88),(R (R Z4203 u15 15) u79 79),(R (R Z4203 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4235 u15 15) u79 79),Z7540,(R u65 Z23 65)⟩,⟨Z1200,(R (R Z5241 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2229,(R (R Z5824 u56 56) u103 103),Z2229,Z2229⟩,⟨(R u124 Z3032 124),Z6658,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z267,Z4462,(R (R Z7734 u44 44) u98 98),Z267⟩,⟨(R u12 Z1416 12),(R Z5320 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2411 109),Z6072,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,(R Z6863 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4655,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z5441,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6262,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R Z7145 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z972,(R Z5148 u100 100),Z972,Z972⟩,⟨Z1960,(R Z5659 u56 56),Z1960,Z1960⟩,⟨(R Z2810 u56 56),(R Z6486 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3848,Z7328,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4274 u20 20) u100 100),(R (R Z7590 u44 44) u98 98),(R u1 Z40 1)⟩,⟨Z1304,(R (R Z5259 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u45 Z2302 45),Z5935,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3092 124),Z6748,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R Z4500 u56 56),(R Z7754 u98 98),(R (R Z325 u8 8) u15 15)⟩,⟨(R u29 Z1473 29),(R Z5341 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),Z6128,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3385,(R Z6947 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4708,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5495 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6362 u98 98),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3675,(R Z7203 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1035,Z5177,Z1035,Z1035⟩,⟨Z2001,(R Z5694 u56 56),Z2001,Z2001⟩,⟨Z2872,Z6528,Z2872,Z2872⟩,⟨Z3881,(R Z7356 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4327,(R (R Z7643 u88 88) u98 98),(R u1 Z91 1)⟩,⟨Z1349,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z5988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6798,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4547,Z7784,(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z6170,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R Z7002 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5064 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5543 u100 100) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2720 113),Z6414,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3722,(R Z7241 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z1096,(R (R (R (R Z5204 u15 15) u20 20) u56 56) u79 79),Z1096,Z1096⟩,⟨(R u109 Z2110 109),Z5733,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z6564 u98 98),Z2946,Z2946⟩,⟨Z4164,Z7490,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4388,(R Z7688 u98 98),(R u65 Z129 65)⟩,⟨Z1388,(R (R Z5296 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u109 Z2358 109),Z6020,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3259 u128 128),(R Z6842 u98 98),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z502,Z4596,(R Z7825 u44 44),Z502⟩,⟨(R u93 Z1529 93),(R (R Z5404 u20 20) u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6214,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3551,Z7082,Z3551,Z3551⟩⟩,⟨⟨Z927,Z5104,Z927,Z927⟩,⟨(R u109 Z1905 109),Z5607,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z6452 u88 88),Z2774,Z2774⟩,⟨Z3794,(R Z7272 u44 44),Z3794,Z3794⟩⟩,⟨⟨Z1148,(R (R Z5223 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2178,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2178,Z2178⟩,⟨Z2989,(R Z6604 u44 44),Z2989,Z2989⟩,⟨(R (R Z4211 u15 15) u79 79),Z7513,(R (R Z4211 u15 15) u79 79),(R (R Z4211 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4240 u15 15) u56 56) u79 79),Z7544,(R u65 Z27 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5246 u15 15) u79 79),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨Z3037,Z6666,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z276 72),Z4470,(R Z7739 u98 98),(R u72 Z276 72)⟩,⟨Z1440,(R Z5327 u20 20),Z1440,Z1440⟩,⟨(R (R Z2457 u16 16) u44 44),Z6086,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3351,(R Z6867 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z567 12),Z4672,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5463,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R Z6268 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R Z7154 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z985,(R Z5155 u100 100),Z985,Z985⟩,⟨(R Z1972 u98 98),(R Z5667 u100 100),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2820,Z6498,Z2820,Z2820⟩,⟨Z3856,(R Z7335 u88 88),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4296 u20 20),(R Z7605 u44 44),(R u1 Z44 1)⟩,⟨Z1321,(R (R Z5263 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u109 Z2313 109),Z5958,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6755,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4519,(R Z7769 u44 44),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),(R Z5347 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3434,(R Z6952 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R Z695 u16 16),(R Z4719 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1733,(R Z5511 u100 100),Z1733,Z1733⟩,⟨(R u124 Z2663 124),Z6371,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3690,(R Z7208 u44 44),Z3690,Z3690⟩⟩,⟨⟨Z1039,Z5192,Z1039,Z1039⟩,⟨Z2035,(R Z5712 u100 100),Z2035,Z2035⟩,⟨(R Z2889 u88 88),(R Z6540 u98 98),(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z3892,(R Z7360 u98 98),Z3892,Z3892⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R Z7652 u88 88),(R u1 Z101 1)⟩,⟨Z1355,(R (R (R Z5281 u15 15) u56 56) u79 79),Z1355,Z1355⟩,⟨(R u45 Z2330 45),Z5996,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3169 64),(R Z6820 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4553 u100 100),(R Z7798 u44 44),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6184,Z2522,Z2522⟩,⟨Z3501,Z7011,Z3501,Z3501⟩⟩,⟨⟨Z883,(R (R Z5068 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1817 u103 103),(R Z5551 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,(R Z6422 u44 44),Z2754,Z2754⟩,⟨Z3738,(R Z7249 u98 98),Z3738,Z3738⟩⟩,⟨⟨Z1114,(R (R Z5209 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u109 Z2128 109),Z5738,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),(R Z6576 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4184,(R Z7494 u44 44),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4404,(R Z7692 u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1396,(R (R Z5301 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2362 109),Z6034,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3267 64),Z6848,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4608 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1533 93),(R Z5411 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z6222,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3569,Z7087,Z3569,Z3569⟩⟩,⟨⟨Z933,Z5116,Z933,Z933⟩,⟨Z1924,(R (R Z5613 u56 56) u100 100),Z1924,Z1924⟩,⟨Z2778,(R Z6458 u88 88),Z2778,Z2778⟩,⟨Z3800,Z7284,Z3800,Z3800⟩⟩,⟨⟨Z1160,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1160,Z1160⟩,⟨(R Z2186 u98 98),(R (R Z5785 u56 56) u100 100),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2999,Z6614,Z2999,Z2999⟩,⟨(R (R Z4218 u15 15) u79 79),Z7517,(R (R Z4218 u15 15) u79 79),(R (R Z4218 u15 15) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4226 u15 15) u79 79),Z7531,(R u1 Z8 1)⟩,⟨Z1192,(R (R Z5233 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z2211 u44 44),Z5801,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3023 u60 60),(R Z6634 u44 44),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4426,(R Z7705 u44 44),(R u65 Z226 65)⟩,⟨Z1408,(R (R (R Z5308 u15 15) u56 56) u79 79),Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R Z6054 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6854,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨Z512,(R Z4624 u103 103),Z512,Z512⟩,⟨(R u29 Z1554 29),(R Z5421 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R Z6248 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R Z7100 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R Z959 u20 20),Z5132,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1940,Z5633,Z1940,Z1940⟩,⟨Z2784,(R Z6470 u88 88),Z2784,Z2784⟩,⟨Z3818,(R Z7310 u98 98),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4251 u15 15) u79 79),Z7559,(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2269,(R Z5859 u56 56),Z2269,Z2269⟩,⟨Z3051,Z6681,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z289 72),(R Z4476 u100 100),(R Z7745 u98 98),(R u72 Z289 72)⟩,⟨(R u124 Z1448 124),(R (R Z5332 u20 20) u103 103),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u80 Z2479 80),Z6108,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4680 u56 56),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u80 Z1638 80),(R Z5473 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2617 113),Z6278,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,Z7177,Z3642,Z3642⟩⟩,⟨⟨Z1019,Z5163,Z1019,Z1019⟩,⟨Z1983,Z5675,Z1983,Z1983⟩,⟨Z2835,(R Z6508 u44 44),Z2835,Z2835⟩,⟨Z3873,(R Z7343 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4312 u20 20),(R Z7616 u44 44),(R u65 Z66 65)⟩,⟨Z1329,(R (R (R (R Z5269 u15 15) u79 79) u100 100) u103 103),Z1329,Z1329⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6762,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4530,Z7774,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),(R Z5357 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z6974 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z722,(R (R (R Z5057 u15 15) u20 20) u79 79),Z722,Z722⟩,⟨Z1765,Z5531,Z1765,Z1765⟩,⟨(R Z2677 u100 100),Z6386,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3710,(R Z7229 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5197 u15 15) u20 20) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2070,Z5724,Z2070,Z2070⟩,⟨(R u49 Z2895 49),(R Z6550 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4138,Z7366,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4364,(R Z7661 u88 88),(R u65 Z116 65)⟩,⟨Z1360,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2335 45),Z6006,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),Z6831,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4576 u56 56) u100 100),Z7805,(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),(R (R Z5380 u20 20) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,Z7037,Z3528,Z3528⟩⟩,⟨⟨Z920,(R Z5075 u20 20),Z920,Z920⟩,⟨Z1825,(R Z5582 u56 56),Z1825,Z1825⟩,⟨Z2763,Z6434,Z2763,Z2763⟩,⟨Z3760,(R Z7258 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z1138,(R (R Z5215 u15 15) u79 79),Z1138,Z1138⟩,⟨Z2156,(R Z5748 u56 56),Z2156,Z2156⟩,⟨Z2979,Z6586,Z2979,Z2979⟩,⟨(R (R Z4194 u15 15) u79 79),(R Z7503 u88 88),(R (R Z4194 u15 15) u79 79),(R (R Z4194 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4231 u15 15) u79 79),Z7536,(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R (R Z5238 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u124 Z3029 124),(R Z6648 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z255,Z4443,(R Z7714 u44 44),Z255⟩,⟨Z1412,(R (R Z5317 u20 20) u100 100),Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩,⟨⟨Z528,(R Z4644 u103 103),Z528,Z528⟩,⟨(R u29 Z1566 29),Z5434,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z6258,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,(R (R Z7130 u44 44) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z968,Z5142,Z968,Z968⟩,⟨Z1946,Z5646,Z1946,Z1946⟩,⟨Z2801,(R Z6478 u88 88),Z2801,Z2801⟩,⟨Z3842,(R Z7320 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4260 u20 20),(R Z7578 u98 98),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5886,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z3086 124),Z6690,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4491,(R (R Z7750 u44 44) u98 98),(R (R Z321 u8 8) u15 15)⟩,⟨(R u124 Z1457 124),(R Z5338 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2492 49),(R Z6122 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3380,Z6912,Z3380,Z3380⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4704,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6350,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3651,(R Z7181 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z1029,Z5173,Z1029,Z1029⟩,⟨Z1995,Z5687,Z1995,Z1995⟩,⟨(R Z2839 u103 103),Z6516,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3878,(R Z7353 u98 98),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,Z4318,(R Z7638 u88 88),Z88⟩,⟨Z1344,(R (R (R (R Z5273 u15 15) u56 56) u79 79) u100 100),Z1344,Z1344⟩,⟨(R u109 Z2322 109),(R Z5982 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6771,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4538 u56 56),(R Z7779 u44 44),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1494 93),(R Z5366 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6158,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z6992 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5061 u15 15) u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z6408,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R Z7238 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5201 u15 15) u20 20) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5728 u56 56) u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u113 Z2933 113),(R Z6558 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4156,Z7371,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4382 u100 100),(R (R Z7669 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z1380,(R (R Z5292 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u45 Z2339 45),Z6014,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),(R Z6839 u98 98),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z491,(R Z4590 u103 103),(R Z7818 u44 44),Z491⟩,⟨(R u29 Z1510 29),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),(R Z6208 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,Z7055,Z3546,Z3546⟩⟩,⟨⟨Z924,Z5091,Z924,Z924⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨Z2771,Z6442,Z2771,Z2771⟩,⟨Z3767,Z7266,Z3767,Z3767⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5220 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2160 u44 44),(R Z5754 u100 100),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z2986 124),Z6594,(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨(R (R Z4204 u15 15) u79 79),(R Z7507 u88 88),(R (R Z4204 u15 15) u79 79),(R (R Z4204 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4236 u15 15) u79 79),Z7541,(R u65 Z24 65)⟩,⟨Z1203,(R (R Z5242 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2232,(R Z5839 u56 56),Z2232,Z2232⟩,⟨(R u124 Z3033 124),Z6660,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4466,(R Z7735 u98 98),(R Z268 u8 8)⟩,⟨(R u12 Z1419 12),(R Z5322 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2420 109),(R Z6074 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R Z6864 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),(R Z4659 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z5459,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),Z6263,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,Z7146,Z3618,Z3618⟩⟩,⟨⟨Z979,(R (R Z5149 u100 100) u103 103),Z979,Z979⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨Z2815,(R Z6488 u88 88),Z2815,Z2815⟩,⟨Z3850,(R Z7332 u88 88),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4276 u20 20) u100 100),Z7597,(R u1 Z41 1)⟩,⟨Z1307,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1307,Z1307⟩,⟨(R u45 Z2306 45),Z5942,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3093 124),Z6751,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4506,(R Z7756 u98 98),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z6130 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3390,Z6948,Z3390,Z3390⟩⟩,⟨⟨(R Z692 u16 16),(R Z4714 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6366,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3680,(R Z7205 u98 98),Z3680,Z3680⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5179 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2030,Z5701,Z2030,Z2030⟩,⟨Z2878,(R Z6534 u98 98),Z2878,Z2878⟩,⟨Z3882,(R Z7357 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R (R Z7644 u88 88) u98 98),(R u1 Z92 1)⟩,⟨Z1350,(R (R Z5278 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R Z5990 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6799 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4548,Z7785,(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R Z5371 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z6172,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7004,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5546 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2731,Z6416,Z2731,Z2731⟩,⟨Z3733,Z7243,Z3733,Z3733⟩⟩,⟨⟨Z1107,(R (R (R Z5206 u15 15) u20 20) u79 79),Z1107,Z1107⟩,⟨(R u109 Z2115 109),(R Z5734 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6570,Z2965,Z2965⟩,⟨(R Z4174 u56 56),(R Z7491 u98 98),(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4390 u103 103),(R Z7689 u98 98),(R u65 Z130 65)⟩,⟨Z1391,(R (R Z5297 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2359 109),Z6022,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3260 u128 128),(R Z6843 u98 98),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z503,Z4599,Z7835,Z503⟩,⟨(R u93 Z1530 93),(R Z5407 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩,⟨⟨Z930,(R Z5105 u100 100),Z930,Z930⟩,⟨(R u109 Z1906 109),(R Z5608 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R (R Z6454 u88 88) u98 98),Z2775,Z2775⟩,⟨Z3795,(R Z7273 u44 44),Z3795,Z3795⟩⟩,⟨⟨Z1154,(R (R Z5224 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z2183 u98 98),(R (R Z5766 u100 100) u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2990,Z6606,Z2990,Z2990⟩,⟨(R (R Z4212 u15 15) u79 79),Z7514,(R (R Z4212 u15 15) u79 79),(R (R Z4212 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4246 u15 15) u79 79),(R Z7546 u44 44),(R u65 Z28 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5247 u15 15) u79 79),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2238,Z5846,Z2238,Z2238⟩,⟨Z3038,Z6668,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z285 72),Z4471,(R (R Z7741 u44 44) u98 98),(R u72 Z285 72)⟩,⟨Z1441,(R Z5328 u20 20),Z1441,Z1441⟩,⟨(R u80 Z2468 80),Z6090,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z568 12),Z4674,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1604 u79 79),(R Z5464 u100 100),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2613 113),Z6270,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z7165,Z3633,Z3633⟩⟩,⟨⟨Z986,(R Z5156 u100 100),Z986,Z986⟩,⟨(R Z1973 u98 98),(R Z5670 u100 100),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2822,Z6500,Z2822,Z2822⟩,⟨Z3857,(R (R Z7336 u44 44) u88 88),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4300 u20 20) u56 56),Z7606,(R u1 Z45 1)⟩,⟨Z1322,(R (R (R Z5264 u15 15) u56 56) u79 79),Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z5960,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6756,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4520,Z7770,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5352 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,Z6953,Z3437,Z3437⟩⟩,⟨⟨Z696,(R Z4720 u56 56),Z696,Z696⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u124 Z2665 124),Z6372,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3691,Z7210,Z3691,Z3691⟩⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5193 u15 15) u20 20) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2041,(R Z5717 u103 103),Z2041,Z2041⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6542 u44 44) u98 98),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨(R (R Z4122 u15 15) u79 79),Z7362,(R (R Z4122 u15 15) u79 79),(R (R Z4122 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4343,(R (R Z7653 u44 44) u88 88),(R u1 Z102 1)⟩,⟨Z1356,(R (R Z5283 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u45 Z2331 45),Z5998,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z6821 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z455,(R Z4556 u100 100),(R Z7799 u44 44),Z455⟩,⟨(R u29 Z1502 29),(R (R Z5375 u20 20) u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6186 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,Z7013,Z3503,Z3503⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5069 u15 15) u56 56) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1819,Z5552,Z1819,Z1819⟩,⟨(R Z2756 u56 56),(R Z6424 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3741,(R (R Z7250 u44 44) u98 98),Z3741,Z3741⟩⟩,⟨⟨Z1117,(R (R Z5210 u15 15) u79 79),Z1117,Z1117⟩,⟨Z2133,(R Z5739 u56 56),Z2133,Z2133⟩,⟨(R u124 Z2973 124),Z6578,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4186,Z7495,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4406 u56 56),(R Z7695 u98 98),(R u72 Z173 72)⟩,⟨Z1400,(R (R Z5302 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3268 64),(R Z6849 u44 44),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4616,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5413 u20 20) u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6238,Z2575,Z2575⟩,⟨Z3570,(R Z7088 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z934,(R Z5117 u100 100),Z934,Z934⟩,⟨Z1925,Z5618,Z1925,Z1925⟩,⟨Z2780,(R Z6460 u88 88),Z2780,Z2780⟩,⟨Z3811,Z7285,Z3811,Z3811⟩⟩,⟨⟨Z1165,(R (R Z5228 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z2187 u98 98),(R (R Z5792 u56 56) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3011,Z6616,Z3011,Z3011⟩,⟨(R (R Z4219 u15 15) u79 79),(R Z7522 u98 98),(R (R Z4219 u15 15) u79 79),(R (R Z4219 u15 15) u79 79)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34176 ok34176)
