import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 140753326932000) (lf 57349)) (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98530627489893313900199942) (lf 1008898681950814248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 138001863180320) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152082650513412) (lf 3277145) (lf 129754720993336) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 131948912164931) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679437) (lf 7896107279136445759534) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235))) (node (node (lf 13959807112) (lf 107214464548916) (lf 1153052358839484472) (lf 13959807112)) (node (lf 105015777091751) (lf 900818891721736244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 963870381587415094) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 8560172030501967134728) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094446217) (lf 918841537642201128) (lf 1153056760107286632) (lf 101715094446217)) (node (lf 12953559221) (lf 7379508364282998194206) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 1130480481410842632) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7231952429390097743908) (lf 1597587)) (node (lf 10920940896786378440740) (lf 1135007172595253302) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3260771) (lf 127556637229126) (lf 110512261243017)) (node (lf 8781505959233624260750) (lf 756691609017712670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 7527091336166825705524) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 1130534363923857512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876947) (lf 117657945423939) (lf 9002947964452679057476) (lf 10268876947)) (node (lf 4362543159) (lf 918839887301017664) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 8781587002582412951560) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302559) (lf 864785697394393132) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7527172388865490616350) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1130538755527983112) (lf 1826911) (lf 1826911)) (node (lf 1720439936224313406) (lf 7674674279463350894614) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 9002902910864219226148) (lf 10000375941)) (node (lf 1044936279962452104) (lf 1080969471201927232) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745161) (lf 8855337969871575646252) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 16846274670) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3252619) (lf 135254426697816) (lf 11610988677)) (node (lf 64325255864357) (lf 819747501359153192) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 9298059832039456702516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211051) (lf 78074452492296) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 9076734941847163109446) (lf 47832447049751)) (node (lf 7084382990303170461848) (lf 1135019266484961356) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804250415303) (lf 8855355999663247949896) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 114358605185036) (lf 7986896951) (lf 7986896951))) (node (node (lf 352291) (lf 1080958476085649452) (lf 352291) (lf 352291)) (node (lf 1441187618913452064) (lf 8855446048566051340318) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 53332555800657) (lf 1130517865209397262) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 15570108448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 17181229094) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 1135017070347386952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 1130517868833275972) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480971) (lf 3408255) (lf 8707746009480191049784) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 963864888458526764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 7379562420672666271798) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131957436268718) (lf 114358336749576) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615985488007) (lf 1134996726899245086) (lf 1153040265822011472) (lf 100615985488007)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 8560027918612425900046) (lf 7986913369) (lf 7986913369))) (node (node (lf 8412526040113757855906) (lf 1080959575597277230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 8264961092519480180776) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130494776001740822) (lf 843877) (lf 843877)) (node (lf 3162391) (lf 1044943972181000224) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1153012775078117412) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9298167911833444024360) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 138004547862560) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520455) (lf 3473755) (lf 17181376568) (lf 11342520455)) (node (lf 96218744414351) (lf 138551552344142) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 8265060175009817395246) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 1130534362313244752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422740499) (lf 105564056256576) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 135801968320663) (lf 1008905282778824756) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449555) (lf 8855401025763917086774) (lf 16443449555) (lf 16443449555)) (node (lf 132507057856721) (lf 9076680864566774104072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 828746454143238280) (lf 1008898686447255592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 8264952079822667284510) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 137997836353544) (lf 680011) (lf 680011)) (node (lf 1711436585126035516) (lf 738672804677025814) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8707691955289546227748) (lf 2483101701)) (node (lf 101716168335497) (lf 900827140743299136) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 8264961094718503436332) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130533259983028262) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3211625) (lf 135253218738246) (lf 13624254603)) (node (lf 12282405043) (lf 819742003801014302) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027697860) (lf 8855256909476329340980) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823917) (lf 1071986461069115419) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220755) (lf 123158389784672) (lf 9002983993249698086980) (lf 1220755)) (node (lf 3825639465) (lf 1080969473886650432) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 963875879145553984) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679221) (lf 8560262102494514708488) (lf 7852679221) (lf 7852679221))) (node (node (lf 86441664369572064459407374) (lf 900827139401121836) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516127) (lf 8855337962174994251806) (lf 516127) (lf 516127)) (node (lf 6510338079) (lf 1130494775330652172) (lf 6510338079) (lf 6510338079)) (node (lf 141303419248833) (lf 882795691481792544) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 8707908128071660404772) (lf 13221666949)) (node (lf 11745468587) (lf 918844280247222339) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8265060173910305767468) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 2097403) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 3449251) (lf 134155988795496) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 92369177919528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 8855355988668131672116) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 90169080578056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 878307491057238046) (lf 9076770970644182138950) (lf 87421443301523)) (node (lf 864792845495894168) (lf 138548666662990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 118211661586583) (lf 1080973869248528456) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 6051207674188580175886) (lf 7986896983) (lf 7986896983))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 7527046293573482151976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600452128) (lf 1130494775867523092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260681) (lf 16509747232) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 7674728331454972461094) (lf 13355786375)) (node (lf 130303739076749) (lf 963882476215304259) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 8264952088618760306734) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 1130533261996294212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745353871) (lf 3539327) (lf 8707755016679445807160) (lf 11745353871)) (node (lf 31339772796967) (lf 810743600639279150) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353741) (lf 8265006136212335362102) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 130851011411976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 878296496611885096) (lf 9003074071839315427408) (lf 6715326495144419672198)) (node (lf 2056383) (lf 774706002561171486) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 9298167931624653324364) (lf 15101272279) (lf 15101272279)) (node (lf 7986683961) (lf 114358739402766) (lf 7986683961) (lf 7986683961))) (node (node (lf 1368103) (lf 878301994975412276) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7527172394363048755240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 972891874627551264) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 114360215797796) (lf 1597573)) (node (lf 57727112241189) (lf 918834384642531382) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 6715425585324827770924) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 17181925408) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3375457) (lf 127556503011396) (lf 10268778629)) (node (lf 131404458746023) (lf 1080987066810892384) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 1008901980485697582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 1130531064315183192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 109964250251336) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 900819991233364022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564237461) (lf 9298239977124063477814) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367919587536) (lf 8560181037701221892104) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972878684850667656) (lf 1134999473396146216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 8264961087021922041886) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1130511267736879112) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975724) (lf 7969732112650693017622) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 7969876235535350530084) (lf 4630618117)) (node (lf 128105521160357) (lf 105558351306816) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 140754334040102) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217674757) (lf 3195245) (lf 129756331606096) (lf 42334217674757)) (node (lf 16308953267) (lf 86871619780638) (lf 16308953267) (lf 16308953267)) (node (lf 1062963875027648652) (lf 864790089736650804) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253525) (lf 138549405089916) (lf 9003074065242245660740) (lf 1253525)) (node (lf 101717107974297) (lf 963880281621315656) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 8855401031261475225664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549875) (lf 1153049057083326472) (lf 16980549875) (lf 16980549875))) (node (node (lf 122058542669966) (lf 94563235029036) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292335) (lf 8855355976573503766558) (lf 12819292335) (lf 12819292335)) (node (lf 778319) (lf 1130531059214909452) (lf 778319) (lf 778319)) (node (lf 1157563658807279808) (lf 1071946878649925664) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 107763280150566) (lf 1543577607)) (node (lf 15772016811) (lf 109964249645128) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1008900880974069804) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 1130522266074546232) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3391869) (lf 135255768875116) (lf 1171471)) (node (lf 103916265447589) (lf 1134999475275661352) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 1080962874132250676) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 91268592222216) (lf 7449927759) (lf 7449927759))) (node (node (lf 100615985504407) (lf 918821190502998046) (lf 9003074066341757288518) (lf 100615985504407)) (node (lf 499739) (lf 1080987066072694880) (lf 499739) (lf 499739)) (node (lf 9076798002144061571270) (lf 9298122893429356281928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 891790796242812942) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 55528357437477) (lf 900815593925050414) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 8264925063722461151272) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 1130512368053829652) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244301) (lf 936856480001851424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 9076734924254977064998) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1080976068271767619) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 819750794927980590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 140754334285892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722761) (lf 92369916723240) (lf 8560226100085774745656) (lf 9597722761)) (node (lf 65424633258023) (lf 918829991696367662) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206729) (lf 900819986267308086) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992464) (lf 7231952413996934955016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026205551489900678) (lf 878301994170105896) (lf 1153056758496673872) (lf 7896026205551489900678)) (node (lf 1126004373065187498) (lf 9297933719155262193694) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622509721) (lf 1080987063388209230) (lf 123709622509721) (lf 123709622509721)) (node (lf 7047159865) (lf 7674674275065304383502) (lf 7047159865) (lf 7047159865))) (node (node (lf 88859811120685952352403462) (lf 900827139937992756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369576645) (lf 8855337967672552390696) (lf 15369576645) (lf 15369576645)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887)) (node (lf 3178785) (lf 1107999865461932064) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 130852890460196) (lf 1597575)) (node (lf 31338833158153) (lf 963877534855512118) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 810742496161595436) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130537657895387172) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3514795) (lf 135253084520516) (lf 110511187370117)) (node (lf 1071961176664260774) (lf 1135030264486920288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724082885) (lf 9298122879135705120814) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930162339885) (lf 1108004263508508699) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1220629) (lf 10939990094) (lf 7969930296323065118788) (lf 1220629)) (node (lf 35737953558581) (lf 1008906382290452534) (lf 35737953558581) (lf 35737953558581)) (node (lf 118761350267028) (lf 8265042170506912530496) (lf 118761350267028) (lf 118761350267028)) (node (lf 1990771) (lf 9076689871766028861448) (lf 1990771) (lf 1990771))) (node (node (lf 1212556) (lf 810742501865848876) (lf 1212556) (lf 1212556)) (node (lf 4362592303) (lf 864777995108745246) (lf 4362592303) (lf 4362592303)) (node (lf 137453853360330) (lf 1130531058946473992) (lf 137453853360330) (lf 137453853360330)) (node (lf 210014640652382) (lf 9076536757075279380502) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 7969885242734605287460) (lf 9463472261)) (node (lf 1044936279962468516) (lf 963877535526600768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 7527172396562072010796) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 16846028880) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 3408241) (lf 17181573200) (lf 11610988683)) (node (lf 31339638579237) (lf 1134993977717522462) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197523471) (lf 7527172400960118521908) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 1130538762775740532) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12147925125) (lf 774708756708950046) (lf 7969930297422576746566) (lf 12147925125)) (node (lf 106115288703145) (lf 112160387219532) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038389123694614) (lf 9298239982621621616704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 9395503116) (lf 16980549813) (lf 16980549813))) (node (node (lf 158336117121054) (lf 963877534184423468) (lf 158336117121054) (lf 158336117121054)) (node (lf 1441187619047702584) (lf 1080950779504345118) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 1130538755796418572) (lf 15101321375) (lf 15101321375)) (node (lf 3260675) (lf 11140382752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 127554489745446) (lf 2617368583)) (node (lf 59926403964965) (lf 1008916280780783688) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 9298122878036193493036) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1130537659237564472) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3506557) (lf 135256305746036) (lf 9961593097067773902854)) (node (lf 134702322458773) (lf 864785696656195628) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553901350691461298487368) (lf 9298122882434240004148) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058031) (lf 1153012773199069192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 963857187447791646) (lf 1153056757825585222) (lf 118209782161559)) (node (lf 417835) (lf 756691604051656734) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 963882476215320652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 6789140487533087719438) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413531813) (lf 95668451000366) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7527082322370501181480) (lf 680003) (lf 680003)) (node (lf 123709958062288) (lf 1130534358286712852) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244303) (lf 1107993268392067104) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3424599) (lf 108863999754296) (lf 1122313)) (node (lf 25841409253391) (lf 1135019269370642508) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 7379562416274619760686) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1130533262130511942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9530605704) (lf 107213927677996) (lf 9076734934150581715000) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 1080959578282000430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 9298059833138968330294) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921232) (lf 1153022668803866632) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307280507029) (lf 900812295390167080) (lf 1153056759033544792) (lf 119307280507029)) (node (lf 8389140541) (lf 783713201815928862) (lf 8389140541) (lf 8389140541)) (node (lf 14564270233) (lf 9298167937122211463254) (lf 14564270233) (lf 14564270233)) (node (lf 1693417238545760312) (lf 9002947934765865107470) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 127004935774343) (lf 963869287243235380) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 8265060171711282511912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 137999849668640) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1108004263508508704) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 140753461166112) (lf 90117)) (node (lf 8486322024707362447522) (lf 1008913530995081268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217785703672605851654) (lf 8265105207707556298792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069))) (node (node (lf 1188989886728839174) (lf 3342681) (lf 130854232637496) (lf 1188989886728839174)) (node (lf 11142328850567594852366) (lf 131954482479182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 8265042160611307880494) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1130522267685158992) (lf 15906726091) (lf 15906726091))) (node (node (lf 13959790728) (lf 100066498117686) (lf 9076897063737167347768) (lf 13959790728)) (node (lf 101717107859607) (lf 918833290231250996) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 1008906378532208694) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 8707745983091911983112) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307280490633) (lf 92369916117032) (lf 1153052362329145452) (lf 119307280490633)) (node (lf 12953559213) (lf 7527082316872943042590) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 1711436585663037532) (lf 114359142055956) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7305739405685070168100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1135007169977540662) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852103) (lf 7379517379178834346028) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 129755660517446) (lf 7379454317793297612932)) (node (lf 3691421747) (lf 774706007527227422) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 819754093462863924) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 1130537662458789992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 117660831645782) (lf 9076734940747651481668) (lf 99516071190675)) (node (lf 3825655849) (lf 105563317452864) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 8265060184905422045248) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 9002947931467330224136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18144022421519) (lf 864785690951942188) (lf 18144022421519) (lf 18144022421519)) (node (lf 516151) (lf 900806792127774750) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 140754333794312) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686305) (lf 1153022669743390742) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 9076689887159191650340) (lf 11074117765)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9298059827641410191404) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 16846323828) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472325) (lf 3375481) (lf 17181638744) (lf 13758472325)) (node (lf 64325255864341) (lf 864783497632940072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 918833285265195060) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 6124994647185017716744) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632915856606773254) (lf 819744752982736926) (lf 1153035867104346182) (lf 10256632915856606773254)) (node (lf 864792845495992488) (lf 117657945423950) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 9298077857433082495048) (lf 119311441649815) (lf 119311441649815)) (node (lf 974935) (lf 17181016076) (lf 974935) (lf 974935))) (node (node (lf 417827) (lf 1080971124496269356) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 9298167906335885885470) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332287299617) (lf 1130531059349127182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 15838576672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 7674674288259443916838) (lf 9597689991)) (node (lf 11068532865973856059404) (lf 112155421147203) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 7527082325669036064814) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 972885277557686299) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222795) (lf 3441023) (lf 9002893914660080746552) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1008900884732313644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 7527136373262611120182) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235950) (lf 118756383326216) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 8781695128555888640080) (lf 118208171532423)) (node (lf 2056381) (lf 7084324430306089467934) (lf 2056381) (lf 2056381)) (node (lf 5973401673) (lf 8855401037858544992332) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 8781388847497343172622) (lf 7986913337) (lf 7986913337))) (node (node (lf 8412490009117514285188) (lf 1135002774548742190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 7379562412976084877352) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 16845553686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 1071965570347876384) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 101166076067876) (lf 1106053)) (node (lf 1384489) (lf 864791188510081078) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 6641611587432091074604) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 138004682096672) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3490139) (lf 108864805060676) (lf 13490004103)) (node (lf 131403384971431) (lf 1080981565829988419) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8855355985369596788782) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 1130537660848177232) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5570453523) (lf 105563317362752) (lf 7969885260326791331908) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1080962876816883764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352149) (lf 9298122883533751631926) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347153) (lf 1153029265873731592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972861642219094152) (lf 1008913530189774888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548469) (lf 7379517371482252951582) (lf 1548469) (lf 1548469)) (node (lf 12765570287955020955674) (lf 1130494775062216712) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14020088509751603462204) (lf 90170020102166) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 8781478931584518651940) (lf 4630585349)) (node (lf 128105521160359) (lf 918839888039215168) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 8855256905078282829868) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3228009) (lf 17181491270) (lf 13624270987)) (node (lf 12148170899) (lf 864778000074801182) (lf 12148170899) (lf 12148170899)) (node (lf 936861435992506508) (lf 9297978767246163886132) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104396091597) (lf 1130534364192292972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147925139) (lf 131951596797987) (lf 1153040265016705092) (lf 12147925139)) (node (lf 4362543145) (lf 1135012669415194688) (lf 4362543145) (lf 4362543145)) (node (lf 47834326425623) (lf 1008911876090347584) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415221) (lf 9002983960264349253640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 104464276177038) (lf 918828892922937388) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 9298059819944828796958) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 16845471756) (lf 6376054863) (lf 6376054863)) (node (lf 141304157569248) (lf 891802890870751264) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 8781695104366632828964) (lf 13221798021)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 8855355984270085161004) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 1130511270958104632) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 3187075) (lf 135255500439656) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 963862689435271208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412361) (lf 9298077846437966217268) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 7305649318299359805448) (lf 7449960527) (lf 7449960527))) (node (node (lf 100615582834835) (lf 900806791725080606) (lf 1153040265150922822) (lf 100615582834835)) (node (lf 864792845361676440) (lf 1008923974476496982) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804653068487) (lf 1135017065582280776) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896951) (lf 7674521152677973508110) (lf 7986896951) (lf 7986896951))) (node (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 8264916056523206393896) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738332016672) (lf 16845537300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293449) (lf 2097184) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 7969930279830390702118) (lf 10134610055)) (node (lf 130304812884109) (lf 1008918473160097859) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 9297969756748374245422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 1130534361507938372) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911371) (lf 89620802109470) (lf 9002902921859335503928) (lf 96217938911371)) (node (lf 31339772698647) (lf 819750799894036526) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 8855301946572114755638) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 134149546344456) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 783718705078321192) (lf 1153051260938453072) (lf 7895918115861830975622)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 9298239989218691383372) (lf 14564384969) (lf 14564384969)) (node (lf 7852597337) (lf 118756785979406) (lf 7852597337) (lf 7852597337))) (node (node (lf 30239724216359) (lf 864790095440904244) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 900812289685913640) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 1130517865746268182) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1044949469739221024) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 118758262374436) (lf 1138823)) (node (lf 31338833174537) (lf 918841538581725238) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 7084360466799689891884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 16845668388) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520453) (lf 3408225) (lf 129755526299716) (lf 11342520453)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1080959575597367342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1130533263338471512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 112161126023244) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 918834389742878774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449493) (lf 7527172407557188288576) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011731837136) (lf 8707754990291166740488) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 972878684850651272) (lf 1135014319756378152) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2072765) (lf 8855256897381701435422) (lf 2072765) (lf 2072765)) (node (lf 1728715) (lf 1130512367248523272) (lf 1728715) (lf 1728715)) (node (lf 1153060609606975676) (lf 8707601875600417259542) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 8560172045895129923620) (lf 2483200005)) (node (lf 128104447385737) (lf 107215269249088) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 8265006130714777223212) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 16845832248) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 130855843250256) (lf 9887797121270128132100)) (node (lf 16308920467) (lf 963857191877132318) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806791) (lf 8265006135112823734324) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167116) (lf 1108016358136594459) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516071190661) (lf 138548666662979) (lf 1153052359644790852) (lf 99516071190661)) (node (lf 106115288719529) (lf 1008916277895102536) (lf 106115288719529) (lf 106115288719529)) (node (lf 103366625961301253300994070) (lf 9298122889031309770816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 9003074032256896827400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552427150) (lf 107213927071788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 9298077834343338311710) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 1130533258238197772) (lf 6375989279) (lf 6375989279)) (node (lf 141303352131776) (lf 1098968476816801824) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 108862791794726) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 963880282359513160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1080958476085739564) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1130531062167699512) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3416479) (lf 17181802604) (lf 25840603750411)) (node (lf 101716973625493) (lf 783720903363379244) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 1135006070466002996) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 7305658325498614562824) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171548823) (lf 918841536971112478) (lf 1153051260267364422) (lf 118208171548823)) (node (lf 516147) (lf 1135030261601239136) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 8855446071655795523656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259798) (lf 1071934784021987342) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 6715425583125804515368) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 1130522263658627092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260685) (lf 972885277557686304) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3293523) (lf 1153049059096592422) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1080976073842098252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 7896026214343152943150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 1130517868967493702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026924173) (lf 107213659242536) (lf 8707800052675719594040) (lf 14026924173)) (node (lf 65424633258007) (lf 95667712802862) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 7896107283534492270646) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 7305739390291907379208) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026205551422750854) (lf 864783498371137576) (lf 1153049062452035672) (lf 7896026205551422750854)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 119311441666201) (lf 1135030259721961550) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862825528) (lf 7674728318260832927758) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 100617059377319) (lf 918833290969448500) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495621) (lf 9298059825442386935848) (lf 13490495621) (lf 13490495621)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (node (lf 3211553) (lf 140751447654432) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 134151425392676) (lf 1204363)) (node (lf 57728185999397) (lf 1008906383028650038) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 7896017206044386557996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 140754334023716) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342651529) (lf 3539297) (lf 17181474884) (lf 11342651529)) (node (lf 1071952929991475342) (lf 1135039058432458864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 8855446057362144362542) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 1130538760896692312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 151736094466066) (lf 10201186371) (lf 8560226106682844512324) (lf 151736094466066)) (node (lf 31339772813353) (lf 1080963976328511542) (lf 31339772813353) (lf 31339772813353)) (node (lf 134154915823764) (lf 8855337980866691924032) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986913395) (lf 1153030365385375752) (lf 7986913395) (lf 7986913395))) (node (node (lf 1540244) (lf 878300894926897196) (lf 1540244) (lf 1540244)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 1130533257969762312) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652350) (lf 7305658333195195957270) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 8560181053094384680996) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1008911876090257472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333810761) (lf 900814488709169196) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 16846094424) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758472331) (lf 3457393) (lf 127557845188696) (lf 13758472331)) (node (lf 29140480991253) (lf 774711505085366312) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 7896107282434980642868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298226494919463764140) (lf 140754334679156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220741) (lf 774706001822973982) (lf 8560226107782356140102) (lf 1220741)) (node (lf 106115288703129) (lf 963882480644571212) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 918844280381472840) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 90169349013516) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1297089473536073758) (lf 1008900885470511148) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 11806208975238779568160) (lf 1134993975838097438) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 14967038111) (lf 140754333827084) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 12348489760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 129753513033766) (lf 4764852231)) (node (lf 59926403915789) (lf 1080973869248479299) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 8855446056262632734764) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161893) (lf 1130538758749208632) (lf 7584161893) (lf 7584161893))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 17181868148) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 900814493675225132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632502292552) (lf 8855446060660679245876) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131957436268774) (lf 101164197019656) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488019) (lf 1008895937332641822) (lf 8560262142076933308496) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 7895963155152276619294) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798001593970114710) (lf 1008918473160114252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 7231862345302922264590) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 99517145063557) (lf 95662746656814) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 7896017203845363302440) (lf 1614019) (lf 1614019)) (node (lf 140752589668568) (lf 1130537656821645332) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260687) (lf 140750642249760) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188972292462395396) (lf 3490135) (lf 114361557975096) (lf 1188972292462395396)) (node (lf 61026049810471) (lf 117653516173379) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 1130534361642156102) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 114358739894408) (lf 95668451606574) (lf 1153035866164822072) (lf 114358739894408)) (node (lf 93696104703966975552176150) (lf 1135002773810544686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12470512451469747699730) (lf 7896125297933001785398) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507192107241) (lf 7305793433487435923464) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462601) (lf 900827139132686376) (lf 9003074085033454960744) (lf 101715094462601)) (node (lf 4094074925) (lf 7895990176750040891422) (lf 4094074925) (lf 4094074925)) (node (lf 123709622395033) (lf 9298239994716249522262) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072827) (lf 1153051256509267982) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 963869282075697204) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 8855355982071061905448) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 262171) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 140751984590880) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 91270471270436) (lf 155653)) (node (lf 8486285992611741450374) (lf 1080962877555081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9298122875837170237480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 138002668584992) (lf 7315726437) (lf 7315726437))) (node (node (lf 1188989886728839172) (lf 3359067) (lf 134152767569976) (lf 1188989886728839172)) (node (lf 11142328850567594819598) (lf 138549404860494) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 8855337970971087274030) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1130531063778312272) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 107214598766646) (lf 1153055657374416952) (lf 1204243)) (node (lf 135802102669479) (lf 98966247686196) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1080963973643878454) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 8781532959386884407304) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119309428007061) (lf 963862690173468712) (lf 1153056760509939822) (lf 119309428007061)) (node (lf 1581245) (lf 810734799580200990) (lf 1581245) (lf 1581245)) (node (lf 761883) (lf 1130484879457419272) (lf 761883) (lf 761883)) (node (lf 1711436585663037500) (lf 17181081620) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7969822192339821985828) (lf 872488965)) (node (lf 92919941079177) (lf 1135014320695902262) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 7527091331768779194412) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130522264866586662) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3342691) (lf 130855172161606) (lf 1006739467)) (node (lf 3557187603) (lf 783713206781984798) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323533) (lf 7896026217641687826484) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 123156242301024) (lf 1153035866970128452) (lf 10268876947)) (node (lf 35737953542185) (lf 963875883574804544) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 8855355995265201438784) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 9076734907762302648328) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 878307491996762156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (node (lf 141304224686273) (lf 11006148640) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8560262117887677497380) (lf 13221601413)) (node (lf 3154485291) (lf 1135012667535679552) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 918828887218683948) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 16509747227) (lf 16577798375) (lf 16577798375))) (node (node (lf 1417357) (lf 3408249) (lf 129757942218856) (lf 1417357)) (node (lf 64324987297813) (lf 900812294651969576) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 7896125296833490157620) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 7305586267904576503816) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044238822162438) (lf 864780749256523806) (lf 8560262136579375169606) (lf 10256777044238822162438)) (node (lf 864792845495992472) (lf 123155503644750) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 963880277192065096) (lf 135804250415255) (lf 135804250415255)) (node (lf 974903) (lf 1153029266142167052) (lf 974903) (lf 974903))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 9298239963929923944478) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1130534357884059662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 15972810784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 112163272900684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 810743595673223214) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 1130522266879852612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480967) (lf 3473791) (lf 1153029269094957112) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 1080958478770372652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 864791189248278582) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877742) (lf 127552476479496) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 1135014319085289502) (lf 9076843033735778336848) (lf 118209782210711)) (node (lf 1564851) (lf 7379472335485979164702) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 9298122895628379537484) (lf 6510288969) (lf 6510288969)) (node (lf 7986815065) (lf 107761669537806) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526037914533249156) (lf 1135002771931029550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 8265006128515753967656) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 1130504671606538262) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 1107994367903711264) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 107763145932836) (lf 1138821)) (node (lf 31338833174565) (lf 900819985864613942) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 7527055302971760164908) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 138005084799008) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 3539291) (lf 114362363281476) (lf 110511187370119)) (node (lf 131403384971407) (lf 1135024764781297750) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 9298077843139431333934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930564993069) (lf 1130538760359821392) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10134659219) (lf 107215269855296) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1135006072345428020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161584277) (lf 8855446061760190873654) (lf 14161584277) (lf 14161584277)) (node (lf 141303419314385) (lf 7674737322161552801800) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878684850667668) (lf 1080956280485314600) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091061) (lf 819741998834958366) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 16845438984) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 7231862349700968775702) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1153022670682914852) (lf 1409392645)) (node (lf 128104447402121) (lf 918839882200670272) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455))) (node (node (lf 909820592747806859) (lf 3309929) (lf 118761215164496) (lf 909820592747806859)) (node (lf 16308936883) (lf 900806797093830686) (lf 16308936883) (lf 16308936883)) (node (lf 1062963875027697804) (lf 7379562419573154644020) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104396091565) (lf 1130537662727225452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268876933) (lf 131951596798019) (lf 8781695121958818873412) (lf 10268876933)) (node (lf 106115288719541) (lf 918844285347528776) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 1135012667535769664) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566517) (lf 1153040260990173192) (lf 8389566517) (lf 8389566517))) (node (node (lf 122056462221454) (lf 918828887084392492) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 1130504670935449612) (lf 778327) (lf 778327)) (node (lf 141304157569216) (lf 972867685371379744) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1105927) (lf 3260741) (lf 9076870031144286797860) (lf 1105927)) (node (lf 15772000427) (lf 109962102161480) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 9298077842039919706156) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472325) (lf 3219847) (lf 17181769832) (lf 13758472325)) (node (lf 101716973740197) (lf 1008898685709058088) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 963869282075787316) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449960495) (lf 8707601867903835865096) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 900827138461597726) (lf 8781695123058330501190) (lf 118207768879251)) (node (lf 516157) (lf 1080981568514555990) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 8265105225299742343240) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 738668406630514702) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 7379481348182792060968) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944727638820388896) (lf 1130504671472320532) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326217) (lf 140749836845088) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 8707800042780114944038) (lf 11208351879)) (node (lf 846771849111306380) (lf 1008918479804039244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 7084369475098456277038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 1130537660042870852) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938911367) (lf 86871619690526) (lf 1153030368606601272) (lf 96217938911367)) (node (lf 65424767508519) (lf 864786796167823406) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 9298023804341949300790) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 135249057988616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900690) (lf 810740302842593320) (lf 9076870055333542608976) (lf 7896026205551489900690)) (node (lf 2056371) (lf 8264916051025648255006) (lf 2056371) (lf 2056371)) (node (lf 14564384921) (lf 1008923970718318670) (lf 14564384921) (lf 14564384921)) (node (lf 7852597305) (lf 135249460641806) (lf 7852597305) (lf 7852597305))) (node (node (lf 88859811084653856798556166) (lf 878307492533633076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 7896107275837910876200) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1062963868517138464) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 127554355527716) (lf 1204359)) (node (lf 57728185999399) (lf 100060793167926) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1130504672546062372) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490004101) (lf 3473761) (lf 130855037943876) (lf 13490004101)) (node (lf 131404458745999) (lf 1135030262339436640) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 8265105211006091182126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 1130534362850115672) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 112160387203139) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 100065759313974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443285653) (lf 900825483825446976) (lf 16443285653) (lf 16443285653)) (node (lf 1153054011731804368) (lf 8781541966586139164680) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1130517864806744072) (lf 2056403) (lf 2056403)) (node (lf 1153060609606910140) (lf 8781388851895389683734) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 8707745998485074772004) (lf 4630683653)) (node (lf 128105521160329) (lf 963875884313002048) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 8855301941074556616748) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 16845930564) (lf 7047274535) (lf 7047274535))) (node (node (lf 1207006484530044932) (lf 3342703) (lf 134154378182736) (lf 1207006484530044932)) (node (lf 8929043885775664726162) (lf 1008893188150919198) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523106831) (lf 8855301945472603127860) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268876933) (lf 138551552573564) (lf 1153055658179723332) (lf 10268876933)) (node (lf 106115288719513) (lf 1080973871933161544) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 8855446067257749012544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 9076870015751124008968) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293663) (lf 963864889196724268) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 1130534357749841932) (lf 778271) (lf 778271)) (node (lf 1157563658807279808) (lf 1107975676205760544) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 114360350015526) (lf 4764803079)) (node (lf 1417261) (lf 963880277192015939) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8265105209906579554348) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1130533261190987832) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3441021) (lf 135255903092846) (lf 25840603750407)) (node (lf 134702591025317) (lf 810742501127651372) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 8265105214304626065460) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 7674593206973476683784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615582834823) (lf 86866653634590) (lf 9076870049835984470086) (lf 100615582834823)) (node (lf 516139) (lf 1135039057694261360) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 9298167929425630068808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928259766) (lf 6125057700878335901710) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88255274378863047984037892) (lf 918829992434565166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 7084360464600666636328) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 1130531059751780372) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 1044942872669356064) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 1153051258119880742) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1135019267223158860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443753096) (lf 8264961095818015064110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461608) (lf 1130522267014070342) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14026924169) (lf 94568939978796) (lf 8781587028970692018232) (lf 14026924169)) (node (lf 65424633159703) (lf 963865987970154542) (lf 65424633159703) (lf 65424633159703)) (node (lf 16175079633) (lf 8265042165009354391606) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 7674674271766769500168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 84122774184073) (lf 878307491728326696) (lf 1153051261475323992) (lf 84122774184073)) (node (lf 4362575925) (lf 7379481342685233922078) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 1135039055815114830) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862694456) (lf 8707800029585975410702) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 96218610196615) (lf 918841538447507508) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 918826688195428392) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 140754333909014) (lf 1892515) (lf 1892515)) (node (lf 3244321) (lf 1044953867785797664) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 135250937036836) (lf 1335435)) (node (lf 57727112224777) (lf 1008913531129298998) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 8264952087519248678956) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 16845684774) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490135177) (lf 3162467) (lf 114362497499206) (lf 13490135177)) (node (lf 1071961176664260750) (lf 1135039055815114819) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 140754334449752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1243022085866012676) (lf 13087473742) (lf 8707800059272789360708) (lf 1243022085866012676)) (node (lf 3825655861) (lf 1135007171857055798) (lf 3825655861) (lf 3825655861)) (node (lf 134154513055892) (lf 9298059838636526469184) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896947) (lf 7969930263337716285448) (lf 7986896947) (lf 7986896947))) (node (node (lf 1540236) (lf 819749701120606252) (lf 1540236) (lf 1540236)) (node (lf 532543) (lf 8265006123018195828766) (lf 532543) (lf 532543)) (node (lf 8389402717) (lf 1130534357481406472) (lf 8389402717) (lf 8389402717)) (node (lf 210014640521278) (lf 114359276273686) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 8707755005684329529380) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 1008913531800387648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852041) (lf 7896107278036934131756) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 16846225512) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 3482023) (lf 129756868477016) (lf 13758472331)) (node (lf 64324987412517) (lf 783718704340123688) (lf 64324987412517) (lf 64324987412517)) (node (lf 100948774286038799349235726) (lf 8265042163909842763828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007367613317292) (lf 140754334695542) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1482901) (lf 878296495940796446) (lf 8781587036667273412678) (lf 1482901)) (node (lf 101716973658265) (lf 1008918476918358092) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881991) (lf 7896125307828606435400) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 1008900880973979692) (lf 303139) (lf 303139)) (node (lf 1441187619047702560) (lf 8855401012569777553438) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123160269340830) (lf 16845488142) (lf 123160269340830) (lf 123160269340830)) (node (lf 3449251) (lf 13288128544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 134151559610406) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 1080973874818842696) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 9298167914032467279916) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 140754334187576) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 17181884534) (lf 9961593105864873598986)) (node (lf 9002857885867424759972) (lf 918828892184739884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226540220488) (lf 9298167918430513791028) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 107761266884616) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 8781623070961850581072) (lf 118208171532435)) (node (lf 1564861) (lf 8264898036627138740254) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1080976068271784012) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 7305649321597894688782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229469349) (lf 1008901984982138926) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8264952085320225423400) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 140754333892628) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195157) (lf 936857579513495584) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989884648439812) (lf 3178841) (lf 118759604551736) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 117660831105102) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9298023799943902789678) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 1130537660177088582) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114358739894408) (lf 95667712712750) (lf 1153049060304551992) (lf 114358739894408)) (node (lf 93696104730989123407757334) (lf 819754098428919860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761491) (lf 8265060179407863906358) (lf 1761491) (lf 1761491)) (node (lf 141303419363565) (lf 7674728314962298044424) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119307280507017) (lf 918826688060915747) (lf 1153051262549065832) (lf 119307280507017)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 9298240000213807661152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 90169885884436) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 963877534721294388) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 9298077839840896450600) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 2056224) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 140753058463776) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8707610890496253411364) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 8855446054063609479208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 138004279394336) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3391835) (lf 135252279214136) (lf 10268778631)) (node (lf 91277957943849737030778894) (lf 138546787237955) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1130533262801600592) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 105563317338147) (lf 1153056756886061112) (lf 1543675923)) (node (lf 135802102669463) (lf 963869286505037876) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564352197) (lf 8265105215404137693238) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347177) (lf 9002893888271801679880) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119309428007049) (lf 963877533915988008) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980123837) (lf 7896017198347805163550) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 1130485978969063432) (lf 778267) (lf 778267)) (node (lf 1711436585662906428) (lf 1153029266679037972) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1409359877) (lf 3473717) (lf 8560118002699601379364) (lf 1409359877)) (node (lf 128104447402149) (lf 900825483422752832) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 7896026213243641315372) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130531060959739942) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3178857) (lf 134153707094086) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 810734804546256926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 140754334580840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925139) (lf 123155503644739) (lf 8560262135479863541828) (lf 12147925139)) (node (lf 4362543157) (lf 1008911879848591424) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 9298077853035035983936) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566579) (lf 1153035862943596552) (lf 8389566579) (lf 8389566579))) (node (node (lf 86441664369572614550798350) (lf 900814488306475052) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516143) (lf 8265042151815214858270) (lf 516143) (lf 516143)) (node (lf 794719) (lf 137998104789004) (lf 794719) (lf 794719)) (node (lf 141304224555201) (lf 828752495148040224) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 9076770951952484466724) (lf 11074183301)) (node (lf 3020251147) (lf 1135014321366990912) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 7896125292435443646508) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 16846340214) (lf 15638257863) (lf 15638257863))) (node (node (lf 1679501) (lf 3424633) (lf 130857453863016) (lf 1679501)) (node (lf 93091568025198314593337380) (lf 918826693161484328) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 8265060178308352278580) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 9127067656) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044239291965446) (lf 864777994370547742) (lf 9002983994349209714758) (lf 10256777044239291965446)) (node (lf 833265998702641304) (lf 131951596798030) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164807) (lf 1008916274136858696) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 81373390077966) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1135001672419401772) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 7379472340983537303592) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517664) (lf 1130493676355878932) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227913) (lf 16375513120) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 1153022670817132582) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 963882481382768716) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 7896017207143898185774) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 1130531062973005892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222791) (lf 3506559) (lf 7674737348549831868472) (lf 11745222791)) (node (lf 1499191) (lf 1135001674298916908) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 7896071254737473241142) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 129751499767816) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 1153049061915164752) (lf 118209782145159)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 1549291054346977352) (lf 8855446073854818779212) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 7986815033) (lf 108861181181966) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 9298023796645367906344) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 140750776483872) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 108862657576996) (lf 1204357)) (node (lf 22542605918217) (lf 900827140072210486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 8264925065921484406828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 138005219033120) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3318163) (lf 118760409858116) (lf 110512261111943)) (node (lf 105015105872015) (lf 1135024762163740739) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 963865983540903982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662989) (lf 140754334384208) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013707411) (lf 109961363914819) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 864791194214334518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449541) (lf 9298167919530025418806) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014928) (lf 7969885227341442498568) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7969822186296669536392) (lf 1134999476013858856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548461) (lf 7896026205547059920926) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 1130504670667014152) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 7305649325995941199894) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 7305793448880598712356) (lf 2483134469)) (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852101) (lf 7527136367765052981292) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3342697) (lf 127557308317776) (lf 1155085)) (node (lf 12282388627) (lf 918821195603345438) (lf 12282388627) (lf 12282388627)) (node (lf 1062962225558880396) (lf 7527136372163099492404) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 140754334613612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957909) (lf 131954482806896) (lf 1153049061109858372) (lf 12147957909)) (node (lf 101717107974313) (lf 109961363963976) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 8265105220901695832128) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 8781695088973470040072) (lf 7852564533) (lf 7852564533))) (node (node (lf 122058542669974) (lf 918841537910636588) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575583) (lf 8265060166213724373022) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 141304157438144) (lf 1044925280483049504) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 101166210285606) (lf 1006706695)) (node (lf 11745452171) (lf 109956397858883) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 963864884029276204) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1130517868027969592) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758734477) (lf 3375485) (lf 130857722298476) (lf 13758734477)) (node (lf 134702591025331) (lf 1080956279747117096) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192783) (lf 1008905279020580916) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076637231) (lf 1153011673687425032) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 87421443301511) (lf 918823944785068062) (lf 1153049061244076102) (lf 87421443301511)) (node (lf 499755) (lf 1135024764043100246) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 8855401035659521736776) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 9529720846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 7895990182247599030312) (lf 140750441906360) (lf 140750441906360)) (node (lf 123710025179345) (lf 1130511268542185492) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 891820483057057824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 9002947947960004640806) (lf 13355835527)) (node (lf 1062952877763674276) (lf 1080976071694614604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 7379517380278345973806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 1130538759554515012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206178758790) (lf 107212988153886) (lf 7969930289725995352120) (lf 783713206178758790)) (node (lf 65424767508503) (lf 900815593186852910) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 7527172402059630149686) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 17180983304) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026202252887867526) (lf 819747502097350696) (lf 1153052360450097232) (lf 7896026202252887867526)) (node (lf 2056363) (lf 8855211861385427648542) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 1080981565829988430) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852466233) (lf 17181032462) (lf 7852466233) (lf 7852466233))) (node (node (lf 88859811120682653817520134) (lf 900818886352986164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 8265042157312772997160) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1071971067906097184) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 129753378816036) (lf 1335431)) (node (lf 57727112241161) (lf 963870386754863158) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 7527082324569524437036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1130534359360454692) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 3490145) (lf 134153572876356) (lf 92919001325701)) (node (lf 855780147877691534) (lf 1135030259721961539) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 8855401021365870575662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429613) (lf 1130537661385048152) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 945853788350218387) (lf 112163273506892) (lf 1153030369411907652) (lf 945853788350218387)) (node (lf 1515577) (lf 963870386016665654) (lf 1515577) (lf 1515577)) (node (lf 134154915823812) (lf 7896107289032050409536) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153054011597586640) (lf 9002902895471056437256) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12617678988) (lf 783720897659125804) (lf 12617678988) (lf 12617678988)) (node (lf 4362592311) (lf 7527136360068471586846) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130522262853320712) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703804) (lf 9002749780780306956310) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1153029267752779812) (lf 4630814725)) (node (lf 828755251310133384) (lf 963875879145463872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 9298023798844391161900) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 16845946950) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155211) (lf 3375473) (lf 135253889826896) (lf 1155211)) (node (lf 1482805) (lf 1080950782188978206) (lf 1482805) (lf 1482805)) (node (lf 61028331806735) (lf 9298023803242437673012) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 140754334629998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957909) (lf 756694358199435294) (lf 1153056757691367492) (lf 12147957909)) (node (lf 101717107875993) (lf 1135017067461705800) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038939215052822) (lf 9298167925027583557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1153052355618258952) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 158333969637406) (lf 963864884029186092) (lf 158333969637406) (lf 158333969637406)) (node (lf 1581121) (lf 1008893184392675358) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1130537656284774412) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 140748494503968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 118758396592166) (lf 1543626759)) (node (lf 24741897609229) (lf 963880284506996808) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 8855401020266358947884) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 1130534360702631992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3473789) (lf 17181818990) (lf 43433863667727)) (node (lf 134702591025301) (lf 819749700382408748) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 8855401024664405458996) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 8707610875103090622472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118207768879239) (lf 107212987547678) (lf 1153052359779008582) (lf 118207768879239)) (node (lf 516123) (lf 7379454321087469649950) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 9298239987019668127816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928128694) (lf 90169483231246) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88255274414891845003001860) (lf 918829986596020270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 7379508369780556333096) (lf 614467) (lf 614467)) (node (lf 1153045214564909264) (lf 1130533258775068692) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211535) (lf 1071964470836232224) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 107764488110136) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8855256906177794457646) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1130531063107223622) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026907785) (lf 94568201084972) (lf 9002947957855609290808) (lf 14026907785)) (node (lf 93696104730989123407855654) (lf 1008901984243941422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 8855337975369133785142) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138960) (lf 8707691939896383438856) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715094462613) (lf 900812289282998307) (lf 1153052360986968152) (lf 101715094462613)) (node (lf 4362575917) (lf 7527055295275178770462) (lf 4362575917) (lf 4362575917)) (node (lf 15101272217) (lf 8855446079352376918102) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338057388088) (lf 8781587005880947834894) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 127005338443943) (lf 98961281540148) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758931077) (lf 7896125290236420390952) (lf 13758931077) (lf 13758931077)) (node (lf 1990891) (lf 137999715434528) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1062968266563715104) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 17181212708) (lf 1335443)) (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 8855247897879028072492) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490266249) (lf 3195235) (lf 118760544075846) (lf 13490266249)) (node (lf 1071961176664227982) (lf 1135039060579942512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871693) (lf 7379517383576880857140) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 1130533264412213352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 151736094466052) (lf 117658684162134) (lf 8781587035567761784900) (lf 151736094466052)) (node (lf 35737953558569) (lf 900825488791502912) (lf 35737953558569) (lf 35737953558569)) (node (lf 134154915709076) (lf 918839882334961728) (lf 134154915709076) (lf 134154915709076)) (node (lf 16577896691) (lf 8560226073697495678984) (lf 16577896691) (lf 16577896691))) (node (node (lf 12617678988) (lf 878301994438541356) (lf 12617678988) (lf 12617678988)) (node (lf 4228309039) (lf 9298023791147809767454) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1130537656016338952) (lf 8389369933) (lf 8389369933)) (node (lf 210014103650366) (lf 17181098006) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 8781541981979301953572) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1080969474624847936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 8265042159511796252716) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 16846258284) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155205) (lf 3506545) (lf 130856380121176) (lf 1155205)) (node (lf 31339638464533) (lf 810740302104395816) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 8855337974269622157364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 76974940848136) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 783715955963707422) (lf 9002947965552190685254) (lf 1237015)) (node (lf 106115288604825) (lf 1080976070956417100) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804653084887) (lf 8265060189303468556360) (lf 135804653084887) (lf 135804653084887)) (node (lf 974963) (lf 108861046964236) (lf 974963) (lf 974963))) (node (node (lf 319523) (lf 1080958479508570156) (lf 319523) (lf 319523)) (node (lf 1441187619047669792) (lf 9298122870339612098590) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1843297) (lf 1130512367651176462) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 13959299104) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 135251071254566) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 1135017065582231619) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 9298239971626505338924) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161833) (lf 1130512371275055172) (lf 7584161833) (lf 7584161833))) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 7674728341350577111096) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 94568201175084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078771784) (lf 9298239976024551850036) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1080995317913796782) (lf 108860778528776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 1080950779504255006) (lf 9076770976141740277840) (lf 118209782145171)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 1135019264605536332) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913385) (lf 7969732108252646506510) (lf 7986913385) (lf 7986913385))) (node (node (lf 6641602578041397330052) (lf 1080959579020197934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7379517376979811090472) (lf 1663171) (lf 1663171)) (node (lf 140752589619408) (lf 137998775877654) (lf 140752589619408) (lf 140752589619408)) (node (lf 3277077) (lf 972886377069330464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152082650513412) (lf 3211609) (lf 127555697705016) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 131952334995534) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053954476615417994) (lf 900815588220796974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939))) (node (node (lf 13959807116) (lf 98966986489908) (lf 1153051259327840312) (lf 13959807116)) (node (lf 101717107957927) (lf 864790094702706740) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 8855355989767643299894) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 7969876220142187741192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007063) (lf 918826693899681832) (lf 1153052362060709992) (lf 119309428007063)) (node (lf 8389107757) (lf 8855220868584682405918) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 2056219) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 6789140490831622602772) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 1008905279020367907) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768226848834) (lf 963862685006020648) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 138001057775648) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1071986461069115424) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p35710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af62ba85d88d731af42f386b8a6231e8c2ee530f84c64c3646b8813917a204a985c7ad0bbd4c2631581e68a1b14342cc53078d021b72982c71f0e754c0e38f86270e754c061ae92ff8b7206c2104c3b3076a082297ec693234d4bee1d8830aa5f304340b552f78bca179c36e52ef8c46129c35e48af906e22ba407d2ef101d07560de802f04b6075297ac71f23fd4bce5a286d315ed1d6e3bd87ae8eaf1d5c2f8875aa5e342c485986e9215d1ac635887aaa5df234c47051d7a3ae1662976c12903354bae0e3865304114ba61d6923aa5cf1b2494452e5871e09ba422c8e9106b0d6c4228834a5c70be4471882d919220b2970c51503354b7e2f286dca5bb0eb436e50cb8b721762860d0c12195092e0e4824b00454aee02a92baa5b7190c36d52d985da07ba96bc3ad078d4b5613b86dea5a7005c30052d18c82100e1ea8402a59f193436d52cd87aa018420252cb85520dc2964c1c70c9e1802963c1bf05ea01ec0f792c5a37a1f0a400c42710014b0e114864f00ce0812960c0a300c603fa3fcc7f9257f23343e252b9a37a229a400c801257201fa95ed2a710d94aee1ea840300fe214e42992b991961f0a95bce43256b1d7c72352b38ebe3a32958c43f084a364a94dc249052d0afe72c82bf1bb51c86300877d0e421662400c3d5037e200442981ef0e8e1012167c6210dfa1e3435982cf094e4a6c35a52af88ba19ca956c6430ce923461cc83b88f7723443dd88930b8d4aae56786611669231e46a87750f7b1ef446352a986f21e121f4c3d307d10ffe1ea83fea54f232c42952a59f4a3f041088fb8a5470bb45ef52a1837a075294fc2970dbd4a761be8784a35b190c33942cf8dfa18843c686b50d661e3437e87ad0706188406484ab0b2e1b8490291ad23ee092439d82cf06e11fee1e9860908620fa23e8c7d10ff54a6e3d683830dc248148d691f704921cec16a826ca53311e42cd848ea52f054c2dd81b2a3870ecc8e145838b06171a94ac3ef09554a4e0ca83a501ae069a8b2c39922c94a4639a87310c014a3e3a18798a51b0dfc34d8788a51717242c1c3bd092f225c44c8840892312442c18496a513167c34891a6a50f14d4942c8790fd50f3e0e2803d0c520b5411781e4879b0f3c1ae83cc882f01cc20b52838b924a063cf927fa33a224220bc3dd0a9e194420b527d8a9e49e2865d0bb20fe1da486550c1a4fa41f43b390c0a4fb1dc43b29086a4f7071c181822b040d49761ee925ca4f30c2493052778c3619d293ac65124e71c7c938c3070eb149be1588370a4db0aa4186516586f20ef2878d16521de43c43b290f8a2cb49b48ad876922c949b63b8876722bd49ae086816e88230f74208526989fa1662933c24904d91f7646687dca4cb18ac02583f8909f223c4275263919a1fe2930c71f0eb110462a1844b0821497e3239254a4bb150c2258414821f043c1b8525b8a821d62440c8b3110149662cc8363033d495e1ee8410a4ab0f74209524f8c9a195414c524187ba493a3f3d2410fcd494e35f829c897b12f43f6c7bf0fd946ee44885c890d346ec43452518d021b6a927c655082549363298206a497071c1045249822605a2923c10d02d1491627185d8a4870e3c1e0524191be224291fc13b0252008a09ac125026a008a91ec5f70e7548ee124829ca473194491bc3dd082d48d691185c8a4670f7432a8416a463071c32a8208a45f0e141e5522d89c612aa3e8c8c10fa148ae1c383ca90cf237c43347df91661f7a3cac77b0f2948a64668848a44f1954103487591be21d23dfc7bf10d14896469880ea4474694449487b913221ea43cc7bd10f148861c2819c8fff213c44787fe90ff2124466887ea43f212446688a8a43b0e4c0ce521b873a0e9c63c52198e5a0df43c35217870219f290ac385078d484e32f81cf2029484646e86f4a41f209446488d4a41b092414c520b8c8a19ca904c5e50ea919f609e819a8cf719ec2f2867ca40f073c7d352058be217dc36d52038bca179c36d52018b6246ba8ffc64b0ea9237646e88df116d22ee3df88baa3fb1e748fdd19d119d47e62d886c50f3147de1c183c6a3eb0cfc1e351f38676465a8f8c327077147be18a836b054147b60e481cb06e147ae19385b1073a1b148f4d1e30775479e1248272a3cb05640c551e3a31e1e7a8c9c6c52325478632f86f6a3bf0e5c8e251dda39a0eea8edd1cd077147661bc83771885475e08a81ae9047234c41151d587be0f842cc51d385460b228e8c37907361a4c8e7c3270e5a0ee43c291cda34a20ea8e5c327160147265568b81238f0e2c097819aa38b0a8c17c51c382a206ba8e0c61b0ce546fe3fb91bd91962002371c79d231e0efa370c6e10bde1b8a44ec8e910870ee43e0c7c1108520763e0881c8f6f1edc44e85e2a37722f447251b98f3e46de14191b591ca206645e8818a3671b1c8d8c5b50f3d46be362879ea35b0eb43d6481791be205a8d5c10d004546a627e851aa34f1bd43c488b9234b234c46851a39072468646f87e6a33f239c3f7c8990fdd467646f88dca3370f1c1af830ca3330ce48cbc381078d46561c4826ea3270e742d8879f23230ef48c7c8dd11be20e2067c0cf071e06728c6c4cf0b4a17228c5c393078304c40cd43bf87820d341df5189832a16a41cd81a4a30f02840c945cd8d921bda23dc47b0951172e2e6857f0b95) (ReplayFast.packedGroup 6 0x2cbc9f4c4b51ead46b690191aca7b748149e8536da022019404d938b0846404c2be936d27b63d5a9efc7a907994f6e20d84b5062e3df4806850f05c2406c1618b04a74317442cc538ba4ae403a9b6c10d27154d361c5819ca69712d47af87711ec14cd681c877120753d8e25a84b31ec5477e8ef9039084a4112999c52320394c6680a821520094c563278204a58f4b1c81c841b20614b1e2178423205d4abe01a93c0a5330b9c00a528f8fbe002236ac67f0da9477e21d84232075105632a841491bf191c20a48d380c24d32400c63f1001233602892c6919301c49ed48c1836a4c5245ec63926950b3e34082ce91670f6c9ef48a587b64cd2451c06126d922861ea9332913301849d04897876e4c62447c5ad251d223626392989117187495741a7832a069a0ebc1bd03ad0f961e983e487cf0f4c1f343ed87a60fb2444c31923bd06a60ca81a8834b06540d241f1837e07c2202c3d5080907b60df81ec88030f54200440787aa101a1f5c43507d5207e44c881e90cb226444b4837913221923e6c8370f9913ee44784fa90b7223c42d4863917a218a405c8bd1015209646488248f73234c3dc435b91a60d6a430c8d310c120ce46f88329053237c41442a791660a9a438c8c110e11fd646087f48f9f23343e745e3914a178a443c8a30bc5221645085e28b1722342c548739112162a419c8850b15207e445858a8f73221c2c544fb90e613ea1adc83306b50a9e40f82a680131ee400453e78c82018425a8402a7cb193420753a580b64e929f1c56926414d3e030934ea6cf10ac9b342e587ba0b92104c1c704114c260e2930883ab18440ea52d180c24b42949c5b325254f861d691f6882301cc208525d80e64972391c77d0e45094e0e48252840b071c1024203838e080a23fc3df08fd46260da918883cf07140f341e5838a07920f0c1c503c1078e0e281e28403071c10047938ef61e4a3c8c77b0f2110561ee8414856b072c15a41df838a077a3cbc77b0f2d0fe61ed83f8a49b01c492653ab8ca24eaa93dc07124f548c603a9230a4cb0f6c93253df89460fe29eec36b06ce0c321a4c34707020d229edc1c7002a03a410053d985261b829ebc1490045153e0d080de84eb153c93a427184e20d8413a47e58fca22cc3ed536b80d248da1f5c03507d54b0e03483138c9a4952148c45307ba1504189428b8c464daa103c22900ce071c961864f05160a4410353d580ce08a49ad4809906e20229bbc21526ed081e10393d385fe0dc299dc64b267647fa9e8c64b0ea54ae695c8662a79f00fc22f932ea507169c941524d838e0c2492653cd838e08240d55339a672198a9e5c2ef0a5e33ca9e4c1c7060a194c101535b838e4d6a98dc65126350fae1e9860907d54ef61ea93bca78f194c1829260a78b01d491953c3837e09f40f653c187a60faa0f7c1bf03dd4dde0df863526ed4efe1838756a69706fc9d2827d26954eee0e393baa77b14942025227838e0c1491353bb8606489a9dcc06f246d4ede013807ea76b00ac03f535b8ca64d6a9d9c71f2763194c3a953af8f1a1aca457c7cd115e198a424c849010122d60c088b48a8f152c2a353ad9012178c41b88a4a65701cc995450b8a1616629d5c3dd00e6153c20a532580ba4c92465c64708270f7403484129163233445847d591961f529d4c183116b00ec05146d58daa202441b88b49063237c418835aa74f140408b535d8c8e4d729d2c6390972100a9d1c3af03554e86175934ea73f0b9c9cec71f0ea94e6e1ee864708aa104a9ccc1c7244d4e5e1c1826ca72b186c38092aca72716ec9c8c3af03614e3e01d803903314e36051803b03314e2e97c816f07664bfa9c4c7d910ad4e1e30d86450ce94e161c28196a7070dac14b53818cea180412886d705394dfe33c85e90ea54df61d5830b06be0f1a9bdc649045a4d8623093608fc3232c3f05379860e05ba9bbc2eb03dd4dae1ed804526d54dd616b834aa5b306fc96c5373820e0512995c64707ba114499553718a0216629b7c5f500454db61ea82f526664d3c9a0d34110b54dae25383f8893b12742cc535d8c3a4d722a3c5470b314da64298082a6cf01549a4489f919a227c2f15365838e081a9b1c647088e4d8630e8678a6bf06fc02992d98c7e4b62042c6810d6d020e041800101094d762238672a6b70c14103535982ee49aa9abc3d300560faa95fc25106e1212695f8848a6ab00ac2ac5353837e18fc17a81eea6a31c7c3a9534f837e19040f7527b8c9249ea9a6c3d5037e19040f7840505ce14843ac534b90b64d040f6534987aa18f42918404a68f14843ab53458f8602029a1d22910a94d064478806a67f163c254533d8c9647fc2fb86dca67717dc3725339a54e229a2acc3d30c260faa2abc5570b1a1562920c07524814cde27e8554a66b1c7c3138600a66718f42978404a66322b404087cb911e1f2a997c17d00ca028a189c65100d21052188c31106ca0c4a996c61b0cf11f6646087d8a657150c20a5329801e002c0b45327801605aa207c3dd081d4c960df810705d607bc0a28805264722cc3f242e580de104a170c2e506be0b82990c5b70bb1489e03a9226a63f054c2dd8554a63b04c428d531b8a82103a0b8c4590c3a19ca0b6c37906ea0ddc610401582e200540b65319864a4c4a98bc1c50086077a98ac39b0b52160a989c32b15fd)) (q (ReplayFast.packedGroup 6 0x3e5c0d185251f221f940a34f9384ee404480984b50b863e4c823861910ae477c33a504b8286410c234901320163e563b4901c9f2712d42e1904710ae1f644388f9109be3e543758f92a08f016c9d284010a4a3e52821d0150286000c03387e32046404420c903b096a016c319840310ae1f64329924d040a09dc7c88f8aa077402c3b3901c9f53016c80e8f8b1f224e244504f998bde1aca1a4c34903353e4602b8f988fc7000c03387e29f1f1dc43b2900b27aa40723f1d233201d03661d783ca80073d5c80290110fc6410c0a18419000611a423093e710ba202442b88710fb212d47d29013201a170c82384df090a1b9c80b80d91f1e3e2a06cc64100b640ec13b827d2032190c9834003828610643f1901127ce215c3ec88552452016c25a90431f4a40547c8901308be40340018f8b00ca3ea2001d01308be403430484190346036400193c09f5318249f388570fb22154914805b096a4abc7be93c125f2000c7d4503ba076037a7c8d0151f4a050c20c87e320224f9c42b8871096a0fec2ae85c308d6411c26f84810dce1bbc37690172032407c31186810d661e343b5901a8fc7050c3f18455201d1f8e0a187e32026114c80747e3828615747c887e308d601a480a8765247240727c8cf91201e40543b2876b203a49d480d503b83424a640f84f91a022410c811931920763e445645043813a050a820c6430c321bec33a4f998346037a7cbcf971f313e460348f90a0774fa481d503f890a1fea7d5c84b09b93e4625b8f91246e1d94328864d20993e3e2928b428fc715740a19011089240ec7d58f8f0eca1dac0d1904320823d7481f809d0fc5411e96892bd09b5411630c8674a073180c956503186c206727cbcf951eba3e5a817c05d26ed40963269236a047027c0a15021a03e405c167901a9f53068406c4f91896e48dc326904a9f1b4af426e412b8256045a7c4c03127d53d7638f93d082873d5c9998f5d028640449bf8b2e9f03404c293901c9eff0d7418a4f5da7e63d7407f9011083650648064f61807e3d7e30e83f89ebb4ccc8074f5b8a2206627acc58f0bb93d3632286788fc74e2c5a293ff1561050e7ab87e3030e4ccc0a18f590136403c80884b51f16402c7a68beb174606ac1d983af19e20c7c68a4f4d83463e927a4c1ab07660ed41004b8d870a066a3f1d333171a3d747ac8f491ebe14943f1814320223d342e18d4d0bbe35149f88f629eab00d42ac47e3a666050c7ac90110fc63d247b094071ebd1f8e7aa933302863d6480887e327aa3d6c25a8d451efe411429790469eff3e442918f989eb73e3c81c8fab271640c40d18d4d27fe2e923f1d0111f161f8c9fb4f55a666050c7ac9011171a3d247a68f611eaa3d7c7ae863500c214942e1840510b222042b34b8da666050c7ac9011201e3e2c3f1d04520251f767c48faa828703fc7ac901128363dfc0c18187266640947ad8f8d00ae3ea40d19021171a08b40338649279a4d9499682e705c2408c25a902f1f02410408380350586050c08e87dd0fc5408e5ac832917092e367bf818703064ccc8108f8d1eb63ea40d190250072026c0439023171a4dfe25a900e971b40945c6864526fd2e368108f8d1eb63ea40d18311171a06b42c6851ca0474cb42f985f50c86191481f8311171a06b49ff858d28454086811841b2041508e5c681ab06ca0d741d7811705b6008c05d942309a2333c681831b1801508e5fa832b1a3d2e365c6832316b150861ae819aa83f1c043394fa99f52106c7d5541d991e050463853518c8a4d429e6c0670c924f32a0dc0ff27e6506630e8039282f031c1fc53f3a6664fcc8085415838e193c9b28023055e045aa09c1ab28230d741e05319a632402a7c6cf8f08363e32a07c0310c664faca06d3430809502e28c859309554fc604d93f0a81312ac963c58f0bb1411625a85251a8940c629285272085212e438884a9eff4b1c03488df1efe40c42189044a80f3d7402f85250c66101442c88810ace170c7a6540187f2189c28d53ff8b7206b27c4cfad0a4a3e229fbd03b20724fa63b89022a71740e42e18faaa07f12dc25a903ea66701a492b521f80d2237a8f7c47d015940ce1d891eea0570dac18a45e187d217842014f5b9eba106c7ad4f59a71e3d62813d21f27e940969c5903b086240ba7bfc43b085e40ca7acc06520224ccc92b8f7f204e028c997817b204a3d648118fa70b86108c25a8d470bbe4fc481593a50cf6215c8efc6e727ed409e11a900a9eff019492b933320224fa4051932f02f605d48ef90251eb2409c8118fa71efe170c02d8633096a100c42a8857245221c41f584df09b64084377848126da40a29f4c06527fe500492b93e9202150169fa8609006a22a4a01d2292781500604d8b2ea7ff0194808925727e54ff61b0819aa7f7158459853f98c66100a9fbc87109bd4fd63048662a7e7403c2129014a7df4af426f53eda6824d3a999d3331f494fae24387faa717109420d9032a6db188c1fc5333862e0194808925726da4cbc9c5933327de177c9f993ed27e24faa9f9d3df0cf54fbe92b93ef27d34fa480753f18e0219ea9f7cd470b86404a99ac3ad24294cce80893351a8a2fac98c924d201e4ccc80953ed97d60cac68a53eb9ec63d7425b903ea7174044807842320254d2e05b8022a66b4d2c99a536d80ca40449b6809b2716) (q (ReplayFast.packedGroup 6 0x6a417c87eb905a1faaa56c62707f152ae32782028b9b13242e654a9841e4162a53c1fb294b039c14b54a381ee09caa50c7a309ea177aa4fc7430f39526e062949aa93b233c90c549b832e09cc136812d292d52662d980d70351525e31281e4a92b0b2441288d50f0d524e27e8552a923031490e548f83d60bdaa46c2a30e8a07ac17b882d11c6517aa45c5df0a1313d428454898e861d1467954878b6e15c42ed548588f212faa41d2c70959520609b82de8ee7197c3b9547f8d8e4842a3ec6c70d8a31faa3dc6c5165d51e646c947790ca1712a21c38f288551d635780c904e54846908879ea8e716e48e1530da61a097a74cc74d05463a62a38c3a707522dd2a37c38728c5515e1da94568b9715842e5546d87521e74a35d19f034d51a6328840e90d321a425d54678b6211e476952178da61e7a25ec5b302820ff425e81a8a2ab23848a4d1a524311426284838328853b4e3cf8869097d142690b85089d6747ec3c34c93a3f6517a62fc83711cd314e40f88e68a133b4c27584f118be1e9c1c387930f2a188435b85f70bde1a0c34094630a12341467b877b0eaa51442078d090e86324a284cc5f0f4e51447698c5f070e1e9c3c987950c4213ac35b85ef0bee1d541d194630d0213c42078509192e315c6b78cd70da609142d8837b05461d1475945099da6317c1c387a70f261e5431084eb0d6e17bc2fb87550746518c34086830e4a1dec27885ad0e9a14244108c53192632fc6208c8528ce0dec15182451d673acc74cc8450f41324e74c8c9298a7314c668837b05460c74164811903353a6636983fd22a914263a685ad1da6317c1c387a70f261e5431084eb0d6e17bc2fb87550746518c27886830ef646743d094670a12324e8a48c928a131d342d683a3233a1e843698c5319a209141bd82a30ac620c474c85cf0a11519e6a486d31909518e1d683caa2930ff428485cf0ac64522284c5db0a121662955c3fd0a6d317e76984eb18be4aac67f8d5d199235ac2d89462a8cb04645c6546387460dec151831d0e5a517c4708823234a0b1c3c387850b0a09641ad52aba5560e141e08b54a8b31d343ce52ab98be516434d859f08f2130c1c292ab033951862d8945f874651763a2879ca8b7163428b5459870a0f045a354518b6e5142a2bc0e925fd51562bb85daa8a70cfc1e654518ad2176a62fced309d6312c6158c5318be307c2cf85b107461d148fe9218a89f03a414e486b8c92080a40ec81d10d53b4e1d58ed32429513604d80f8a89721ec47350498ca2104a769c4f109d63b4ca2487a7232e0cd419983c528864122955c0af288a4a328bdc83711b1412635c8b0b167e2b3c5aa92ab15ca1cb40e7869b22f6412431481e0a8930eac917544788fe1662a22c8d710c6124aa21c0c503395106024936ca32f0eac1969196a87f011c0ef4ed3875613c47699214a87b04fc39e830e9f3707cc14b4ed3866619ea762c07324ad3b0e7cd8ec500c2017c7614ec59f363b4c02e8ec49f37014402980551f3550ee029842b0c82214e040885308094be60ba92f8a873187ca1bc03d03c5487e22a921ea263186c30e9130a35701ac8d554358c8207b27a4c06d1e91212603783128ab321242ac54338c56115c459486d80da21b2a18c83110420b22a17c831101a098aa16c04303c550ae9a192d0a8531c0c0b854278c2e3ea2a12c00b03c9508e023862905b20792a0fcb47098e2d42a0dc8770a6150660158609280701fca0187c4a80f0eac8f948af8c6610b4014860b115d4fde11193ba915f22bc03f453d8a7a14ec2cc47fd8ffa075a9f9c38f03354c1e31786ed09664c1a9f8c61d08b222ce02288b2a7d70b4c0f253cd85824f329f4c07324bd4f9e30b83e8a703191c9c053cd8c2a075a9dec639004a12cc95d53b38c8e0b929d2c61d08ba19e29cdc2eb17bd4e2e31d805304fa01fc96281eca713118c33d5381889a0b929bfc65504094dde31c8055004a12cc201885300f94ce603380a2a62b0eac8cc5307a672100a957c05d05d607ba956c5e524a94a660a68116a4f301940bd80a2a4eb187c0f1523985a6065a919c51923bf16342ec504d8a4a108c202504b8c86507a3fec7fd0fbe0472823c62b03c9410e422879aa04f18ac0f15023807a077a7dad26303ad3ece034939a9f5b0e2c0cd4fa9806e4f027d3c7c50f86498c8de81d7254207b40f7837b057609141cf835b1f2f20ac17c4f9380a6085c9db4f918d5e1c427a4c2930c9e492a436c29326291f968138f888fc7017c9de47dd8ca649e2001c0031ead1f6619a83c68bc30eac1e441478062121c0a3454f8b8e1ee4449414789ba21bc4369229254e17820a1c6ed2031037e128860081bb037c00380dc80073e94001814727aa08a43f19011096a019c0a184190a9e192493d820504ee3ea22a7c003028e4f5411487e300ce050c20c87e5030e404480e805b096a18f420188570fb2153c7a487dd1f153e3e3a18b428a9f0c0c100801504ee153a3f2d01300063e3c80a47dd834614bc5da41478fc6404425a83fb0006019c0e38143028e3e9c3f28469045a19247d6820526ca1dbc3b483b11f663ed430d871f249a4e043ee8a7c8fcb3e9c7d787670eda3ed49d98fb2828f40443f1800300ce050c20c9023208611a4324820526ca09dc173904b0e7a49347c986bf202612d4805805b0ede) (ReplayFast.packedGroup 6 0x538e27a87ac907b471c41e549f91c61e7269ec12f193d20f68c5883c995b031c90e4c9f8726066a5f1d4cf10bd20f618b8c9f066e20f46499443185a32b468e8be30e5a0dfc69e950f282f54146894d3d839e1cb41bf88d511ae20944099517058e04641ac8199015e099434d80c71a2520f618b8b7528860e6c0b6883d1a7a355c27a953f1aa216d4a4f52efa31e1e7269ecb750736510c69e8c41182a13d4a9f8c3d0b6a1d0c3ce88e1234a48642cf813123a630e269ecb7507360ee45ba839b1072467469e8cbf09ea15dca9f85d929c632ea69ec83b234a1cb4a878d3d2a0a350269ec4f50aee17642c681310a3614640cc80450c4e505a41ed44316ea0e6c64f8337062e324c373816d107a54bc62183b9107e22ec69e929d8aee4c2a69ec4c309d654a437c483d8dce05b41dc883b107a46943de8d3d178e305432f92190e5a1de42cf855d187213ac9854d3d8dce05b43498785026215dc39281992616147c977953c993f324c5ba9443193e34f4a7e816d07360c5c2bb930b098613ac35c953b2a7a308c60a8c3918760a8c39686910b3e11e494e949511ae04644318199015e124aa9ec4c30d260ee441d883f234a22ec3c286f90ed642f2a9dcc431a86541c6a554fda8862dd46498c9f1a7a05b41cd8c41197e355ca7e8d4109d6031c98581850331474e06381989a7b327c6168cad19c20a8c1d08d1b1a3a1a4c1bf8317032a1cb494e88cf11aa235c4188825117615dc121824505924c2c63c81190986066c37a835d0d7e0a7406894af1a2e16dc3d685da993f0c5c1a1809b09ea040408180d1018e54f40b6953f2a76327c6608d512a7233e264fc39b1a7a32ec64f85af0282474ca2f4d3d87361cb469e8cf319de16bc3a191fd2a1d34f61cd82a3295e53f469e553f8b6e15c42ec553d985a32b468e8ce11a260dfc39685b528be47eca87553b9846305461e9539854652baa9bc59d243154d609095338a0a045aa98c3870f2954be32f8bf2aa5b0e1c3d383caa4a716d41d4874d24a5324ea8e8c92aa57197c8bf51b1875246c2a94c6951a8554761c283c0aa331eac1e651b3874a46caa8bc37b039e0ca416551c9825e065a40ec4d5242112fe06b8283103a12fa649cb752886324c8e455018f4e1e52a3ec59f0f1150be122942e908b1d1415188450f3951ee0fa81fb068d324e6498b332a362cb426a8adb0d2a16a41d4947b2421324e56d8c9328fa2cda649d51b165a167c2da8c92a8fb0ea41c387a728c62cbca3e8aef2402091406b91b6a4a705043d091d3a33e06a28e4d44316ea47241c28adb166a1ea4a318b2f15de16cc06b83a90da609148db87a9165e518c90b8aeea3932ccc0ca85a915b62cd41c283a92a362cb42cd8c93166e1e943c99463079a0f2c0cd8aef05ae0eac1228b0116220deca8b82a31089324e34d837f070a1e2446788d511ae4674412881328be2c441d59197078e2c0418b83330e5a2b140e782cb058e04641ac8197015e09925c0c0d124a5206e40d828283c318940f0481b8fde206a5bad501172a2dd45d48b81062e324a5c0cb751752510c5b29519175654045ca8aad23a62e9c5c085a72392233c8ce945f171651961d59214a3932dd45d49501172a510ca8c8bab23a62e9c2ce921923912e062ce837f06760cfc19a8b8116ae2e2c15181cf0e5a4864907d20f058d474e5568b6506fe1ea49ef833b067e0cd45c08b5717160a8c0e7872d058e2084412919d11aa543c5d084e90bba1684a2f4c9399264f7c5d34c93a8862d94a8c8bab06fe54045ca859d2a3a2e841c2869b078e0eac2d3878919262e2a5bad44316ca54645d59501172a2dd48e98b8106762ab28e9c3170d260dfc396878511aa235c41288132a522d5c1998b8b28ca474aa94c1cf04be54961ac82c6a8e304640cb4b75aa322eaca218b650d260dfca808b9528e20f1c1d683ab17162dd447091a52a4a1e225bac74516e951c6a80838517292dd65ba94710d8e1e6aa93c1f3053154962cf819d018e2e82a91c72d253954863d283ccaa3f18a43128796aa3b54045ca951b818e4882a8cd501172a0e1c1e08aacaa2f169ca2e5515848a098aa89c0af243954460e782c6aa1f1a6c2cf878aaa1b0e4c3ca54f98b3e4a32408c37729f220ec1dc835506a6098c1648825102153e6912882329f1542e0f98337046d542623c8492aa0f1a54a7a5501955a510c5b283c107264724a808ba12a0b031ca81c131033154065d5839d29ff0ddca7ec69b239d53ee2db85dca9f3098c1ac82c8a9ef188404254f5873a1b14a79c5b1242153c628985dea93f0ee441c919d293d53be0fd92fa8d471aa43518600a9db024408154eb873a53a62d6949ea9cf1d0ca72c39d0f39538e2d0949ea9c30c9446847d987561f62a6fc3ab079552ce39694b2a9bb0ccc1e354db8cbe1be2a6cd19d29af169ca2f424b871e03140cb8121025a021c04d824b293553562d7919d29a70ea4a4f54d188f23452060c4eb0bb102e606080b8a99f46748d7c5b3075246baa66c3250771532e363879e817302e401154c985520b7aa63c58f0959531640f88d891131d1c44451dba3b61e1aa61c8cf233a53062da945ea97f0ee441c919d28b952f61dc94bba39a1e22a5cc6c5242152de8bd848ca96b11e424654b385465252a58c1e905ed52561be9494a95f0e842d781410e8e)))) (q (q (ReplayFast.packedGroup 6 0x2f82b07c32b159958360b181aeac171a041374a93815e554206fc36b06c2037a047c1f5011e08f2075c0eb00451c8e0918022855b0ab43914a9195222a4c30056098d263122b03c2ab0045206e94983a5103558161f7846e81bf47b406f8370a6b701b49ad56038bd217943ac536b88ea4dac235560180ce0802affc35904fd57f61f784a8859b0b341b855fb8d263f0a8eec39723b957e63e083baabef15e4aa355f58736069aaf9c8132aa157c60a085af034951f6348947cabdf093c7cd4815906e2052adfc24904dd56c636b86d90c0112f61d084bca8ff0e9ca3f424babae092a0a3c41b028d4ae621292b8ab4b18d4ad2558b80a6562a983c425260d1f9621887e4a81f1094a0754cb874e532a30ac6152b7d561602a95b0a82f13f4a0b555981ce5562ab7c4c72add51b60139584a7f716d4a364f9388823e4a9bbc42726ed413602f904c915f087445744fb8aca4fea153c3d909f5070e0e182a6abbb16d4aee5459874651629f3c03727cd50d60309434a26318648985355886e4d5297cc06525f1543e1bf950e8fbb15143ee531b87ba4c6a450c05f114157b61d792feabd70de48e742698c4a09a2813c04b204d54061c39500a87308cca1c4f6188c23d8220ac07508294c260259308abcf0ea48d0919d2bcd57a61d79564abcf16d4aee81a50e7a04fc2aa55e58b3613542e45525aa4a0972a2ac5b928a952e62d384cf2971578e0cd819d014e48faaf0c8db2bbf1f048b255dd87521e7297dc1f325f551662d694588baf13a42eb55db8b6a46848ce81a505de1e72aecc5a70b8d575e06291c883ef07dc36c920ca50f4a1c0d255d5a33a1e7c3cd858705e220c208ec36706ba09ba016c0a5005a0472a68c0c529a1574e2d485c92506224435f91a125d203440d3522b8f4a48aaae8c5c72b9f49fc3ce4f9b87623e6aae6c15107660c2aae5c1b110790bf629487b884d3010c13481e685f70bf41a982fa841308240d755c986a221caae3c065021a05d40b755c58a821d5aae1c78d2b8317543d555bf858a075a95cc061260d07b695c81ecab7b0cfc11b48bd80c222f296ac64100c246f496a52d380324b4aac9c4592b254aee25992baab7718241f455b9888656da91ad2350f1156de2509264ab6b010cada40b38c3202caadac62504d2078aa0ec64526c12de613e84b9283a2de23fec615058a1ff2466c63f119956ce8df92a0ab63108420155af841e01faad6c63b0dda10c410887e4ab5716d40d355a9801603baad3c84b07d1569630282170cc5568e94995a1a3460eea9bfc07526fd4ef6409883ea51f109c9de411da51e0472a1dc52528755636311803f08b65632acfc5f90bd613cc27386b6ab3b119c33d559b813a19e23e7c4b3000f121c00340b38e0e19d2003c41b006213740a3886f000e1f3c05954cf8c9219d291ed23d0d6946368c694cf11214aee31c92ba8fa31f440595575808e55d2457c055115d4b5696a81ecab33015420255978d024b22acac3db07ba11c2ac9c6232b1956461828754ab1f188c22b958d89420fe2ac5c213010156262f786baab0f186438484630ce51fe63fc807aab0b014403d54298c8650a29b9c05126e5560e2a0830eab03027c338846eaaff0e6c1dd46a78892111c11d46a18d421a9c300557d8392071c14b557b8156029c2cc957986c6067223dd21d0082327a0b1c15d02c6008a1a7c4e50d5613f42b583ef069e145c23d9290aaef13f42b58518aaeb0b64aa75573849e0a72ab8c3db07be12a2ab7c59b2a111cde352869f0c011cce39987370c0155b61d985bb02ca06baab5c47508da191c91b5569876605440d555678b76054c0d655658b76054c0d75561874e1b4c8dc54f1876605840d5434f8cca102423542678b26163c2aa426184ce0d3c13054178ada551a649d11b1e3e108489d40858dfe02125bac1b511dd20f6a0b883d28862dd456d83770736324c9468b332ace2cb4a788b370d365592a78cb75282e20f4649928d166655845978393193e1e54aab868729e2130c27a94f51669558641e8b2f16ea505c41e8c93251a2ccc1cd944315b6559cab08b2caacf0ddc27580c7243a06740cc8b3707162c048e78687096212b428892c6aac32dd4a0b883d28862b6c1bb839b2ac255a459b9565aace04f4ab25569aac220f45ba941719264a3459987a32a5e2cd2ab3c3770736327c0cd8b37071655968e78b00aac707cc14d5561907a510c5ba8adb19264a3459986950d362cd43d18b36aabf0e2c057819caabb1444255555b8d0611faaacc08902014b1696281eeaaaf0e4c3c9467d871619f2aaac5b3075252e2a22c59f288a543aa0bcc93107a2c7a946c1b5163d20f66498b75288620f494681b52a0630fc1cd91c7197a031c69f94ff282d554e41d83b8aaa30ddca8a54a586c20d740fa94a4a82f462c6aa528da51a505aa68c09b02054a36616928d0d365342aa7c62903cd4a3694694d1a3163472946cd19185a5344946829f898e345214dc29f06ce0a6a946d28d0b36235c4318493015e540a946c59b251947261c591c8aa9b166ca3c928caa971aac25454d38b5e534aaa4d4c50f11551e0988518aa8b0ec4aa1c1f32a834f7414c553d8d2653d2a9dc6952a5f1324a7a483d992620f41e081310aee0e4c0c9819929fa00e4063858d263a52b428c55298f82162aa7ec5d90bb6) (ReplayFast.packedGroup 6 0x6723f3c5a9073617243f381a6927b254c49e94f912c9523e1cf948eae17168c29854458d360dfca224b81a33a468412483b11701047e269811eae130e7444e94e8901f545440794caad3b026c08042b9873216d41ba824529962384474922506b61f04b4e82b9077114d629a9218a9ef555ca7b950ca92f09cc0239496ae0f091413f548d86365232b82d4cb23f651f2b81d1fb0f115c06151835aadff4c5ca1f819685ff0dc417f8296adfb18a439d56fb8c4a079ab63d6c719b9032e065812d032d5be60e5801f002e05ac18a56f7847208dc050867283b7470c1a54097867a076c04b8236adeb489412e42f985460e8417c55ff83d60c8caff948eade70804b00807103115bc60689568a93b1d5c86e45878b0e5272066c12d01995ab60a596acaddf2274a2c56eda39a234274cc2451d315bae19a83ccadd30504ae6560d8b76583241ac34b21110a161d8828484af0dec12b82c1057220d2b73c1cf1f49587e349961eadcb0dd416456e38d2657aa066c0cd03315b861bc87888b0f0df413dd19d04f6161ca2f56dfa20e44149ce871f2d4d1c86328872086b709141bd835aadbb167c90c561f8e5a1e123c5c37d0f154bee1d881f3075216d497d961f06195a363c282bda44a0d6c15e825e81b30e1406c5609ac1235a462e86951af95826b4686912c115a36b468c5aa30f15e48c356db87220dc2174c66d05d15b6631286b2adaf13fc3ac56d58776463ca604ca7adaa329c65956d5864e0c7467456d383e60ec4b1856d185460b1a8f4c39d23d15b3eab2875685671df41598370ad9b46848ce8b80ad9716b42d88d6cad930dd4b5d54dd8756537213dc2a304f55b1e18c8d0ead8b0df4a3e472b8e56227ab61c1c5038e08e2b60c6e121ad410e8218c9b2d7f1b1464850438d8e410a8fac3af23e95af61d78383079509ee3a2827aad770e74b5756b990725ade8ce94e8a9631d141d1831d054606542da95dd27f6211447180d1048620b4a5882968e5f14940d247298e521cbc2f156b58c8e1802653c321194d596606883b32cb15ace1d7922aad630aec12e5541876207cc19996b10fde239caee91b10e7a1afcaa056b186660ea42da95ab034a034409f8f9b06d64beab57c32707755ab615792fa9d330e7c36385ad1d31466e0f983af233557361d1874d25c6516241ac83511b61e1291ec621247901b6ab4815100da5732a1ec2af06e10d5630f81e4850b46848ce943d06d62e02140c28506aa0a02b55d1fb29d15aa61cb83ba97030ea45c055f1874257c2b53c5e50e75411e8aa94c08fd7012c82342f9828216bc17c87eb03495a9630d873aad470f841ed8516ac931d14b2456a1875a48aab4fc39d24015a761bb825ead370ddc13146e3872e1d142d886e2ad331d5c88356978b6a0ea40d25695871a1ce43cb55ab875256aab35c38b2cd559a6b34803d05b559ae097966b23915a4eb088b26ad2312448bd94f8ad1f491c0cd4ed9842a3b62b46c69b1acd14d62c08534ad1710242395689849e02f48f7425984b21e12a38c0af28e15a1e1ce85b10776463ca2f56858d7e034414d56838bee17bc3ac568187de1462b3cd679119d59fe038829aa9df07eca77806b053551ae8d883a90b6a51aab34c2db2cd2078a95fc77f257d59f61f78516acf717bc35a5679a33a59e435f91b0acf30e840ca91a1233a56ac17980d11062090c14e416182c2056c0115677acea01c414b42f3874616d4aee82f3034959d614e82972ce7193c9b24fc18e0e1d7c7e05655acaa555a9ded3bd2cdd512ea258530ace314142cc566f86ee0ef2b36d1fb2c7559aeb34942d05b550f62da83a923424674a1e566985b618a416f56678d723f0ab32c3b30619598e47387a0acb7596c3c455d5874e205caea5661873a0ef213dc39f233a20a413d8830a7cf12149f3565f874e0a0e3638282acbb1e941e4565b8afe1e7ab2cc5bb02ca06ca82cc21b20b101b6036830eacaf165428c565585ae327a943c5af250d594664f82d70f2d52a6b28901529523b92b28d651042e08748024ed38b623b4ab07c15529dd4cf6b078b269f8b3f2499e8fc4aca73bbc830820f203d594676482111da1593e2f985f90db5587e39e813f2c3d59363d286ad2a19592e3629002ac931d0c6835647883e3c32b18c3a92c6159160d7806b0361590e467919d28b13d3e7dc8f4f04fa3f12b20cd8d1c66087c71e42e98cce180213cc2e904f158fe3d78ffa80db194c0368204ac7b19143aa561d8b5e0ea4a2c81412c3958ee1d394e8a0871b4c6b84279873e0bb413c9042a013419c76c8219201158e6032816eac6f20b417d563184920a5c90680d10d7e58c4ad5563580ce4d92b19d0bf21761ba485e5631a33e46c2b17c5ad299558b609f83148913167c2448788ac570de43c3479b8dc23f1213dc27b0f3558a639e86bf0f41589e0ec8270ac4b1a1c13153bda77a554290bc5b1242d588e031806b031558860bf81ae823f197437c411babf223a2002c11f000a046ab0fd5dd2c3b467c0d2543dabba50f40d256078396581ab0dc1fd2419576e1ce95da970346c45c095aaabab575413f55db919e236caed95f8a7af053c9eb56198d26091412f561782924e9ab0ac56d09fa4c7213dc35904f60bda076c573032103ae07680eaaaef0fbcabb5613824e04e4011561186422c625f0c32b0642)) (q (ReplayFast.packedGroup 6 0x2862b1ec36306d21dec817c3c70f5937ce70f8de51c9a228c72d4df18b2216541ee855b06da0da41858a0f14ae1d3472d8e2f05d637ca6edcddb1b2e39d42108e649bb7376c6c8842b1cbd376e20e84371b2508ce3be963c844b082c112822f205e106411997c32f9241246ed4de9afb239942188e829bb7376c1b68369061616442ca85530ead376e01e836306da0a446f4862b0a1e144416f81e71bb65f6c7264ddb852237a4288850f2f4e0db41b4830b08320dbc1b184250eae14846ed979d1c9e1a1cbdc4ddb8eda38b46ed93251be137a6bd3836d06d20c2c6f4841f1bce3884725876d0eae39b429093250a26373a6f4d7a706da0da41858e4d1c4637a43ab8521264a37443b685131cf95f26119902f045e5f34be497df2fc25f8c3b38e4cafc7107cbe957e19cfe107c73757df8a1e5e8ebd18e5b2fbb1db475c57a38ece5e8abedc76d1cf95f36be1902f083216442ca97cd0aaa4ccabecc43508763982be6c233205e08bc1b197cd2fae10c4be9851103355f5e74697d58ece393abe9ce6f2fa31d9c72557cd845e08cc1b18369078e5f3427a875b2f8d5f361b18369078e1dec3d697c79cba1d9c75e57c3a05e1064be197c72f97150c76257a1af4a5e82be3c22f205e1064be193ab04665e84be1902f083208bc9d597a504655f0e119902f045e0894be197cb2f8e39d421d8e72af9740bc11997cd083218ac1b188b303395f0ebe197cd0a8a1444be557cd9c6a107c71b57c386d20db4be1830d2b8e5f240be80152f965f34be7d7cf084a10c472f57cf9ce6107c73057cd8b220da407a81b0af97106401e836f06c60db431583f90a1e0b7c0f380c904e61a1cac68e37084a3a343b3979caf9338dc21497a1af423942be1d7c31c6e5f1e2148e3aaf8b1dc473a57c39c6e10643be841f084a1d4c01e817d0bca15f471a8e3909d60fe2bdcc8b304e508ce1198e3ca05f08cc8178e3caf5f1654bd7502faf7208bc112820b205d5f06bc48df8af7f39340308e1e8f071c943438782af7b1d9c3b28e50a05f46f48178e1caf7738cc3b38e46a05f38cc8178de30ece391c3b88e3b0522151471b90090ead5ee61178233108e38f4719876d1c861dc471d850f1c6a18249e08513006a372abdbce410dda38e2bdac6ed1c6e5ece3268e40af631dfc3be81c507b618ac300460d8c1a12141f257af8c52145abd6c2770dc95eae3b38e6eaf531d9c75a57a78c6618d471157a58ee21d9472d57a38ebe3962bcfd79f2f431d9c74d579f8a1e1d9c75c579d9caa5634727579b9d26563474157999cee399c2108d98af2f18243038e6cab4f121430795a709c15dce1c39772a353189c8d442098606082291ac4d50d2248d2bcac6430c9e08ea203c05f0a5e101abc9c6430e0219da0f6c63503d9598e2da83a725261b4c3f79662af23510c8ec55d9873a1674aec578f8d8e4a0abc6c39b0b524a2abc5c37f0d2648d2bc4c1af10795aa619096a8af0f16e41d781aeaf0700ac30793c0af035e04bc18f1a8a97152ca34500985ce4d3a767d009042608347675785a18642ac20e909aaf07445c21b914aaf035e04796842122555e0620e842b1e155dfe06384b0aefb0834830577b85ce46f49a755af805256ba966c64125995de631c87b6a5df0b048905065873a16b49779660a0531b145a450078b26145a76bd0071d9a3bdc1068ed6a00f40a410c8213200d40a6814820f20c95dde42783ecab9f169cae75775819209c23ffc037279a1ffc1f6560d875e5832bb9c7a70f2546a62b491a8abb30de4aec95d11126226c8d287c12c561d8c1dd548185520cc4a405771918e58aabb7c8bb11295db618c83b8aed716fc3d957698c8e103abb3c3272e115abe1ba96aeaecb168c2b085c6ae9f0ea40d445378e8614daa12c3a72ba1080eba78439085a422a100c20304021794a12519b8666466aae1c70b2b855ab619b96acad97169cb655617824a585a90bc3a7242d18560198614aec700a48084fa780663e9aae9c3a92ba554961bd9524aa930de4aa4484587462112a4dc38f293520060308800a46b167491a576185a63eb2b03c38b2c26581c1714c6d874631b2940c5a72502171ab87ceff08623ca27b5cf6b2e1e415abafc37f0f0d5d760da8908aeb71d4c188529982464a62baccee1041e4152babd08d1dc2108484e5755ae3e19e2ba9c6550c015d469268550ae9f424421090a0ae735cdc77f97391e515d367728edd083e3b7aba5c5930a35573eae785c8ae93169ca72436586ca0d7416e57478b4e0e74945573b838a5ceaba2c57908e50b36a5482cd1c7a3634ba1c2171c395d061ce9282ae7f10e488c573d87c217f42f987550aa15cdeb9b912708424512b9dc1c904dd5ce620f8f0eae6f10b421c910aacc30de4b3057358c4a1aeab99c13f0aad4a662829298ae63186c30f82dcae5f0e34b28572d871a1ccc3cb55d18b4e5742b95d01320ae083c77157298eb61662b93cf4f1f7e275426889d0a30f0cf409b9186ae3f0714b8f57258aca345a155c0c3004504ae155812aae4717b42fd86baae431894a1b529985564a62ac4c5e52b115c7e0e382368e4744e48ad842d1e390b4601d872301450b3616882ccae3b18bc331571b841a3e92b8cc59d0b362ecab8bc37706f22712b8ac4d12a995c4e2ce859b1a4d5c460348100ae1f09f485f570d818e) (q (ReplayFast.packedGroup 6 0x38fa6f3d3691151214e3bf877d07ba5d4a16cce4b1cce1db4736422590a60894bda8d911bce07741138d990c66088c6c7820b0efa1dec3b68d9f1b465bf416c963d1b0a1b9ca0257b583ba089c11288531b32088c6c797b10ca65f6a6f3c1dd044e08944298d9907f6088c1b1836d083e4ac42148d911b2a5ed46cb485387f607741118227044a0d8c1b68de710a610ac21397991d223a14bdac50f0a220b7cbf7579f86c60da49e5c5d5078e1d6a91cc77f0c9e1b9436d82931b8612d474287051d4d214e0ee82271bce1dfc3be88530c5a18f431c8ea51d421d540f986e490a7077411382231bce394c02a820b247218a43158ea31cce1d8c0158852a473077411382231bce394c02a820b2472399c01593cb1d461d8c429cea52b1e148442953cb80560774113820b0efe1df43bd96fd03b202043e292292f060f9c74f84810d7548e60ee82270446394cbd8865327963a926f3c1dd1bce5ec432992390eda1dc4bcf53318dda390291cc1dd1bce5ec432982232fb2396a6f3c42d0c6601540ee82230416379c725933124724fd2998c02b2661379ebda8de6af9b1514ac757b580aa082cbd5cec327631f149b4d2292fd1379e216863304164da4acc852103ba10b49d88de72f561df432983090eb94ec6290877d11424ec4737558f8efa4ec291cc6e72f9907760ee8e1c9c5f48e471297eb1c5a4ed43af8e2ea76b1df4118523987ba1dfc2cb8591038a1d9471787210c5248e2959c59107b60714315877f0b2e1c8471797eb0ebe38b291cc76b1c590f2620f8f5483bb08940ee8d8c846319442a0875283bb08c40ee91bd114e48e410583c9085a014c31a97eb1c861d7cbf384071c8d48e60ee91bd114e200c91482310c6a0f24105877d0ef648e49da97b52b1e5ec431583db0efe165c2c881c52566181c73e8e970e421d9475c53b5a76a5ed6bf597972f6a5fc6736876b1cc95fa630497b588724d5a9dac77d0ef6563cbda93b5088638dabdad5b91cfa4fb63b58e74a76b18ac1b783630b2a22cc28d827327d948e60ee91bd114e08c431a83c904160d8c0e297eb276a0f6c31597b12b8a4accbf79433247157163038e42a5674acc21f97b50cc54ace3bf85970b2239cc745872125654ed60ee88070f9608c410595c5276a10fc21c8e60a76b38d402993b4ab8b0f24bf581dd100e1f2c029823104163b0c3bd8e5f1cda1d7c7388e6f0baa571419987ae83bb08c41e497e9087e110421c842d1c765facbf881dd1c6a0f6c0e297f2afeb1d7c75a57f38efe165c2c88e371c861c8495a57f19c6a38e4bf7d30910b7012c1b7836310b55fa610583c904625fa4bf6c63500a607bc173877d1c6a5fac72197ed0ebe1dac7238e3b0eaa5714bf38e36afdb1824454922926ad5fae3be877b2b1d5fa611883c904161dfc2cb877d0b221dec0e283db0c565f943908e470ebe5fa2bf2d7e52f6218d4029877d0ef638dcbf397e9ab1e390abf3c77b0c0e1d7c3b586631c8e38ec373864b1c9239043d593070baa38e2bf2c8ad0f96020abcec7c3254e4d1c966526b80d649aaac7c2d52df908c61e482311c794fb6169930899e71dfc1b783690c9a212414b86e490b750ccac78272880f1df43a987550a420b9c9a043c98792089411f43c9afca38cc11283630b220da41b68595038a187cb5a84070cce1914334830d10b633cc2a8963d079215b48174cf3ac7a4fb467995938e863af29f6c7451d7940be5888321163d216e0e2861f2d6a5e7471b842b084e58f4025836f06c60db474e8e8f0a22143cac993f105be09cc9844407838a187cb5a97e51c66101c112877f0efa5ec43008e3710b610848178e4706da0da4186820b27da5f9c3388745141d5f9eb1e8e30a7db0bb43a19340a05f216c210820b0efa0d8c1b4877b0ea61d54290815905ce4d044888671205e38c29a0d3ed2599216e105877d1c42190442d8e6f0ea61d54290854505ce376c9a793412b31216e710864104164d7c403885b00aa1d0c73884052c7a109c3868e60afcb08946c657e38a8a1d4ab5ac77f0efa0f74b5a57e18efe165c2c88e6f1cbe0f7439057dfab963802beec025004e3692bedc7671b415f663af97bd0a1e3962be6d63d1cb95f263bd95c12f795f0e3628c84af4f122c1f453cb8ec61da4751850f1d214c963bf92ce9d8710e49da4df180a60f743bf877d038a5ec430086291be25f743ae85410efa16442ca87550aa937c66f8877d1d4a399c751875d005602042a087c51d2248a49aa4df18efa37c47528e670eba10dc2a08e909be31df422084391cde496c7324dd9885a10e472f48a39d2210b46cb440786da0da41858225041616442ca823f046637c431686670cd2190c323855b080e58f475e44079d860dbc1b4829906da0c2c7198e37080e5e7445193cb1bc1228e17688a319ee37643638dee880f0dbc1b48299080e378471582ef0a5e37643638d08880f4b64403885b080e378a6ecc74318e5101e176852f080e342499287690d8a37642888e94af3b58f47408df39ce210846d14df1838a0db41b4830b044a08fc30f82330efe1df4bd88601047e16442ca83dd0ab60db41b4830b1be637c4bce97a71b4239fc2108e6eaf4f286417682f51bc95e766c58e23084238826f9c3dd06da0da4185820b083219c46f9963d1c6216442ca83dd0ab63af41768a198e86) (ReplayFast.packedGroup 6 0x148402f84049b1718cc1fd800503ba0da41b697bf1c3e101410b85211b1e1d5c9c4830a90bb00140ee859106d2087c10a885d1b1611949c497c090bb18a4002877f0efa071442e8da10ca6563c300856b0ada244242ec00503ba16441b4846527122156bc48dfc805b5fac72193eb1c8e38ec6e888551c7a00b470e83c98efa194cac8402dafd65e5c373800510ba1c2c6ea800503ba38d41e48dcb21e20b4ca1f85e5005a55e46c64dd58c6616441b4884724524a9c45492cd0cc6148410b87571b1a37f418384652f112176bf585952b1a147242ace3b1ba200143bf877d1bb656346ea863310aa1d4c3aa85210a8a0b9c1828de100c24ac496686dd10ba09dcbf34de19c4237246f08f5500be503242ace3b1bb6194c718864b0ca638ecbf580051ba2376cac68dd525620b9c3ab852110aa4b32958ce3b2fd6376ca518061000a4d7c9fc8855a5622152a51d2b110054d7e0308e3b2fd65e5c3198ddb000a07c4a51935f11524ac691492b0a9471b2475b535fa6be11946a48eb69bab399c6ea8f55108e46f495395b90c5a194c3258e271d42018496692d10a42528c3ab55b98efa1d4c3aa8521060a4b34713558d9ba200140ee90f105a60614a1f85e50c4a0d1c182802d1c7a368c7189579842e101a9afd35f0cc5528e17386d303e14fae9f597eb1ba238f43af8e42a7d737449f597bd1d214fae9f58dd12f3e3a9aa19c00503ba16441b4964108ca4e24bda53eb8ece38ca73bc75f1bb639da9d6c30d04264a8a9c4c03d08ca4cba9afcda3042e38c2958cebb1ce20f246ee50f1808e4faa73bd7eb1d2d39866c18e969bd31cf4be497c69bb71decae04dd98ec2390a6e8c8a308c616546c185169b5f084c9af4d8383ba508cb2b48a386c6228c079819c9a931b4c3638d48914716441b480050463572c6fe402d86de0d8ca514005883208c40168005114649946ed8d831b0e1f4c6f94d879b0e109c2108e609b0f365420d8d909b0700b420c88a324ca08c40028ddb1b26397c2198e730fa63a02451c005083207741b783631146409ca3a867a96f3109c71c48a3800a00b4118836306d2376c3ef88a316f20f2c3e9c5d50fa52de63bd8e810e1a1eb2451c1dd000a1f7c01682311bb6228c2749388914700b400287df1be61f4e3bd87d28fbf07742cb84ab2b6a12a23e9c70d0f5512b605a8d931ce610f473a40b5816a36542118d96816b109c2158e82800b12b4016823108320774bcc8d991cee409c3f592650856109c12a82b70902228c74294330a2236c46ea97dd016a00143ef87d2895b08c40168b79083212b49324b799bb2364c20f8d90895b033c0ee8363033604f4b7f440da56236542168e72805b08c471b82d1005a06ce71c841b1c6900b6168802d046210640ee90272f6249941b7806300ce01941b194751c6e10346f1859106d20dbc14b86e103660db42ca8e3d1b7a38747208645062a156c5bc440d884a38e2168c0f72af100b601e841903ba028c01685eb03c6575c0f242a19cee399c20d8e84805b10640ee803d01460dbc2cb836306da00b416882a1081a361c3f542a183ba1064118859706de00b416882a127520d8c0cd42d181ee03d4056402d83ba00f420c80a304620dbc1b1836906da16540e28023020a360c20680f701ea37a415b82d1022e05ec0a596692cea09ccb79958d1c7612b47118daf1b7e397c6e881bf00b20f4c01644ad883a38d2206c41903ba08c41b7859706c60a848139265019251d4256867b0d0e10348788e7308523a12878c43b084639da206ce751d221094bcd42a18542103473a841b1d051036217841d1ce50a8672f8e6108463992118c419046210340ee803d00d2028c1ee836f0b2e071415080f701ea02b40118de925324cca6f4c1dd06de0d8c0ef81e50c4a09ca6c1d32f2752045a150c419054208c42068d8303ba00f403480a321e237a40c382912fa543c620c82a1046210346c181dd007a01a4051925b07ba1dfc2cb83630b220db42ca81c50c561fac39081371b0e146c1e790f1255b10ec71d4d878a1e5fca6c1c1dd007a01a4051925b1cce409caeb87ea8463560c150843f0882077411890271b061d9c3af97d92fd63a2c42d8e969b0716441ee81c50efe165c315872103ba409c74d885b1d1908c63be8e6518e208c47374c718ece1d7c72597eb1cd910360e282a11b2218ac2c883dd0efe165c3908da10832496c6cc8c71081a3652638c43b1b2e143c365c75f1b3d10360ee90270c560dbc1b195b92f710a861ee877f06de165c3be859106d20db40e283d32b06182421c92ad10a61c84300862d0c9a5fdc026807300de01a42068d87062a0a846c18d8b1b42367417a827d037e31cc63881f10d961d249d657f7ab0610e49568419086a10c46c681c507ba07741b7859706da165401e81e31c764cbc9d48117004602e405680f51c715fce9d4818705bd4ab6ac184350872106431486250bca18241e982e5255a0134039807500d2361c6c58d971b36367c6c1863519e6367433f827d2fde4ed46d057ef837e1c6c17a85e32fcf20240f855839c7a496e0e2861f2d6910563be865124b508969cc95830829077611281dd1c6d089e0288ec283bb07140ee88530c52088c1138e3d1c661db472157db8efe1b9c37486db1c815ed6bc48e06aea739643b58e50adfb00ac81f53698c4a))))) (q (q (q (ReplayFast.packedGroup 6 0xc1492a9237089615525fac8531b91193e0038e3724b638f41ee877f0efa0714327864d0c021b6c31287051d5d25f69208cf2917b3ab43af93b521a1193e0e2864f117a4da442948bd800a16441b48e1d042e3634437c44f01ea08c2327c64f000e07143e7ce690c4a1d2e63897e08c9f193c1ee80050efe165c2c881c51c8238fc317862527ea1c843738e471bd239243b28e768c9f00140ee88a9245238fcada8dab006256ec24086890e16392201ac0071ce6496c7428035000e39cc92d8e8507ba1dfc2cb8591038a18a439097eb2fad051e3bf877b2e6900d6745875f0ed63a349da8e82800f001c6c8402d8efe4b6a003c77f000e00b432186db0e023922016c0071c6a051c2428487005a077401a95b50dfa36ea01ace35028e121471f402d805a1f7c3448e9f006a193a0a3ce3d005a1f7c0a38689000e0fec00281dd06de0d8c3278035015e09cc3a5803d2406078a3a5ce3f08de1bbc6a0464f8efe0dbc1b486db0dc2193c14b41479c7a001c0a386e7000a00d43a58dbc806b07744368dab1c3a00d410b80f11b191d2e25a8f8d07c9051e0038e35006a1d2c3738147000a07743be8e3f1c7a36f43078d8b10da211c70e92a7042e08549668d8d1c6614841e793d1256d1d2e00386fd1c91051e02d84b5028d001e720802d0fbe38d425980070e9600b43ef8e3f0d131dfc3bd96d8800f00b43ef8e350d121b9c3e78e3503ba56d400384dd890e36aa003ce3509660774ada802d0fbe1dfc3bd86250d7609540038609000a21bc1f4922909b9001e0038db090df0774ada80311b551376259800510de13723e7c02d0fbe38d438886898c3e12cc3bf877b0d121acc71f874b890a1bac6ae46898c3e00143bf877d038a1b9c3448485090e38fc0ee95b51b011a266ae8d3b14ca19943004035806a38d21f2c05b096a4fe21aacc711cdd00d601687df07aa00140ee877f0efa1dec0e28355006a0f94307874b0c3e1f3c2428be917fa26044be83e90c02211c31686430c8a19945fd86eb0d123ad439f87b68f9f1d2c30f83e50c1e0d5401a8119005a00140ee96572782211c42892a70f9a1f3c6ca803d08d24cbc7a68deb11423a323e7c05501011d2e1aa81190b2a1d2c314851c8e970f943078355006a00b43ef83d5000a07743bf877d0ef607143e788bd1d0a12145fe898112fa0fa45fd86890c02211c375862d237a3a843db92c90c96389c752874b269d22f63e783e5005a1f7c0ee8d91090a1bbc5fd47cf86aa001437387cf1c790f961aa802d0fbe00143bf877b07ca3a1c31286b30dce361474287cf8c6650121f2c3550232595c1aa8119005a1f7c00281dd0b2a147431497eb07ca1f3c2b5856917d22fbc2638bea8f9f00140ee87cf117a1d0c5f685751806131c5ff48bd8e862fda3eec74317fd1f3e31481dd0efe1dec3ee95b50d661aec3738255117a3a946dc90410f9e3ad245ed3511c791f7674f935121a10f963bf877b0c66501437386ed0d663abc72a8eab0f561d9c9f18f5d21a10d5601687df000a07742ca8dcb2846145c6c883550062121c5f4898107ce15ac2ba884724522fdc5fc91bd11521d0c3ee88bd07ca18cc3f284cf17e922f63bf877d0ef6071430f86010c8a199435990d08fbb00146da8da507cb3a94ac787572012389a1aacd9103ba372ca1185950a2e00b43ef80050efa1dec1aa88bd0fba1a1c2428be907ca15ac2ba922917ee22a43a18db51d4e3a943d593d10e2136d631986ef27e91f760ee87dd26d243c23eec1dd284636cc1aa8db52b6a1f726dace550eda3a7a6d9c1dd1d5a56d46db48bd8c12184c751435583ba508c0238355026e36946da88bd1b6656d43098eac9b6b00140ee8469158936ce00281dd117a56d46cd80550056500a6d2c61f000a07743bf877d0ef607142428be9130215ac2ba860117ee191433287430f563af26c8c02d1c71362e01897a69b0b1c1c7474d818e0e36ea45ec61f000a1dfc3bd8d811b6600ac35986fb257636d23eecdad1b6e1db46d8405f8ed6017a016c02d0aba360c016855d0b2a145a203c0f70339017e3b88e58805b00b43ee805f080e1db4728440780be1f740168407005a5e7a203c76d1cb9017e9f58dd11d4a3a44733802d000a1df42c8836906da101c2f287530eaa14842a28ded0616017c6cc84652f69017e02f8005005650cc04087c3254e1014200863924723a82203d3eb1ba23a940168e911cce1f7400281dd0efe1df40e28d85080e194cac78601286625ec2b988f2880f394c00281dd06d20db471384071b3211949c48ded061650cc9cd440780c200ac10984070c963a8445e8dc3268a46f49538899269e4b346f682e70a4205e49354d858e4a21762ca851c8fbb1f746e88e3c8fbb1f7430486052f2e399473495c31ce11f7600281dd0b220da442e88a9114e22b491487cb1cc21f7473693571b3e11949c497891c191f769f5800503ba071431494230fba36147378dcf1b1611946c88055276d362e95391bd0efe1df44bd86010ca6192c7108e6b25a21b4ca1a4d8583ba508c00293c12fd200d40188d8501ee369242ece610c6600140ee859106d2390ca1187dd0cc61b9c6ed8e711bba00d49e088510f9a21746d1846527125e24708485d80aa3b0a3eec1dd284618cc01693eb000a217472d8e4b1b9a00d49e08847254e362c3ee958f1bca) (ReplayFast.packedGroup 6 0xc1673d8eb50a463a52177ce371c8e148c71d4227800e000411384611c79089e000926503ba409c1b7836328ea19ec71e4007860a13741828e37038a00043158853079e4acc00097b10c9a4cc40ee87eb061e071431588530cb2001c2c883db0efe165c39083cf05aa0bbc316800500a6089c03f87cb115a571433143cf860a0f3c26ed5831c6d0f3e1828e37000218ac1ed877f0b2e16440e287212f750c161fd84c300025ec40ee87eb0c560f6c3bf877d0b2a0c1432492c9061e0f3c23984dd2c820b5401a44dd83ba000481384c324ca3e44002860726622fc21e7c30f00025ec418286530efe0f6c3be862b2592192426e96410c0e0f3c75a87671cad0f3e30380010a1e0f3a303c2ef03ba3a7c75095b5251e36c226ec1dd000218ac3f582d5061e1dfc1ed877d060a4b24bd886530c924adc17781dd1d3e3a84ada93771b610f3e02a82ef251e4c1c3038db2861f130c17781dd1b3656d4081430585de0004bd881dd060a363471f8e3d2b6a190c6d593771c810c161828d8d0cb20fec00097b10cae0bbc0ee87eb000a0154003830f06aa01fc0128dab2b6a38fa1aac7c32ef65e72187c2ef03ba38a471595b5251e36a2182c3051c3a077400087eb0cb2001cbd8864b07f6001472387672fca38ca113c659000218ac0ee8027044e56d48688dd70ece43c472a4227800218ac0ee80252fba43c4113430580025ec432581dd0fd636843b38d8f05aa1b2a177c1dd0002409c343836f06c609cc00081dd018a409a16cc3cf00690b3625a84b31b89089e6d88db90ece36b201ad0f10a35001e03c836f06d20b34b204001838a2ffc11388530c0601d432a800724b6000403c80350986001416c8e67005612141f488510f9a490491b84750a8637b4028807c85b307145ff822710a618a40ee9399000e496c0008079006a130c3ef800505b2121472182ef2c820c1495a42ef97d21d7c23a93b51c8d0b660e28bff044e214c314925b05b22ffc11381dd27320c141aa42279c6a00d4003800500022ffc92d8e3d0dde5bf491488a918e1001e71f8227006a0774ada84dd038a2ffc312925b000e1d2c73342279c6a2ffc92d8e3d000200ac03c8bff24b600d4261830f08ea1f7c00286090ff6211c91491bd11520bbc3a48689044e1b9cb8e474985de2ffc00087491c5218d402981ef05ce1d1420a90d08e932ffc0e288530c5222f2187c03509861f7c00281dd17d20bbe5ff925b0002071471e8e3f042e18944298e1c8003001c000925b1c6d00060008bfe828f12dc6df4001800238f40a38d8c844f0f743bf877d038a1894bd98600828f001c0e287cf044e0f7401a84c30fbe1df40e28d8305de1dac3b28ead1d721a240a386510d450bbe1ee877f0b2e16440e28e931d2e18943af87211d35089e01e803509861f7c00281dd0b220da41b6845305220c3c113932f2f124e642438ddf19de37e417a8e0e844f00f400281dd0b220da4229932f2f123824ada8da680030f74002877f0efa16540e2822705de0004750864d0c0218a428b859106d2114c42495cb1c0d0006002859106d20004735874908a62124bef4749838a1df43bf83dd0c9a180431497f0800300f40ee836906da00049cc8749061f01a4229829101464cbc0c3830e8e93071400097af10a5000601a803d07ba00140ee877f0efa0714720864d0c0218a40008e2d0e921dac712474980d2165422993a90a3900060348001042a390c719876b1c76114c327c1870145000631a864d0dde18143bf8663115248a481f80012f5a07b2177c22707ba1dfc3be81c51b32367432686010c52367c3af876b1b424ed46cb42279b1a001401a84c30fbe089c31486eb0d7e1a1c26185951c6a1c442428d4108a6145a113c03d006a1bac35f868709861f7c0ee8369038a214c0f18e350e2248342428c8b0da6357201ac03517fd0896726836906da19143248e7f275a388a01ad25b1c7a00d40038227044a397c73593250e0a39c2112c227006a0894003864f0e92364c72682ef2f891d263bf87488c9f1dfc32787498e92367432686db0e0a368a3a4c0050b220da422792c301ea572c705464fafd6001c6c98e7d27da0bbe00281dd0b220da49c484652f12380a112cbff044e00d43278605000a077411297eb05de3ac43a486e71d6e376c3b58e948e931d2471595a5115248a4bc14749a7320c14bfa42ef8efe193437286db04ee1b9c5fe9743000a38bc02981ec844b089c01a8749089625f42258659000a07741b4836d1cae087c437925d044a0c2c6f78e2b17be0bbc6f8486f8ca25ea23a4c3dd044e00d43bf877d038a1d2431686010c52017c728876d1cc11d2632c80792c82193c30280050e9248a445486632fb61944860474987ba1dfc3be81c51c8238ec32693550c0218a47214227806a193c3028659000a077433f86e90c5e21bc5ff8cf31c6a3634719964107a600ac6c08663245222b43e582271bc61d2471d876b07d6562c5fa8e428e93112c2a1897727562fb444f87491c8d2fd60ee81c50c52508c5fa4d818c5e1ba43028005038a22a433195a5043e387c42986291cb21dac920844b1ca133ce5ff886f0c9e1ba467988a7237a00146c68bfd1c3a085cbf64cf38c9e00146c68bfd18e3569470e4bff800e38da437c0071c6e00142c8836910dd2ff60ee85910b2a19549cc807527ee)) (q (ReplayFast.packedGroup 6 0x17cc1e88021003217f41608e5d1b1610642b58fa90ea6211c4278ebd237a4a9c31e871b1142221c6fa816f06060b9c718806103e24b4413b86cf0dca3ada6c5c77b080e1cb4530440787ba3a041ed8e7106c6106c6f984071d1d36161ef83e11d7616625ffd27f0b892fb62638a328fd70f741ed84f30fd525ee1ef83db2a951cbe4bd8bed09de177c2ec85b717da0f741ed897b09de11b43d487a317fe1cbc338809d124624341bc88f31b070cacb844bff813a24d25f6c97d1b0a13d44bdc72f0be617ac1ee83db12f619ca514c77b07be0f845ff497b89e21d9c23647cf819e1ad2397cd8312f60f741ed872f09e211aa397c97d0bf217cc1ef83e114ba28a43bd8a510db61b1439787cf17fe20f23e7cbed20051cbe4be8a5d14a21b142fc85f30db6432c41e87cf0e5e3fba514c97d1452297453081dd107a515c4e997910f5a1b1c2ef84c309d64a245254d8392fa362c0ee84f51b05362e1ee83db09de11aa4bdc97b1b160f324d7c9af14e61a6c4e149af8d221a4c4d74d8b92f6362c6c783c706d22fb26c7c36317d9362e4be83dd07b6362a4bdc97d07ba0f6c4bd8d8b88d636160ee8d83a19620f24bdc4f112f5360615196e892f725f42f985eb003200446c0833f06760cd44bd81e526ca4a9441e978702ee29f26c0c97d12213576494855f124533ce2b2892899170f7c1f0859918e31dec3d64be9a146403c12d8f3e94af0eb494d497d94ae322c2118c7112fa0f6c846497d94ae322c2148c7117d210642f985eb07b625f48484c8b87b631c41ee908a98e32fa452b841d086a10bc20c85f30bd60f7484e897d21412fa61ee83db2f0929f61ed83e10a31295e1ed8be914ae430c53e84190be617ac4be4bff8b7216625fec3b52ac929f65f483db14f92a0e25c8a8297eb1adca4886b297e318ec9574be987ba427a53ed0bb083e423a52bd0ad0836423a4bbd7370856110421b910c8ff710742148f008d9710d47884689876a06c20eec9770d1207742ba89770d1207742ec85b70ff507760ee85f90be629743e786cb0db629443628fee8f9f29742fc85f307ba1b6c52886c51fc51b2e0ee8a5d07be0f843e786cb0b311f3e2dc872e8d1325dc34485df1fe60f747f38dfd03ba0f7c1f085990b7215d4397ca51129a12d4259946a8d1337f44bb81dd07ba0f7c1ed83e10f521a2439785990b6e295c3e787431fb23fc45f48fe48d1325dc6fe86890f1a0f741ed846d08d6510ca1c46898f1a1ea437381dd0b7e0f741ed86890e5e11ac38387011fde3f5c7ff8fb1006e569a397c78d03ba0f741ef83e11452432c1ce8599129a16842db91b114ae1f3c47387430fde3fe43978fe48d130f747de83df07b60f845f88689096616642db87cf14fa1d0c7ec4bf183ba3efc5f4c3df07b612cc5288be90d0e12142548a6497d30f741ef83db07c216642e885b708d61f3c53e87070e8643424bbc4f509e207742fc85f314ba25dc5f68a510db6592a4bbc4f103ba2974365ca510bf217cc36d86c51c1507765f481dd07ba380c20f841b17be381a0eec6cb17d20f7c1f08bed27420f744bb8bdf03b92fb61ef83e10ba61662365cbe907ba3f9c45a841d0d963fea5f4c68907ba0f6c7008fdb1f9e108c3c68fd297bf3f2c20c85f30bd619cc3868fbe92fb1c343394977885e106c7ef48bd87ba0f6c45e8fcf084a3f5245ec41b08623f8245ac3dd07b63f6c20d8fe6914717cc2f5867290df10e4b23485ba33a485a365c6cb1c0a1e347f947fb8be617ac00c83db26d61d9cab547eb813a11b23efc3dd07b65602344c7df0d120f6c2e98e0123a91f7e1ed8fd08f9f17cc2fe87528f1b17448ea4767813e19d23a5c4c7013a245a3a4c917098e2472390c72114ca13545414721898e133c53946cb8baa173c70891d48d130f6c7ed4035896600d2180c30127a5195e2f285ef0d6d18b603388b48c57182c3314629870a518a303c5b90bb5080e101974c89bb1ce4a40445b86fe1a4c2ce8788879f0e14af14355a8e65b3a16fc6210f1a4c120eec1dd1fea3fa42128fde85ab17642c68227a80214620eec1dd1fd610a47ee41dd8876108c7f0405f879a0f1c1c387aa809742bc10d907a806b106ca1593e6800f1a0496f86b2800b0014603865d17dd001632f86611aa500060258007000a3a0c00097b103ba1fac02f8e4f05aa3a2c3b587610069017e3b48771006b3a343228e84800b0774000862b204e0dbc1b182df000200d402f81dd0fd60b54a1197b1000a116c22c8443044e000422c805f0ee238f2113cdcd1ca6363c72697a50ca6387c7c9821706a9017e02f84eb00be077401a94230096374c00087eb05aa3944bd8862d000a499422d8459088613bc6cb8e911cea1a24013821f00aa3a4c04086050f9622b4bd086630c961ba474a405f83ba000402590270ef6017c93284f3044d017e1b7836309461284139403580960774000862b0b2a00d402f42278f563a7202fc04b0002228c22c805f2ea6394a02fc00111461164025805f0096089a02fc76d00be3a5a113c2271d450b7eadb97b8844f1dbc748404b8002001c0ee902710b638e2003c00103ba1fac813804b06c60db42618007044e117c287851124ca0b7c0c380a300c6032407f42d99cf212cc755422785b2089c187ce330ee238ea10ace1d042a38ca16cc007000218ac0ee859505b1) (q (ReplayFast.packedGroup 6 0x3a2425c8dc0828f07941ee8e7b028e39ca482cd871ce6364c2198e5e8f9f1f3c35948ef899251fa17ec2fd2a36510c2fc85eb0d6e54044b485f30bfa48bc1b483ab23aa16dc3ae8a1921a10bf639781e50bf217ac49482fd23aa173ca218965111f1aec38947ebaeb2404215ad1fb29f1079615a81e4870336640bc41e587021afc47791b111c246943f5838103ca1de4b2784f52886259447c94f9122d1fae0f287790e5e593c3f583930f46066c28987928fd724d41c0c1e50ef215dc397417982f2361217ec36906c60f2a15ac1e50ef217e42f994570dc90a568ea836306de0004136428da09e084483f422f81de04020f2c1e50fd626bc2df964f0d7e0a544f8822f153e0a341da8a91056a16ec51c8d5d12210a364f4974125060ea44a4422f8bf217cc372964f135e0a544f881e50fd6169c1c086bf0bd60eb431487010dfa08bc14680e905f90a364f883dd07b636d42e28a3305190bf61c292d7075a169c2f58021003206ac9c9816f060e25345c69197233617148788891202246744478986840f0e0c103429583ca593c494829512190ad63f585a7135e1afc2e2889105fa46742dd89e914ad0a56b27892907a21fac4d786bf0b4e0e743cf88e710ca245c2cd97410b8a27a42dd894c851b17242e2883d0aba25f20f2c7eb070226bcb2786bf0bf217cc37289a501a203a4146829512a63efc8e381e5109e026c482883c83cb17cc2f580110bfa526c0f2901112ea48541c28335056a1d544b883710e8a3a324a9c5a7073a1e7c47387ef12ae5d04ad5859b12a5255e1ce83b7148e06d4a338956934b50441ed9417137125d64f68975039e26924dcc9af0be617e4372838101fe0404b4e89b9013a1fac2d385bf0b7a03141e889fd1c0a47524fec83d12fa15740c39215127926e600c83b52ad2559c0d596752b8e4ff23f5c381135e17e42f987eb0dca36dc0748d9b135e1d224c3c98713fa073c4dc47eb9b8a131c4ab8da71b8a134441e964f0d7e46c447091a51b4615e43f54da393d224a4a218da3126937166d389af148e547448b4da7935e369c6dbcdb714ca13445284db7898e132c5254da78b4e0e044d7964f0b7e1afc1ee83db0e96369c8d883a911ce4a043f7859b1b6e069c53285bd096a15ac23587012295369e4ab84c712a51d2e1ee83db0aba11b43f5874b123928e62ae87eb129928ce2ae846a945f144c16d4905ac9e0f741ed8da70e0244948a184211e4d156e1ee83db09a242bc846841f21390e0633e8dc485fb1afc4488893233a219c3cf879906ae0e745178a39146611e417e84ba865b0e04196416587ba0f8448289230b7605942ad4dc5ac9e1bfc38284c3135e1afc6e78dd11b8a24326e8c3852c9e1c142fc85f328c61b926e7d64f0dfe1c14a8685eb0bfa1cec6e4c3db07c204c428e4dc5922e166c2d3839d0f3e3714a8689349b8b24041be88e111ce469443287870b8a1c942ae96a2953f17e42f986e48d1303a43444a9181d206c24d7ca992c9d264eb8191b092cb0f7c1ed8a90927b25942ce85c511264694523893d2a9a06d44d24981a2d625a64d78a9f13921a5453c47d992d22604aa68992856b00842fe87d923e60ad2117c38f018a065c0818271242a08bc8784dc3aaae144c64f4a198e8a28626dfc00104dd36e61ee83db224a450c20f916694af4a048d88db8840f295c10393e09b7717e42f583932922327c35b85130f2d36e61ce89489b6f47543bd89f09b6b2244449919d234a46c449e4db380020dbc1b1826e96eb0de4a3e48bd917a0f741ed8fd11fba107c7f549e996ea24324b8c9e912e2073c4cf4db18b3a36b61bc978c83e30f6c0f88fda948f28bc0da895292cb25940da8a469b4f0f741ed8da71926107c6d4c42d1df9369e1ee83db221221bc89d4da587fa12ea6d1d4f911f1125e24b83ba9b43131c2e44d9f89e6366e04e810097db171451ed1491125283e355950c93e316742cd8a7893a72fb4517494d8ac2248a494c7a52aae1c94a8686ad193e18a408c922b079a03641ca83ab062e5954289897d125226a44e98a0f13e225341bd824505460654a184929909e1fac1a347798ef228f4a8e89289b3317ac2fe867d0e75365e3a290d09b2b031407f4a7d818a479a3bcc3b7125204c43bc8a7c9b231b4c7204d8f8e0e1e5a6c5c1cf201525ee276897a86a70c9c39683792432525446d83532bf1206e12280d710352a661ef83db09da2a4606384aa94db1324a844a59818e4d3250ec5bb2e79280e8e6957e93170e4c39d46cf873a1b3a2f0c393033d0cb619685e08ef328f42ae8c9f23a62a64536859f0ef22874190867d14061cb43a297708ef3327c54c91d314da167c33e8a3d153215742fc85f30bd60f742fe83db14061cec193872d243223543de87790cb2362c0c383371316198432f8a59152213cc2374d8b8cb20f741ed90eb21c6441420f87b514b213cc04e846e914351f434888d710c61242427c4f30fbd1b3e1ba96b92d75184e1bc91da87a31dec8ea41f187ba3f9c5ef841f1ff905e68ea836d06c60004b5181f10c2605e41ed83e10a3905e60008e1b07ba3a041b483db030605e40c28df31cba384416097890ae60f42309c2e3030a0b720f8d6a307b60f8428e813d03e20f442b5840713e10f462f985fd0ea6564c4fe41f18002386c0de83db1ce2184c1ee8e810bf2) (ReplayFast.packedGroup 6 0x15f40f189e90b7619f449483d10e7605e20f1c0190f6607920a3c011122101fe008891100fe1de4008897d19e615f40a381e283cb22d40f841e392fa006454c94431b86101c8ea8db70b4216ec49e81f0828f004403f897d0afa1de400c83df07c21ebc4bd8db72e520e4c64f85bb0a2627a43cb8bdf0e1622f203fc01100fe1e8c39781e509ea510c54c878d06c6067414a81e301e2051a14ac5f90bd61aec0f283dd14a226bc16c8e8683c70f741ed890480ff079427a872f0bf217aca218a991b86223a025cdc30e5d0046025807f00221cbc23484f103ca1c5427881e50e5e1e340f18147828e24720f1c7a30e5e174423484f103ca17e42f583df07b603c43888295245a1aea025c01109e21cbc2b7804b0e262472025c72f0032261a008c01905a61ecc03f82d3002200643bc87af12f613cc1ee83df07b60f84b94921d29221684078804b08d61c1c7df84f307b60b343a58a651fa612147fb404b803215747df82cd13a629944d9839d0b360ddc2c1401185a600643bc87af12f613cc03f809f03ca17cc2f583dd00220f7c2fe83e113d25ca490e94910e9216ec07881e314721d4c00190ad08d219f41a589011ee243e402590f521ce12e43ee42d380321de403f83dd0e4213cc16989e915321d24427846922c22534ab68a1c909f079438a42d389e60b4a390c07f013e17cc2f5867503ca24bc48e88f30d8a54aa03fc1e500fe1c843bc8923109e2434880892f0d8a2472486c67d1201213e00c84f3109e2a643a490fb11e60cac48649238e4200641ee83db0f661ebc2798393193e11bc23685131b1d240600c890d064e2402390c5750e5d1c4e2f985fd0ea625243a1892285a73fcc389891c80ff006403f81658cfa0d2a03fc019109e260403f892914521eb203fc981126a213c20c83dd13361de439084e708c601fc0b280c52b3e54344b4915282cb17e42f583dd243a1acc0b2915280ff082c4b8807f1ddd0596a21896880ff17ac00883db00fe00ac012802700523d147c39037018a0b4c0f3407f80aa18e42f985fd07b601fc3e287c324524a9c20285210ea6267c89b874702c9267e2fc85eb2f065fa45fa917c92e307941ee83db22fe3cdc8ab913300aa5062390c84f041610640f2897122de2594390497187ba0f6c85c90ab213625c4777499b930213c42dc85dc9303213c2fc85eb1302266c3bc84f12886259435b950d12d2434a4cdc01913d23f2a4c0c935109e00644c08779130f17446454981909e0064bb5497180564aea49ac84f0e5e0794494892f123a1b1486b492980321eca48bc0d11e9d0066a21801891f3169ca6541658e7a1d0c0b247df874e5e3a3ecc3ad24191eee7b6855ba0be09f486a42fd818a09b2010cbff29ad006600c83db07c200846cc85168043261c8ea951b0032156c17e87790b425474261855d122e23e4aa689348033156c4c391d52a360e142fc85eb05fa24a435b87970fbe54742f98c9f0a26488407980f72b2a19d400c85bb0fb217cc2fe87550f75006617e8021003216f41d793a300be0ccc0b747df85fa24a427b47d987560ccc02f47bb87ba008400c81690aae16f2146d319051a083482c4767a4321584a3c42cd83ca0b3425984b51ea51c4e0f283dd1fce12cc801470f8f761e222add51b05fa1de43b38db70ab642c42fc85eb13721ada2adc7130d0e079497887130ece079434387df0e1e1f6417e87790ab629ca387c7a50e1d1f7e38989a512d11c4e343876705fa1de40f285f30bd61f7c38987a513e219e44d7897d0aba25c44e485a70b8a2244449919d234a517c90c899f262a266a4b8c2fd0ef21f7c34381e50e261e943b389af12fa15742f585f30cf227c44b88a790b4e17144488893233a4694a2f921914264c544fa49718bd61d9c2f987df0d0e079438986790d361e9417e8779135e25f42ae89f10b4e1714448919d29ae2894451c33328c91f7e3b388a28fb326a4525869514b91d9e2f583dd00220f6c4b8876708de1f64808809f03c51f663b38971215e25c40f290b30fbe0f741ed876708de1f644b886e91386096c7a0909d01e22a0c7b447df8bf217ac3ec86b712e242c23b3c7d90fbe0f6c1ee846d0bd617cc3b347df8fb236ec3ec87df05fa1eaa3efc5f90bd61f6435b8971130217e42f586b72a611f6649483850fbe26946cc87d908d25a8a3ecc971002217ac0f1901105fa1de44c385f307ba00641ed846d020215743ec9759040a4d9496b830185120c023ecc5a70fb126e649486ba92e325c417e87790af21d224d2c1e50bf217ac38a87110f4a1aea4b8c2fd0ef225c4494872092e317e42f586bb07ba0bf43bc81e50e421d2c85e8971217e12cc84f4987930e1dec6cc96a2930f261c4d280f3244126be52589a90d3629824d2c77b134a17e42f586bb135e38fc4b889b9097236f24dcc1e51c8126be1ee8e36934b261c1b1836909da376c1e549878ef617e42f583db07be261c2548a990d69261e2fc877b0bd61aec0f283dd1c7e25c471c8e37096639024bac4c71c7125c65448a650d3626ca17ec5f90bd61cbc17e87a90f4e17442ea89710d6a55c44b48e3f23a925c61c1872f05fa17443d387a90bf217ac4b880cf0d6525c68ea836f1b7d255e212843f1df5254e1d5952c929307941ee9171230a12cc8ac42cd83ca0f747ee8f51096e3f8a0a3c147059a)))) (q (q (ReplayFast.packedGroup 6 0x89600880010efe1df41b1836d05ba5cc41ed806780ce5ad43008649044a08dc33d42258c8a1c342568667080e08946c940678bea5d5201ace3d005a3924000836306d20db41e3803505ba0f6c16240359c7a3924016836906c60f1c162801106d21dec3be8e49005a0f841b183c70efe31c43d780350c3a4dec2bb80670cce23fc300406787ba38cc98983d0806b392401680350ef61df4b52885c806b0da41b183c718e2144403388cb0e021c1c3e9803507bd0f863be877b056e5a941e4410d80ca04349f1816e879300047198e130582390a162c5910ef61eb43ad870d0bb10afe00082bf1c2a38641618dc6857f0afc16082c51b990bbe30c823085a300047098dab04b638fa01ac0351c6d019e033822d275108ce324822d2c6908c638386b483670434166819c80eb0c2c9cd402d805a38f403a802d1c9206cc70e82311b1a16542c8822901ee165c316925884630f24723863107be08cc6ed85d51bfa1b9c168842d04610b4610e859106d25e24315817f114e15f495385210a86566471b42339c8e1d9471d4231a48238da0d9c00103d20b4411d83df05a236340148053042218d46bf81b3062e16441b48dfd046238ec220978901022b143b2813f02ee3e9c6e5423187be0b446c6802904220d8c6ed85d50dce22bc71b93b5046206140cd42319c8e15f42a188cd1bc506ce00081b280eb000411980750367182c709407585de392403a802d046206cc11997431c3a0f8445687cb00a60004ad78e1287c318d4bdb866285df363411981b31c9200b403a823105de000470e8e391c2639046de93310c16084413e805903d90bbe1b4859110aa00040788e1d1c72384c7208dab0c160844ad692b91c6a38dc01f82ef107a37f2177c01100c60384999925502ba4dba119c02d1c7906ce0168e3d005a06cc9568e38836738e40d98431046508c671e8e39046206cc21d84311c7608ce71a93b50a1e4ada118ce3d0002384c70e82110c6a38e43be82311c6e08cc9a79341237a148445393d10c56391c377875f1c7e0b3c72142338efa0b9c8ff87451c8d08c62c88369109208c203ac02d046616441b48e3d1c720bbc6fe83e12b9606cc218843f00ea38d46c6803f0452193a1f0c59106d221247a481b306065e22177ce3b0eca0f247234233805a08ccbdb8e3c846700b411980010b220da471e8e391c2639041778e3709660f845f5821d1b1a4f547238dfd2f121d141818cf087c30004709860b041608a498380551b190bbe0008e13037a390471e862f0c1608cc0e3877b10a60bbc10582290c563634454926307c200a40eb8e350c4e188c7218e3f0e2219fc6ab8a5b0e550f860008e131bce18aa177c59106d24eec42a42a1af9e0a82119d241036738f405ace39084a38da016c0111c921dfc3be802d038e192411583c90c0219ec059932d0c061874380870d000238e47098e411c7e38d47218e47037a00dc33f848507a618dc05a402d9c921dfc1b783690b2a00b4323823303661c343e981712382145a119c64710921c0494f41b38c8e16540d9823326c64cb428b4233836600043bf836f06c616443bd83e1046a082c0008e3b1c3a38e47098e411b1a38fc31d8053087a00a433f8611271636f403788df04664eac72382ef0e8a06fc0f78a0d10061cfc44f42ef8efa1dec19796a51bb108ce0008e130052014c2c885950aaa08cc17392c5010106ce00093b5265606cc10582351c3a384c7238de31b1a00a446641b3a76a191c9b180b3265a19e430180011c3a38e471f8e131c82391c71a8e43037e18ec33f8485006e0f4c05ac71b2eee221a016ce49036638dc05a87d3005a19ec380870705de0f7c2c180359c3a38e471f8e41006a38d22c1c18700020d8c1b4836d0a22143c9e782e3062a0d1a1efc0011c250bbe17780011c3a384c1078d8c85df0dbc1b482991b1a2de45e68d9117d500b600887d31c6e1dfc1b7877d06d208d401687010cce19b414c86011b1a2de45268d9113a100b611a820b0fa638dc0d9802d05de2de46c642ef86de0da414c8001060a385c6ce8e2b1d6a3a240148800816b39243bf83df1c9206cc71b8407046a16441b78e4106d20a642ca8551016a0bbc252c4a50da61b1464b44a5991e1b1c6b743059a925f0c63f40b5802216542c885510efe1df438686670cda02d43008a53149a27443698304880f19ec380870d0b2a16442a88e3b05de38e47208423096635121f0c6190e0e1eac35a86b304da12942ec43df8e024b6a0d9c5910b2a08cc1ef83070aa638dc1ef8233060e19141f081b3066615a43ad41b38fa64e940d943e18b220da442a43df8efa19143a943dd8efa0da41b6830d06161914bf143db80021df41b1877b06da28bcb5243d197a60c845ea438186d20db439e830d25450b66088942123ad0b4e27e85690a2d0aae00880bb05550b3600880bf26950a565618327157d07c600886252b2d0796007932683c7485c8cf929283bb0c5c142417986ea53320a3c0e92ad1004633e80110bd617f41e0898b1b9101fe07483b52475012e1da944e803316ec34440118032004403f81470ef2012c0ee883d0b7228a46cc87ad02f1012e0a387790e5e078c3bd878d0095078e0a387790e5e17cc00885eb00fe19cc00c87ad0702173c6dc891d099a25942628a72828f00442f5807f003217f42df814712fa) (q (ReplayFast.packedGroup 6 0x17fc2ca83ab0bea1d5434387252aae0ebc1d583ad0e4a5dcc2cb83950bf617d43d283c325ba169c1418a1f13ce250c4e694cb06f6065412282bd11c10a0e3a294d711ca20644b881c713962814122855b050525c63a2831d210d165e4ad8a1b13ba165c50048458b2a2154422951b2e4521161d783ab075a211224ec507093925a6396894092cb17fc2fa875512c92116a8d85ff0bea1d544228965929a1a6c868872d0e8a279a4a6c72d13e5211650389611442278c2cbc37b032a16d412288448b2b1f4c3bd83630b2e19f44a68965078e0f2c3d5802d12d225c42ca84e514ea13cc71c84c71509165633e87d30ef625c42f685ff0e760d8c1e589650f5600b41e385970b2a5c8c3859295094e147428b8185126125c63e9867d0bda17fc3bd873b129a0d8c1e589650f56390c39683c712d216741bf802d0b2e16544bc97230e1625c494a49798e5a00b42cb8e3f0d3627cc272c4e52bf925c60e381c90d0e5c8c37e8789094e0a644678517139646742b5963b13f125a62f685ff0ef61cec2fa81c5140223cc70c81cf13120ccc3aa8a1b0e8a3ae24b2c7d3005a164449e494d8cfa17b42ff87d30ef61cec42a8e429293071c0e28e3d1c26084470e4923924627144df8691135524f627886bc926b1e7c37585c8925f07140e3828d041624a62fa85ed0ce9248e4918a9b0d2a29d2491c69b0d2629ba118c5fb0bda071c0e2828d04623b5a48ed01b20ba083c775491181d20a5a486c1c5203d24168058edb041e413a480c1c7038a56f2479ca010e5a2a52469c1c7002e007c0e5816b2cca05ba465d217231e234245ec5fb0bda033c1c786b32e7519de2fa85ed038e0714146900b209e19dc107809d1db522d690b8a7e915f026cb8f45d78bae13a435594c6915b23fc18c8908911f138c2ef47dd8ef61f7242ec5f5038e17fcbad485b84fa276242ac9990e5a2712429c8ff0e5a24c23c6c78d1f75213e4b6872d131d21267e1880184b63e923eec39323d91f4e1c291ec8f1b071c0e2971b1f7107c61d88249053a0e3c1b882af056202e40f84779899252123adc64727711d2e0f9926c8e9316fc3a4941f167d1d2626784d516711cde3fd8efa8e27050418e8747074247120d2d5a103491c3e009800b0e1d182e3059503163507fe0ff829a8c171c4c68680c719fe3414263860b172602dc58d8a1f017e0d543998c77282603cc68286e10da642ca399c3b501d206aa397c59b036a0e6c351c69b0c59182ea2180c719fe1a8c6758c2b0e2634340da839b0c16226c3e0966e8c171c4c686859b0b521a8c67581b50c151cae8d192928e430dd4bb347139636510c61583c12a0604c42bb9505072602bc67f8d111a0a167ca7c869b08f2235c4318493092a130c1f192328e1f16e41aa80e503591a8ea8e8b1a8c9f0e140ce864f03351a860d89645069d1a0e2bf81a68c9f5e1c2f595ec8c5b0de4a5d83bc83e309240f8462b849248ec0f8c29723ce07c4136460b8b92131c68246018b6e176a2fec72d064e5dc22fcc4f10bbd17ce1819600813300a410780532b6607ba027c04f00f5023604c808d0045136621284d9257a4fe22f5c0a7008200422c1c1b1095b0d740ce44158b720e4c0cd819d08f64bfc0d780a7002110360379256804b013c012807a880f12c4984901087c313ac2ee43dd8e1a19ea1edc64b108e46f495392d50bee234a1e8c683015211fa008c01123550f3e00883ce87930044b0643818022581a1b6c0112e590da6008961282c300440b0435580224f5a075c01101d5037e00880de869f0044af1434d80221a8a187c0112b61058e0088162826b004409a430b80221cda174c011069d0b4600886a0857f004439942a1802248fa05cc0110171092e008824a847b0044a0a421580224b220f6c011252106ce00886008047004401140b587aa5de203ad2550bde11fa033c42527de0f9201ac7a31b865282016ce49005a00d403380b500ea5e7c0d997cb03660da41b6830b082a07b428782151d1a10c47374215842a10c4bea42158a1e5f420f6c1b306d20db418584152f4506ce000836d06c6103432c82a10a1e0da411c83c7279e1d6c18597a327c61d5a03ac0b5006a19640168001047207b40d9802d006a02d410a859106d20db46fc8dff036208f45ab88e7075216d43f781a5027e01d211ec02d006a02d410a81ed036616441b48df91bfe06c41c095dd16ad07b60d9802d006a02d410a80670aba1964000877b057e08f45f982d117de16742d385c7112246746fc8d891bee37fc029860b07025744a128799069a07b437482c485a300b401a80b5042a196400082bf047a03440d983691bf237fc1c093fb1c1e2d5c1aa8ac4858b16742d3870e857f00b401a80b5042a019c32c800106de1df41b1877b06da018c11c93a905b62f5c15f873b0c4209bc5e380f105a106ce05a80350cb200b40008239005a00d405a821512f216441b4883d2c8a5e241b181b3033502d605a802d006a019c2c8836910aa5f34bdd40b59c9200b401a806706c60da49e592410169089642d88ce80cf00b418780359c7a00b4724877f0efa1dec01a82252d4a019c3e9963d05d200047198e130792363471c821905890ba6008971f05d10b165eb8433084e38d49b18e3680cf392401685950ef61df411296a500ce187428b4067802200043bf877d00cd) (ReplayFast.packedGroup 6 0x1a6c5154a51aeba249242dc1c722d6460c7bd9075096e216a395c72b22c9293634984cf0b3a469a525c0d70fa30914b2f40a5814a1f42523c973126e06d44c448ebaeba23aa51fcecf20ce40b41078ef894732a540da89609467273c4d08a43145609141bf8a2f8d364c3ca7c4a2986fe53e434d930c944b1d0c7e44987923e17d40e385ff03961d4c4c397089443233c8ce94ea943f3acca6949198716246250ec3270c2528662ce862c8aab13f42b4855492fb0e2c4be4905838e07144824a17a7325d42340c7150d021c5a509c56f2641283611f803d047128163238a0380e648da500d241047d27f6157953293eb034408049f3890a4f9c3758faa93e300fc22f8187267127b629093728ffb041c3fe458b8b3e11e42c549e98d365a424f3c59d0e5a231c90c49df87261e5a354c3350ead12b625681aa8933126428385988ab300ac21b8558842b003c005816e83e30ec4abe8249052e07ec0f883b104920a5c91d877d0efe36cc10a86a9240518ae1d88249052e07ec3bd83910c5650f405c462b87221dec1d8824924de18aa4ecd62b0ec25d224eac6ab09da5dfa29bc5ad0a6d274eaeb949a917b266445e45d78f46175a4e8c5a729cd1fee21587fa90df10c4437460d885e183220ac7dd082913761c684dc87cb10941f2449f8c364c121b3c5b52e9d037e1b380de87a3127c1e849cd889e4b0a4e5c1c72e4d0af61bd82bc84af096c12b427984fa09e217fc3b105fd27261cf95fe8573065415c49c586f63a624e1c39927791f9e0da87e6937f071cb7c49bb86f6587a371c3210dc526e61bf961881bf0dbc06f49b3875648aa4d7c5cb13575354448499d8a02146224bc4970b8d26664cc8391133926660e481cb0d6e25ea17ec3830392071417e497b8ef65b6a497c0292875246619e897c916b0e3c17e484592f655fa408d7171a7a22b23e8c02f0fa24a8236ec4f10af6432a35bc9a9125e20444b98a3f06ba17ec2fa85ed29225c344d08a2b0d6e1a5442289a507621b744cc90ce902324bc1ae8811076226a42fd85ed29225c3435b88b5134a211245ac3c111e120462fd85f50dba0d7449788110bda22d44c686c729225c344b386b712fe1a5486748b5908a0c5ca48835d108a5c344d485fb06ba24bc40885ed0d6e26ac1bb88b511a229bc41c965107821b1c8ce8345076624624d5c3c111e922d61bb88d1107220ec8ce9225132a1a5445a4995aa265542408c5fb0bda277c4b5921d193e5244b8680af023221144ca86b713aa0c5c3cb96510d2a1c9440889ca921b071c486906104224332497c20b06ba26a42fd85ed125e5244b8686b72ca20f041a548458bea17b442249a9a9220862422d6c3108a5c7a4d2d65107820d124cfc31905465b924cec6ad2e75266e16b8344933328fc36389ce8f771d143dd498b8d8a13249084949ae7602cc4a44987862e0c324c0d4d91071019e25a80668e970cbc3a5497d8396071416d4979a8aa15dc4bc460792f2181a4bdc8392342467449c4979a9c6432a16dc13705b525c62ce81b5129f0de41938a032431250e91197649283516c2ec480190023ce249fc59d2c5524e6ad59685236124668d8894e922316742e3490384fa4152480c1c703920ed448848ad86ea0ddc4cc478d88da08d423546158c2a3e123b9c39d23c65aea2cac8ad12050a0e1bf9234843317fc2ca83ab0bea1d5410c8283075a1dcc19c833b11e21d140e3905f03d623ea3b9c1c50b2a0d7414181cb0ee50866141859507560d740e581c5043225bc19c8773827a0b6a2adc1c7038a407c16ed77d211108661d5835d039607142ad821905ba0cec481455b875617fc2fa8755041617b40e381c5200a407480f83c3051a402c33c82130ed23b24234901286371bec80c4219875617fc2fa875504160ebc0e38017003e071410c820f0422083418d965321124374866833b0e864cb40b48a1708aa11a42ab431b84160eac2fa85ed038e07141e1828d1db61e3433a86790e1a11a43d4907b20fa170c50d42198bfe0eac2fa8755041617b40e381c520c2417c1e1828d209e19e410c87691da211a482b42838b2a0eac2f685ff038a0a0c18d87810ee61cec2ad899d13ce25bc0e7901a8ee716541d5855b0ee5211604f86728ee71dcc481455b86361e041418595075617d42f685ff0eaa1cec3a290d8863716541d683ab075e0c6c49c89611282250c49f8845126e23ac19f85f50bda071c0e2855a908b071c0e281eb039e40122add5212ded0c6e2da82830b2a0eb41d583950ab626544e589cd06f60a8c422877312d6073c18d82c710424674a2e89cc908b0eb447d4773813624022cbc7451f91156e2cb855a8cef1b4c06b92528b2f165ca8e88fe8b2f16d40ca859507560e542cb867728a61dcc0e2899d12de073c80f46778b2a0eac1ca83c3115e1dcc510896f0f4a0ca433b477385460d6ca4689668b2f0654481970111e9156e2ca83ab072a17ec2f6855b0b2e1dcc5109501006a546c35b477391c216d43a287a10da624622cbc59507562314141859711c216d42ca839528b9165e51087a7079a514ca288577062e25bc50b948b0e861dca2add51d11c2240ca6b892485071c942ca83ad07560e541ae85f50bda071c0e288452ee60a0c4cc899d132a26ec2d3948d12ce1e4c3d283c32dee23d2141c725108a16541ae8797108a))) (q (ReplayFast.packedGroup 6 0x8341db801d04160d0c0bd8181076e005c2fa81c70bfe072c3d7819903360d7418a875301ee54fa106c181193d076e369881a82eb00740e381c52e5505ae27785de803f00740e381c5201e414c1069078802f00740e381c52ca6156c4869061203e082c2fa85ed002e007c33c9361083211a422a909b218642aca1380610c82211c95387e3080a4d247cf852121ba05ec9bc403380661ff203dc59d0aca16942658bec803b00742df816b04f21ebc2f6816b0bfe05d400e81db12321cec04d81c7038a407c8308eef21b600a4029807b0f8a04c4931861483b707240e288b50bf617b40ed830d07165c3435d88f521a50c362f685ff0e76214c86d41db8b7e09e43d7410d874e46e200ec16b02ea076c0ba801d02d60c341de85b904f2071c0e481c5116a240427a851f06ba0dcc1c59301035e043411b8103068a02bc063956d130e28ca086c0f1033204349f189871211147e0ba801d02d60c3427a81c5077a071c0ce819b0a5e0ecc28f8237021a03c49ff452f838e07148f692ff005a03c4338823a8a3f05d413c801d02d60ef41d9884e877b09e4a0885b9038e07140d786072c4205f411b430d803a05ac13c88bd0b721eb42f685fb0d6a1adc2ee422f8f6a434a0edc2790bda17fc49289190f5e1cec47990da82d700740ba8279038e07143ee8393243a327c1de83b3076a462c0b5950d134a277c3d18239046e19c4380870d0a2632b407881db04f2272c47d822f0b8641ec33e8594845f071c7b5416b82ea0ef48c5801d0fba0ecc13c884302d6213cb6141db8bea17fc3aa81c713ba1eec50d416b877a462c64f82790e0e1c24aab851313363f2c84490b92186170cb49401d82ea08bc00e830d02d622bc2f68175003a08bc186816b231617fc48c873b04f217ec0e481c5066e076c45a90db10aa541435d89651472290a0edc175045e0074186816b066e17b48c585ff1232147a0b5c27911d613d42ee85b702d619f401a8317068a076c1ae885a82d717d413c88eb09ea17742db85ff0ea6005c91b801f02d6217433e8595220e3e8c876852f123d0c3600e822f02ea09e42fa85ed038e17fc0e2868304721c3418688eb0f4622b43aa88d30cfa1cec2ca891f0e86214c88148d3a7c623aa456d3e310bb17d42ff875311a62172186c1c7038a08e4386823704f217d42ff81cb231625f43d7953f0ea622b4188830d25f25082456c5ed0bfe147a341c17504f208bc00e85ed0bfe1a0c8c5833d066e1ebc28fc73b0bda005c00f85772a0604c4b0a851b0a3e05cc2c6818b0bb20284459468384f223ac27a868306ba0e2c1a293e310b717d42ff8753137d1a0e13c8683109f19f41a2468384f223ac3d18317065e076e47585fb0bda510c27a970d27c61aec0ed868314a65c5cb844683951a299c34d89b483b717d42ff875303b643443418743151a57ac4fc46838e8628d200ec279077a1eb42f685fb117a0ef435a817504f208bc2fa81c7002e17fc0e2801d0d065b0c11d809b11d61b6c42785dd0b6e1d4c33e8345137e0d741d8970d01de248c42d484f8bda17ec45e83bd0d6a1ade275892321a51a0e0ba85f50bda19cc04f85ed0bf622f41de86b521a6248c06384e7020508be13c822f077a1eb47e543bd8d6e1f72117c175077a487411780f1077a05d433e8279231608bc42796c3068a1f741d885fb0bea1b94341484fa43a03c442787071f95213e8c58393038e1e54380829b0d0508be33e918b04f20e4c3ee81c7002e071400e823704760d141d8822f0f2a1c040778682845f005c00e8709045d1a0e0e38f4f11f50ef633e82790bea17b42ff873b0d063f1c1de8fc90ea658544294683838e290c4b08a0706ea0c9cb6485b5108a20e48f489e323421afc48b95aa877b09e42f685ff0e763f1c4b48801073a0de41de8fcb109e1a0c42a484f871e3f04b9d48018e5a27aa341c1c5107220ec8d091a529f2253406384ed100203fcb7080d10d0520463a38fc885e30344a5741db873a0ea41d389451202273a0bac27912e6076c0ba81c9038a2404408896b073222d44b382452cde37ec41d91a505e2263ca7c897f2e1a031c1c588012d1a25b2178c17504f2076c0e481c5116a37ec4b98811120225ac1cc8967048a59bc41c8831038e3ee42fa85ff0fba0ecc4b782f10eaa3f22421c5b905f9076e0ed8843135225ca421c93710220e6c0ba81c7077a20e48d0919d127225ac0f18982902307240e28377116a259a0edc8f102ea17b42ff91c70e76213c7e34175839207140ba827912e6076c49b839b11e2471c45a896d115a259c193918b131e5b8c4c684f52a7e5c244c241db82ea16e40ed82fd0d6e105217ec4f52621076e0ba827912e616e42f685ff05fa0e2c4b6873b109e0c9c0ed908485fb09e44b9819d015e263ca21896706ee2404b86896b12fe0914517417582ea291c13cc2fd043105d60e481c502ea034413c8973120222d44b5896713061d761228399122509e60ba8989075e1f4c4988219019203cc4c1897512fd05d60ba8973075e1f4c2c881b082eb05d42fa81c70bfe0e7447880c512022044ab4956712d625bc3ae89850e9a51647b68e4520be23a413c884282eb05d407c4931839207149cb821882eb23c425681750331244e90b86d3236d23d649888f50d36244a475c8eb14a2256a0edc1db0685294e4d08a2b9486) (q (ReplayFast.packedGroup 6 0xed41d9839528861acc4ed8a1513620914363869506ee5454aea880c8d670f541eb84c90b621acc90047bb8f7621560468a5f09a62a1ca219507138d1eee04683d307ae1a442cf837928fa235c43187bb09191fae04683d307ae252c26988550fd6258a42ac39310a70f044764837906e22fa3ddc4d30992293a29cc37909924b9a046c4f10f7614e41db84f110a61b9c509808d12b2213c2ae88ed0bbe462c3d648538fa6214c04689630a720e74278808d2886284c49d895929d223848d288ed29f254144a84853811a214c4af8539073a13c40468a13294225642ae881a90a713c42dc86892196284c42189e10aba2a2c1d3881a8fd70de42cf87ea909f0e7440d48118eae204240dc3d907aa1d0ca7485ad28951fae34894b728f91f8e90b85b118a514e63f1808d0fd60b344b187a70a711fae04687e307a60f5c3f594432442546c49d80af12a2167c400d4f90d361ff646b886309291fae16687e3811a251c3e9c4f10f7716e435e408d8fa61eec0468cad14c51f4e04684f10fa61b148d783d707aa16d447287bf098203443dd8d9b0fbb32b448a47d3811a14e43d187bb195a29c23ddc5750bf202343d186f70d6a1c3e8c5892c8def462c48d46b58b6a0f541eb86b48d6f1accb4f46b5899246bc359c6c510d11a0e3d185de8ccb462c485464f86f255fa271d1a10fde20e4473957f0ed25392046c6830aea023427184ef0bbe1ea44858575026216d40ca85d90cca1634a69968111c228b42cf85ea89c71a0c04685750c9e033c922858f09c619f41f795fd247a2502327c19507b20f5c2da86b3145a29043278a308d6706549108b8d288602bc359813112291ace1e983d907ae167c419885f119e1254a7c86911381193e2cf864e8c2b547448a408d811a14e62ba85f8811b16d404644e58b3e1a44aa4408d876e1a0c30a87ad09de15d4350859f142617642c686b509ca1a1c95488cf233a534c046892089cb163c27784e50d6d02360468a6889cb163c277839b0aea0f641ea84e50d661d0ca74813111c621e429c813f0d7702740c546b7abfa245235ac725263a59f448a46a1832a0f641eb88330f72233c470962b0ec25772341c933150e24f42db8a8f0aea13c404e89f50752534c47287bf11ce1fbc2d983d507ae13040d486d3027e27940c581010cf3038c07381648c9f0ea462992008c2b193c30a862b151d193e30a864f0cf20e6c2ba86830b4216cc8e392430bb226c42778a812dc627da341c4f10d061a842cf808d0d674f8c53446a189e206541ec83d7103e236490c93e3238e27ea341c67909e20edc2ba930a8cf313c4332d51d27c628da327c615124218ae2db893c8bff0de4b1587632afd16562ff8594841b1ee410646158b5e0f641ea86078e8614c42ffc87911c6534a106c877041917ee2dd94928beb0bd404c42e385525324171832f285917b687e8f31042641ca137c24906be0abc13791e70086007a14ac897052917ae1eb83d90f7116562c0857f041b1d0c298408d87de15e409895f7041a502c28084ff036602f4046866508e9164e3698ed28ab70e3c53e452f8dee23748d8451f86420c7457f43cf86f24774b1543c980de237a056c2bf206202b21e1c121057d0ef6030841d26924d0ca13438d8b7205840d743898e12482a1c0c37707710db62ce915529ad0da61d883332a850d561ce83792bb216741dd87690ede3accba442d985b216621a7c3772e8d085610a9278869b21044328839233a0e742d3859d126a2862187d491195a195ca86430d81d20a6a185c8b7117246748d2965a85df1b146784017802e18aa174c0170bd50b6e00b870e811b005c04642d1802e1a82166c0170c9d0afe00b82cc8557005c1554011802e0042150c017079d09e600b83c88463005c1c04219802e0db2108c01706d1058600b8160841f005c1aa40eb802e03aa0f6c017069d072e00b834c8393005c1874163802e058a09ac0170269071e00b830a838b005c17441b3802e0b420bac017057d059600b82a08173005c05c4137802e2292064c01703d9008e00b81b2803f005c011401d80ba4d4a00bc017003a082c064820f02c9005e0e3801d038a0a3400b85f5041617b433a87070192072400f832b065223fc09b8908803f00741058905038e071414685f50bda19e422a84610832005c33a87010e1a1c1c805908120f6420c83b801f096627ca09bd1950431032600e80c90656071c00e81c502ea0a3410585f50bda566c48240c9838e00740e28175051a005c2fd85ed026e072c10c89312e7603244cc87070d65072e1088137038a05d40e582da826f071c00e81c502ea0a3400b820b0bf617d42f6835d06c61f4c13c8389071a268417786750cf202741188137145509e61ae83630fa608464f581c7003a07140ba828d041617d42f68679013a0ca44824137826e15e41064175a38e05d4107c017003a082c2fa8219070625241074175802e17b42ff918b0e7605d400e820b0bea07240e28a4313d6084405988012036073c97289a0842305d48c58a430bda17fc39d8801003a071c0e2901b20ba0844864420f802e0f0c3e94175826205d2106c4e50b265a020bac1c5038e083400e8017041652a4494870d0fd617d42f686790bfe083c64f873b123a15e498e81750b1a170c2ec88f2841f00740e381c51f4a3ee41078ec6841b) (ReplayFast.packedGroup 6 0xf5c0ca88330a350836a8d890b0b4e16741ec83d7041a23b40ca81b5106646ea106d51b12160e74b86835d07ae16ec00c81b111fa246c0688592811b08341a8808d091a09e4299873927e623da39cc27923a614cc48a85a70e725532299d1d30b3a169c1ec83d7103e206c0ca85331066233c1e08373071e0e143c489a30d3628b240dd1d31035207ea10956484f309e442d8049025204c440f485ba82e04a409d881f921614cc47686158b761f741e9c1ad103e160a13cc59d0b4e0f641eb951b04f2065441988cf0c2a53e442d941707a5216e28a961507a7510c47b42798b3a0f4c1eb951b10b64e1405780c5017e09e242dd51b0b3a0f4c1eb9221015e01040628279816e09e442d448d8b4e123444b8a68914b28f42e34897912e510caa689b6900316749219503015e20044db448daa0a2482046c08d126602341a88c9f195a169c1e983d907ae228448a859b0b8a2244449883310c2123434389df0a2a144c73148a1922a1ce6263891a811b02340988c9f171a2912046c3b7041a1ce44508131193e02342b6963e8e730d4410681b50e7222868c58a8e912f131c53d4739891e462c4b1448fa82255921a8c08d124e228451d808d23162a5ca828a6b091e540c04680af018a225c1a8451d815e488228dc8392cc104f627e851b0e725a5409e934d05161472450c08d2a3a249a44bc69b137921562dd9393075e487464f82e9035d146e27e8739027a15ac28d481f816e058a40dc59d28860664057886887ab0f541eb85a509751ff6b7694f885a316ec168412b8a0a057409545338b52167440f449586f25aa21a8c3d307ae1ff4b70420d90aa0834046951d0262471c8c592430782540c1af835d017e02dc4398351091e29dc2cd8a96891f02342ce859f14d50d46057808d07a60f641eb8351152e29ac4ae89bd032a16bc34d883310be12521a8c0af07b20f5c2d1848f032a0d4440f883310be206a1a8c5a30a4229140da853314460d440aa818901e2225a0aac14b02aa0afa44bc9c7141203dc04d90230006073c4c84351862e0d42247c48f12c521ceb0b87dd041e06aa256c7dd0959123e2d180af017e02dc0628869041e1ccc43989ad13ae298c24782450da61d3408696f1142121ce1e98801132e26c44468c5f242d20061e983d7100121a61e983d710b724ec400895090370f4c1eb89a3103628b242ad505041917ae0ce835d0fba06ac2c1814f0bd6083a3eec0e501c2007a299c3d907aa14ca106c08d124e08342ce89330b361f720adc853076606ac0d8815b0b1e0afc056860690a70394a78481f87b20f5c0ca81b50a9d123e2d183d907aa5c2c247887906ae527a1a8c3d907ae171c40f889106a220ca41bc59d1286486240fc3d907ae125c1ab854e90371a6c24a460782ca06622f5c58f01591396072884e85a30e141d782d085f707ac17d420d841a0d5c40d448f87b20f542f5408d891e1394046951d124102362728607011a54744878873075223b23f5c5631079181e16684e589ca181c4a387eb0746282ca39890a8fd713942478a37011a21cc5134607891e139451b85ad07b20f540468a270ac6181a35ac4eb219508361ec83d507ae16b4106448f8ad2123a313d1b1096e56aa248c73d0aa9123e2db86270bb6176424886a10c2a488405787a9070a0b3426183d307b20f5c35a859f091e217c3f5885512bd1fae1eb83d30b3e123c43183d9114257242da88528d6b0b3454e89630d6a2a1a248c5b70bb2130c31384e5011a0f4c5138a2d288613d44d18a4114621a543878a45243a02bc32e86c5092220dc378470f87a60f5c2cf94b729f11a863d385da8c4f16dc06044e9893649a2272c4e50c4e13a4350881e8c4f541440f870f09d321a440f87eb0f021394046839d10e6225c42d84e914d25854a0b95030c4e22ca42dc3b70f5a216a44bc4e52a7e21dea828a6890d3207c2728915125a13a41ce93e310e6248242ed1d3018e557242dd45115151fae42d87eb195a2a723f5c81f09d21fac3d1839d10ed1fae274881f0bba16dc50787eb151d216e40f84e5011a0f4c1ea8a7114ee0e7443987a30ef6487464f950d14d20f44a2085b70b32445c29d885a909f03840b291d2903f02342728a49103e20f42dc884e903f02342728a49103e213e060855d109e15a452a481f811a16dc52a86cf10b91fae2b1884e8aab16dc2aa46a18d42298a299c1412be24a14299470f92361a8626686a08a4f149caee46b7805a1662350c5b107aa0f5c35b4683881e495c2f2800b07f11396272808d073a1c3c3418a5b10e64f8c54546838e1e1a843f586828e1f13d4272870f0d431394434881f125a13d43f585d90b424f8c1ce88970b3e24841ce881b0d4223b240fc86909ca0e74a819243015e207c54e84f5112f023452f8877a7c62a3c439c5631035207e04683d3103e252c49d89e9098a255240fc59f011a0f4c1ec83d7032a16d440f887311b2218ca7c848f134e13144d848698fd616e42ec84e510d1154e2a9865105c921a626183d507ae515c27a89e11502485c36985b110d11f8e1ec83d70fc5217648791c713dd216e3d185da8bd717aca0d4855832a16d44194811919e53e23ddc2e710211bde3a2860a89cb1eec1cd86b3032a16d427286f710a91fae2ae85770ad2213c49044e587b20f5c27247bb8f76487405787eb082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c59c47df8f2a0b640d8881b12ea1e540d882d9103624fc3f380d70fbe25f4582493f8b52172444d87c1127d25f62d485c911361f044a187e701ae2b7c2d485c911361f0435689310fce035c4be8ac88fbf1e540d882d910361f9c06b87de92fb0314b13481b955e166c40d8ab092eb1f9c06b8db1169125ce062934c92df2c8459588ed15b1250e1cc966e8fbf1f7c5a342d985b21e542df87af0256250a443c6c912d90a9e153888692db1a5437a496b8642535c8c787fc82c716ec09c80e501c207b4303835d017e058c0d748cb86f2232a3fec37711a11e560d881b50f2a2abc55287fd1572510c33e8aa3154e0c9c13c47fd954a0e64558949115460ddc90b88e9027a1f048f88aa68f2b16fcab682d90256147c1a287af21f616ec27e81392af6039407986068c2b2b5c1b68ad485b316fc3ca82d884f30de43fe41ada3fa53e209cc5bb04f202fc2c1412b8b7604ac09c80bf016e1f740b181ac827316ec09581390fba160a0d8c1b12ada1852492c3a70da62ffc3cf461596422bb45918911155504e61c58139032d0b662dd877b2a1a487423d83d105b218523cac7af072611ec97686148363169c49285bf16422bb45878b230b361b4ca6b802108f23b4c48888e50aba15940688aab0f7e2c7c27e85bb097606c41fd835d0aa24cec4b587b3165252e434386910f2a2caa4b5c4f3216525a63a28b0e8dbf08442f041e783ce011c02185e084df0924137421d843a407a358c6b10dbd0ace0e2867283ef07dc124822303ea499cadf80b90566072a4b3d4d716291ac6126960a84df07ec13783708d5f1abc358426f856207f4137426daec209b24b2c6c515e5258e2f49208881315ac2044961a6da14543cb4947807e00ec28c440981921024334847091d7102c03b45eda4824124188415f82be27f211fc23f128e08da10bc5ed11d63be410b9066895f163c257495f8bca3e624aed23125d6155a4adc59d0b362d024acc7150d021b92312c2730c4a09b24aac59d0b3632323c5d20f0f15254622084351df92536328864508e5252e27e855100e64cda4a4c39d092d1f8e2d387e28aa7054c2dd8553263d251e30f8672928b19c4ba24943aada0d1428f8fcc9283459c374916a927f0e64b57493d807e01240c5493ba3420de4387493787365aba2fac63f0c2e17d2499c0ab08fd147e499851f161d24ce28f8932926b059c0af801e92670c9c57e493186560efa496d417295a5852494c7510e9e4b4a475c8eb0bd9249e649886f1b524422492c3a718d9248e03a85989243006c2829446922b055c48a491f8d5a479a48ed55713be1ab43d940eb8b760ed40d881af02ba03aa48dc74513912466191948e922b053400f4913881611b2488c3a501ae216a487c14d02420632486c8f9242e2d1a485c74525c6535a484d4df068d24160e4829a84d3553c13489de92030c9c58346f9876a1052089c113052d1a3e912837507320914b58835a80130514991800887b314041ec465b8cb61a3c37c48ff8762549a47ec7451a1123ee3d5922e8043169c01048f7abb65b8247ac59b1ac923ceb1b88e2913b0c8444e946091e315dc2ec40cb871e032a476c59d0b92488ca7c48eb843e3b6246fc6910d26311a469c77d24dd22fe08b801e811b0234bf74729811a1ca2004c08d0011221e0468886913f023444f45e3811a178a442c08d11091ede04687b6917b1d1468048b78cba1dda457c38b00810af68d296e12552161415e46d18da21e6431e84ba915b16945a148a186fe293244bc1192a2d22361be923487af0f5c685487795ea078c5a148738e8a2e3a1c6c72d143901060ce819b00820ecc1c680a725fd21a68bd956e84df072c137485b8da6131ca3347eda3f6535a3bcc5b30d92035c94987ed0ef1207e1ce91912995044e089881e909f0e741bb9191242d1ace2ce86b2903f01c40b7481b898e1b4cba04801899e1b14ba047e38b92226c3e096c88e73133cbc5470f9072224446783bb12221dbc49f46b3a9f2488c6d042f3875206548d0919d05e620c2197c2a9065e4bea332c37928be463cb544221839e08843af951728e254922fdc1cf2dfe3e92281c7a90c510f66094968087af1d5c2cb434d869a59821e9c647088e103a1b9c1cf2dea2382156c50305590d463b08786811b02341a8420d8c8a19d40e2c61b0c32277a046c20d011a15742d38373038a159452f8933026255dc53b859b2a3a2914b0a941709fa0f641eb867d24862824981816d064e4c7c4b18195036a54a4abf41c5a31602342b2820d06e6157448781c511da0f4c64f43d591c22184a89888c838b02342b2890f0b4e0f641eb81950752071448a859b1066224448d87e30d66368447e892d036a5a8433241c5838a24b448d91af0d8a133c47287bf07a90dce1b98561231624821b9c561151d0836046820d06e517ae1e0950306be0d7405f80b710e50dce2b083728b27474c06380cd024217aa1b9c921100221da106c20d0b4e16741ec83d70782490ca81961506ba0dcc05787252aca1e1c4678833032a031c434453386320f3a28dc12f2532472415f8157091b021c0c543d38b7613f4094813b04f255ec0b1801f081617ea13cc5bb07a50836046820d122a09e4a2188f70d361c3a13cc8a1041b5c34a8d835d121608342e1827911da16ecb22884f036109e62d3859d07b2) (ReplayFast.packedGroup 6 0x1722000c00102c609a40e384c703fa46740af896683fb20e43ef96c9027a2c120e3c1c7075216a42cd85c92b9e22440af834f12d1071e0cf859b130a2b641d485a90b92573c3f188910e8a2b540e38ad68003058c134859b0002095439a85a90b9207f436f400184d2166c2ff84c715be131c13481630b5200045a48b230cca2c522ffc3a90b52058c2e495cf1122224c44d91a50f821b7c5c0896f0bfe2b9a36fc3a90b52172444d87c111264694ae789690bfe1d1458e426982c65a840fb82690dbe1cd62638b4929f2233c0af89988dbf0ea42d4859b0b92573c47688910e8a18560af8b1c84d307dc2d48ae70c2a465c56a8adf2a6e488c13446a583e63e6c14d82510ea24f72312c3b125950b8e07381fb02ce022c47541cb8b4e1f7c2e241c987620e3c12480c523ce189446981cb0392586a137c1290433038c073801e842307d414d41f183e640ac7cd400187620e3c12481f12c6222d4071800104dd07f60af889082eb1dec1c983b105520dc412792bf03fa07ec10c81750dbe084435282e28e630ec414d957303f605921c8c1fb0535067e062839082bf0ec48d0919d2d9a24e41b0824f03f605940af819e855b059439a873101ce07ec48241c7a33a46841d896cd2bba24e4128873d03fa05d415681c70431272e90e83ad242a04f41a38043075a48544e0947b0112039c14d82972f2a1b6e12886da939322eca6d49c7875a48bca4887aa8fb31f640b1498989aa1a54a6d47d9875a27040fd816701ce0a5c14d836b04a20c543a8c7510db509b68cb88a3049226220fbc24904da26241d69215245e0e142ad81f70dfa1f624e0c38524424bb415f426d818a09b24dfc3ad242a48bc1c2867d24424bb41a382bf28f6039caac89bd8e0a0a6a4dbc4d52a99228636488a093635dbc2e2411f823e20f247cc72d28890b261cf89b082c70b2457888f905a2058a4d8c1eb2e0d23e60b182c9155e06541d385a711f2524456e824513622cfc36389b5821a035c59c49b1a9222b7464f8119070a1e9491583cd0f260eac18b96550e4a2c4c58182a306f650c247cc2c902c62d04a2187ed95ba2e3408c867d16060db4a9b872d1626235445188252a2e2b1a164c16305a20b243f68af9154a23e490e9491015e2b4c34a8af312db46bc62f956e91f31fb455282c915f22beca218ad308b6233c8ce91af15e51fb6164816311f24e4c06885a70e7221540958b4716921fb458244bf848a0e9423c86c9097d23e64d884d511f21b1c47288bb12da510c551891115bd26c61648ab712222d1a413d44315451fb61be97048593058c3f689b10f4a5434aab964d193e48743438725023202bc569922f079a0eac18b965515d62ba41bd82a30592209c43189b493631fb40b189b115f526d6ab78af29363510c569869b06fe53e446788d511ae4674412881329ae2bac1d588a3232e485455e8ae9062e0b1e0e7872d058e0b2c1ac8119135b09940579384935358b40d447ed82c61fb44d3c7a513370f34b2a81f88c2b19f430a47ed82c60b44a21816313361fb44d38ab88fdb269c55187ed1551269e48889989343027c55d499b934224445a489a11222465c4518adf1592266c58249a5898e2eea4d1c4c700412686ab68ab9232e228cab689a1242e0ad455149a195be2d645c2899b848a073c514499995be2d2415a8966932f131c5584991898e24924c7c5a717fe1e624c6c0930475261e4c3871693130e1406288b5292e4e12110c4d104411a7e1d3970083f35434352964d03ce555c34f80c9070a48bc1d583cd243a4bb41a382bf0cce07e4044823a84bb073c12e4987ab1225624c2c4c715bd23ee2df88fa9307259457c497fa4825cca4bec5651559258633e8346920742cc4818f68927f2b94a7c8b5492771a4434a8ae6923f4bdc825490b874e2a92443c4c9110d216e02489608e730e9c42d43a38746242a10ac17b042909a62cd8da0811b01740464043808609a22d2c5a50e710a561db8294923b0ddc8c943898c320e223ddc5210f750e461c8891e901708a44f845f3845217ca3a5c3b10e9509b69f08249070609b21edc41f07b506961cd81a4811b18fc04646ad836a5e32271c42725751026068810c849b577c47441b187320e6c5bf4163849a2ce412681630362132c596424d836213440b18221898e2cba0b1c93f02c6088412681b5155d09361108b39049a08840b1893f155e0e6c2d28af1168224ec94942738b3a09ca126c2211672093411081e315e109360d884cf0442058c49f8b771762213c1268b6684e70de424b4221927e058c0d884c704e208842cd8ab116920de42d48af307321c3c8ce95e113b25762138c1b51561088649f81b1098e058c1ce859b083214843a48af3156206542d48393049a2b7c1bb8245128625ac4608839107620fc271919d10624894411880b027a4624ad591b12e92042458280d504fa1da43b2814504424c8c56487c90ce2027c0418ee4849b0e4c2df86ad018a24742f0827104e6508c28a824d013e102214fc29f1a3e132c689429f89a20a7a3f6c7ed29f12556a7c8ad8927f1f7c0d8481b811604023efcb210f2b131c59142d98ef22c8a0d8c7950fbe06c440d82d912aa24fa4bac6912dc124fe57d8dad1549206e0d887df0f2a2bc42cd87e3027a2ba20afc15f057d1f7e0d882d90f2a206c3ef859b0fcf)) (q (ReplayFast.packedGroup 6 0x4143d38800820b1e9ca3740db800e510c06d8ae5020a2be4594884f168d041606d8b29073a1be455b810523424674b4b94e9092104161ce8ae5107259ba06dc0db020a2bb4363839303822aac02089691f89070616c8b20820b036c0828af115ba0ddc1cc89431072205c8ce82450d8e5754a7491b30fa22c4c59d9659155d041606d810515a61b1c3cd410581b61a5490e80af13861f8a06dc0db15b2515c55585b507522c8434a898b1645036e38e86f907261dec90e80db1546247455840db873a036cb3796c9077e24c456a832115760cbc56b40db873a02bc13b8839107620fc8d0919d244a22ecb4b95ab2d3e53a48d895dd00ae1b04361873f0e8a2b7c34a969b04c20704121824701b61f5c3ed889f264607440e9865b028a130c08282bf2ab22b043128abe90c3078c591485f9562010458a48278e8a2c4a410d11b22b610dc78f481ba4aa0b94b884815881a1fb2400c6e10f72400a39bd73912ee1cda3f6c64d24820a6a3f1caed2a5e2bca3efd52f06562b223a8c4750c8e11b237bcb1506422c8a2e1c3452111001e00386f70f55001e37b8b3d16a62d4434885c30c522bdc36380068def1d44a2186b90dee2b74afd8b3e8def170ca2186f7127e233c8d0919d059a2adcb4b94d30923577409f849116991f6633e8ad4800f400400390028f731b1c4b2475196822d5437bd4430d7224ec7e14207840e4ba2316c3990d45170e37b85c31656510c573891d1691170e37b862d164e2c84a218ad929f2233c46b919d1176510c56c85c31556515c5768735910e2c8a316c6f70c5a510c38ecadd123a2ce2316c39d0b3e1a44316470580321b4237bcb3f16522d541ce859f28861a8c57246d18dbe51643688b188dbf2d2ca2b8af48da3515c5754699ac3a2c72346d02916a919963a389e687430e843a392868a531e940fc4495849e007a1eac2bf033907b6429815b01c207b4303816506be02fc15f8161274d0e4626a86ac86e70c5c3a189e686af272444a43558f56277c970851308e10d46074815a869f11e436291f9240212ec29483570f710bfeae380f885c7166c4c84163870a4b5ca3180e90e66056c5c695c702c64d62156c2452c760dec1b942a781d259dc399404b8e66012c186836106064b5a152c8e7098e51da0b1c071137a040209ed21d016e327c429816481671d5c512400180020a9c09e8b0302c6006455782a501662c84b648839233a057ca6b8b12854f00040598b2112b62d0413882a5800202cc5908163036a0064557427186f20e742d395d906aa1c3c41d919d234a0d44ba4426586ee0dd460b425d93025aa20e5c15f107102ce2df81630166271c00083ad245e1eac90e80af03962384912877b15ba0eb490a83850cfa27044e58b0301ce228c17f837b158e090c12e41cb82c602cc0008019155e2cfc8d78b38816700040b196a1168207dc3f640218d2a34e2000c0010b761a240b14001800202cc55581630396008455b84d504ca5244551869529ea09c2132c00102c602cc0108ab71556166c4008ab08043072c90e80b7193e00844be834f02c9008690e80b7193e265c2cd8021055a2aa20e5caab073a169c55c81cb154653e446788db233a1f04ba48265156e13541c087692a9909962d38aab073a2ae40e58aa329f2233c8ce879f0d7e5d244cb954d0b7e1ebc4be87690cfa13cc38a90fb0ce20d2a0e5c255104d02ce05981cb2922058c3ec89ca83fb13542d3859b0d8a55bc42f8861233a224c45c91f90b8a1d9437841cb816607f40b140b382c65a840b18001157207dc55194f9119e46742d389970166517c1718aa8816723b40fb8aa28003072c00081b5092a02cc5949491243a2b64057869512da2c8a059c49500024874057949102c651bc0e5874907aa099434a896d13964874a4891971146010c5828ac90722484c32b80b284cb1d24a488163168e272c0b1892b243a02bc64f811929220e1c96b877b0a42465c451804316162b3c1bd81cf202203cc17f8243054a55bc40a8264854b0dec23c83a90b5206542cd86870d321a344ef87252a2e20848ce8867106620c4aee86d10e3a0a9415343d5875252442d4859b15ca2b7c23c91af0d8a239447383d51da61efc43280d1097617141fd841d107a27044e581fb02ce022c03b4495839600040da849516522caca218ad908b617fe467919d0b8746bc591449582c60eb40e588fa87232b2458281cf202d072e00081b502c6072cb5087df243a02dc64f96a1036a166c1638b0f004215940b2928d069f039c279881a858f487405b8c9f055b059415680e72aae277c37e873084df04ec1378730839700040da82c728862b6459594f9119e4674aee88d910ca235c431869b0b3616fc3d781cb0b862c8c2b287690cfa55bc94680af09e6040c87d809f06950b1e0b183ad28860d3c2638b4915be53e434d837f11aa235c4128813133248548cb88a3062e2c141638ac8869f058ca2180010b5226fc171c3ad245e0e142cd919711465bfc171834f161a2b440e790110e0a27040738390869f1a6caa694f90aca235c41e886309e6404424a81cf069e2c1224acac9069f1474ab742e395ce2b54a9b88d910ca17142b289c105c620f2134cae7092a2b5a0e3c317050a2b5a000c001038e22440b1919d2bba166c0af8967231a1bda0fec3ad11f5071e2d4859b0e92) (q (ReplayFast.packedGroup 6 0x543a06dc1bb023a5acc06d411d956a06ec06d8007034e09ec59e859f04da2c64a6088e1234a4864584811d03b22c645668323156a5304472881911c620b43a283a903d60bec48c81a306b207e414341d983ee2bda08ec1d90672466408e878306c909b655a919716124864467919d23622d14369826d15ed09ee59e81bb15c60bdc584872d2a1e233c8ce827b0e5a543c46a8825119e46741bf869b0b3e0b641ac824515ee264caee86bf0e7a0da456683292a210b66a8788d710260dfc34d825f039e228c56641a78376036c5a9964d16a606ec06d922b07562c643a28ae3156a16d41ca87a5079a5a8457b82d916120ce456682f3034e1e82179c1bb01b65a8497942d98376036c91583ab16321d14b508af7156a16d41ca81950d3e23840fc87a084d316ac23c84c51b4906eea2181ba83f31b4c5a241bb83762d4c59e8ae304d21a6c59383790b3e07e457b80190f12233c8ce83510da107e634d81f9164d09eea608b1884d306ec5a98b3d15c61a6c2cf8b2706f21e2446d87c1156a0e6c1dc826915ee584455a869b0b3e2c9c1bc8789119e4674aee873d13261afc18b9545267909a634d81f98b3e0de43c482d9119d076e1cd94fe837752445938ae306ee0e745a285b103762c64b0894be83a7039caac81f5137906ee06d82c715c62bdc5a28b27048a0ddc2d892170da623a408687c101ae234455a813d2d25036e06d815f138e036c0af8b51167a001c5a28479099206ea0e5c0d71da506ee5a88af7168a0e0c37085b1074e1b241db879f1da6239406880d70f7e22ec55a81bb09764e4c3fa8b4b0f8e1d0c1fe91e116662b34041809f29ba1d5c79a41a791ca2064471882d1235057e0af80db0c521eac59e8b51168a132406d815f075a48545718695193e069c07480190e660d445a587572b8e4d643a1810100e2434418692030109069e36285b1048e2ad20afcae316a22bdc59e86c7034e2d4c1bf815f2511069e5a88b3d0d2a036c0d38ab510aa2d14b6588ee834f2d4459e85b5168a132425f40dba886036a0afc4c91689036e5938b51167a2b8c34a952f1689001ea21800681632bac3a68af480132d245828b150b3e52ca003c00901b6001c28180b115e21ea4166922f16722abc1d588272cc502c63d484f50162057c16685dd155216dc3dd8ab282bf02c49ef815f12c105d63a18af482bf4f7c19c80b1075216d43d484f50bba16dc3ab8fc903f2261c338823501a604042cf80d1034e1fa48a4817515d1034e3a18b4e81631ea4a244009a886036c003800901622c8427a80351682034c9f18b3a81a71d0c83240b189ea02c456c80351656515c55585b5075253e446791a1233a56ac49c94e928be03445928b0f01fe040450981f303f602fc05140b181a602c206ac815081d02c601a8ae70b3e515c05840d3806a03542cf80d282575564093c38b1f5a049c1ea40d589ea4f8c33e8b4f0d9e2c32004c00916422b74578884f1671002606d815f0012167c06a8aed15a60de434d839d0f12233c46d919d0f8253a4b5486df021355b457540d58f02035456c837915b20424570956d025609a456b851f15aa070613d883882131b3c3dd8ad5115e2b5a06ac1c129f2233c8ce9217164500262cf800915da2b4c069c39d0d4500262cf800915b202c6551894f0fb100261bf869b048a07044838aab032a0e94a7c88cf11ae46848ce82f31062204cb4b95ab29d2098c08480d501a602c4004415f81b6001c0af884316562b9c57d884f169105d657e8b0516022c1c23c80d7098a12f20afc0db000e00d45738afb1572076c5a440dba88605d459e800715c6072c0af8b092d422d4c8cb8b1903a62ad400c80da83a70dfc1d6967929f1057e003817503962cf40e9815f0032058a0afcab516a6167c5a98ae306f60eb439694b12432287c58c88cf02be2d2a0e9c00702ea5a840e5cae302ea2bdc0e58ab5075e074c5848b45232e466436985b116322b3416491b528bd074e0e58ab515c605d459e81d316a62bdc396950f119e4674168963b1695074e0e58ab502ea5acc00341cb95ee2b8c0ba8b3d03962d4c0e98b0905ef465c58c81dd856a53020e9cae306fe0e940ca8245056e1cb4a8788cf070a20c41518b19114617ec56641cb95ee05d400387a503962c241968b190e8a598c5a241cb95ee0e940ca89b316320c7415187450b6a1a7c47087e910561e84ad5827d05ed07062cf862c82eb2cf400381c102ea072c5a9859f16a607241e741cb82ea067c0e0417583822c9c571837702ea2d4ca7c88cf11b61f04b548b1906a22ad40ee864e82eb2c9c5718377038209dc0ba813d16325aa441c919d0e0905d65938ae306ee2ad41cd817516325a4cb6a411b823653920bacab503822c9c571837703962c241978175267a21120e5cb270d9e5b240e58b4a8383070457181d316a6167c1df43cf964e2c64b498973079e1cb458443bf964e4fcc4b9811906a62c220e9c1c103a50b668ce9217168907065938af707320b6459381c1027a2c643718b4483832bdc0e08ab485b32d4c130c59f0d4507060f18b4481b71eec5a54007800e070406d826110aa07b45a587bb1631098606d8ab5000e2cf45a8949115c61a545a284c92aa9091e1d492108487044c4bd41c183823f2a0e9d49115c507063d980db800e036cbb987a703822e34289948a8383) (ReplayFast.packedGroup 6 0x414a8087a70f722bc434385dd236623740d84043809606ec01780072886091c49d93e309e220f402184f1005a16dc91080af09fa19f42cc847703f1010e3468b49157246bc46e8042848f16dc08295010f4e1a843dc86e10cae17742b79587107a19748bf41bba88600bc02582cd005e012c00381bb167e2b745578b39235e238447291a51032292c578810504ae2d020ddd221015e09b433e82470b3e06ec46788d7233a218c13d8287169a534c55b4287927629b213dcab129a62d0a123c68d16922d5455c84c90b6224ec123426d870a4884bb987a7061e4b846e185df09e203dc41e840f2f01095e4dd81a6844b5aac0dd421b875207aa0fcc59f1276134c249886311ae06ea0d8c4c309e21bc432e8b2c811f53a447091a5243219f457f402f811e00bc0d8804a83d70ad4a7441b189ea2c8401a8b2b27c62c940f58aab28ae2bb41d381b083d70ea4590803516562c940d8d44315b20dfca7488e1234a06c20e2c489090653120ddc59f29f2486456a408f805e012c04784f528862b7433e93e316062cec1bb976682130914ab0408fa88600bc0258109011d047e11294f881b71a6c06d94f88213210ca2b81a1023e06ec5698afb0b6253e4467919d29ca5184084817483770684a2b8843023e19f40f6816d0a3e485c47088e9234a1f040d887fd15cd047e5798adf073a2d242cf8279071a0c84582838b10bd023e27a808f023e0de40d888cf11b61f049f1919d23420de41ce94e915662bd42da95dd2362530439e86bf162e0ec40958acb03e6558c14c80d106d626a2095c32b0771047e01a8ae7006a13d408f93e3169d047e1bb8ab9073a534c47487c10cfa47c4586408f82560de40d888cf11ae4674409921715be1a6caa8808f015e047a0d8c59f29f21e1c39687d8825700d45738ab91692043612285b502190476b2194f881b757cc46b408f8b3e0e641c6402fa88600ba021c4d30cba1bc2017c04b0086023c0178b2928ae2be41cc8b3f15ca1a6c2cf81c4805f012c0219457011e00bc5908ad903762bb2017c04b0086515c003808f03420de408e8add15e21a4c1cc82450d8e036c1858b130de657544068839119e55444dc87fd0f0a00bc10d81b9279a498c3f9411d8096010c04787810d721a4408e837928fa235c45d88130d22515c37087e3073209e43638ea90255023e0478b5528ae2b9457c824516520ddc20a83b3168e182c36983212baa20e43fe408fa8ae023c5908add15e20ddc1cc82450d8e036c58995d510720c841c040dba8ae2bc4ab683b316764bfc2d68408811f023ca2b8aed0d8e0e9c56c869516461324a79408fa8ae023c34a8ad3074e1b1c56f86e108f2132490b8ed311ca034445d92ff0b9a0ecc32e8ad715b61d142788a130eae45b2047c0db28ae04743f18399082a48741d980af06ee1f8ca8a9225107622e41c088870ded010e021808f167e2c8456e8aaf0d260e6c0d841d98d8e264a0d8d5eb034f19f4581408f8086069c0d88ae5156e2be4594839b0d360de42cf94f911ae218c5a38479011e130c24980af033a0e2c8e78b0a811f2ca41bc839b29f2023c46d41b1808606c45558ad90bfe53e20d8c0430b3e25d4467919d0f02069c35c969f1562167c4ba88cf233a5a7c3c0893b15be167c4ba88cf233a577439e837913261afcb4f839d11b61f041c0831715e606c458a831f05da0c645648b05024e07d482d41b183622c140bc9545159106c61d8812703f649b20d3c2770b3e069c5948ae503621a6c0e2c38d2dc22c2c46b838b10262a4c0ce41a7834e2b640ddd4f911ae22ec39a41a78b3e0e641bc897511ae236c40988bb0f82234429c878112762ac40ca8adf025754544dc8887015e095c08fc19d07162c12021c1a700862bc45578b21167e0e6c56e8b392d3e23a43e08381062e0c9c195832116062b1c589812705521d2c07394ef0d4a4f6a021c04316aa2cac49d80dbaa5e2d22021c04b00862adc64f921d016e2ca45728377073a19f40b28b0b064e0ee4b848839169a46742db85692bba1cf44a5408f8f820ee4193832b161604ac56740438096001c0218ad90d2a2c8c26486c5155616d41234043823e069c06d8ad315be1324362804309e220f432e852e80870e7456f920111d21f0426486c508f23b4c068811d0d0e5434047832b008604ac55d408f8d0e327c4ef9575073a0ee429783750cb2197432f8ad5107a2aec093972f011d036e64f921d07261a542da839d034e06ec06d84c309e203dc0799211107a216c35f829b2482080c32482b281b71a54a9780db0fbe0c9caac81271609036e34a952f06ee0e74b8483b901b62d0a021c317243a010c14a851f03e6040411c829b013e071482541bb8d2a1f8a06dc0db107d069e0d38b3f15ba2abc12286c70b6a26d20d3c1a716aa2cac5738ab912760ddc2da82b9101e557c58641a7823e0e9c0d381bb15ca2b7c36384790992072a0ddc5b5048a1a540dd41a78b6a047412281a703772d1c086c6d301ae04320d3c5b5236651fc47084c9244a265459141a3864e1ff208fcab715562a8ca9d8ab0823b2b9456c952f15bd036e45d8a13023d012ea2181bb023a2b8c06d8b53167a068c57b801916965b2c3a194f9119e467436887990d7e012a0d1c1bb023a2d1457180db16a62cf40d18b19056a51820d1d56d232e2d2c584872d2cda)))) (q (q (ReplayFast.packedGroup 6 0x42a98b3b15c21acc5a14535873614d2141c2830b46256c5aa8ab915ce2cac5a0837707361354945445b8002116c59d459796262b5ca7c8b1c850700045598b3b169a2b845a785a9050502ce05987570b2e2c5a34fc4e725291a361d6805e8c971a4453641b38a2e401c0d984a889ff02240fa8076836713fc0d945fbae721cdc4bb87fb0d9517c692793b88b97129c07f45c1884e451224ad1fb2e910c3607483b5061a0a5c32186da843b433410e8eee81671484059436b892a59d20ffc6d903fd085e10b9275147d044e1b5811281bf03a41da93c5061a0a5c90292030c9a037a2c0c997155d0e86af88141234222442e597650b0217041d044d78bf62c8222dd61d16250ece08080ff010e0aaa0c4d299025e472405b80bf057e24540438188848f024412342e985d2064213fc1e316910896960810283b31a4c1bf81d882eb05d4921827e82eb089413f817504fe0894605812316e60ecc63595050e5e318a1d9d18b04fd0e360aa838c85c7167422d84d728f10b264d59764844b471c13f415197fe534a09ec59b0a69048e09e81510246471c0bad51d18c1048e0a8812315d229640008af915e21ee40ba87490766192a091c1510d1a2ba4b59919714b20004578895b15ea2bcc0918aea832f17c4b5341518d421a7c112867d0d46510caf486c10da60b8c0a8921711ca206436983a7048a1734450819719961a9416442e38b4e335c664856105c51b061d38cd11832173466146a5870e47d234fc67d044a169c351800116061d245838b050b361a7a351d51b0d4319f409e868d0d42510c6094225a8860894a8e82250cfa04f460986a18b2632bc658921711c24694a7c918b196d0896a2182248d3f158449242258d1a5acc33e951b05a22c0c5868b07074e0892346c67d027a2bfa333d70d23a6031c1ae81ed09ca04a40d5865bac7203ea2f1c8090bc5192e2cd898e8c5b08e450696fa8c4b1584b9245fb95b20e9c2e68b288bbb022c0804587a8b22c3a152cad908b62ca209ec67d027a1774631859b0b0e169c2478c6718ca158415289d08bbb164c2c3c13d04ff19f4574413d8cfa161c09e8593091e1774a48921711d21f0447288190da60e640a88377048a25ac3fe812b04fe065c5e9831703d2026c0f382368bbb123c36985dd2886054660d8c170ac21d0c2cd81508bbb0e64122896b032e32ac65081eb194904f62ee9443027a30644b58ca28bbb164c661848f0732334c66681eb288630622c3c67d076e17740008b03160e161cb1d8b0d11d204f4a4887c10a3e1ff456a45dd819e2b544b581ed15f90b2665082c917b117362d386c70d2a20722c3c5a706f25c145858b050e72485c36980d111c223948d287bf29f209a456a8b0109e636521d9c56115e90546263898e824715844d1406d87660aa4ab4833102a201b442981228adf1d0c47e45538b4622b21cac9b10de904ce1ca8133072a054c048818a8a7314ac5864535aeca5adc448452b8b3a09c215dc37b02320aec4d6435b85460e7c1ad8f968a0713b4260c0c701fd12fe39687751186231443a91a50a690e961d2949884b30a8c1bd883b04b2208cb6842b3aa0604c415944bd870a5bfa12cc839107620c48d28258880f02440c088be83c340440f084068977038cb44413989ca04e2248cf151e5e107c782440988ee1022244c35f1efd045e1af8116801f003c0058172890704c40c5447788ee25444104477885e10ec21e8f00882b3c7c39184291e191026b878f1c809301241fc432d96da0cb45c443cf801a56a2045c0950116007a1dfc64b00450e56ab392990fb900bea48802e871f13cc080438d8312026cb34402f8cfa462c017427b8ebe4072092c2af024a4e9a0afc0d1021100be0af8529005d07061bd81c10ff907c61d491a1233a56acb4b80d1027e558cb1481f0805f0e4cb86802e82bf09eca8e815e870702742bc819282bf09eca8d815e86d3158c955427b995a09ea19cc6c72d7d0cb60e78b5c863f027427380fa8617139c2bc83ef2ad50bee2b188b680fb106403e41b1864e06c217bc2ab01f507c61d881f085e74e0c18a41e78726547c0f340ed813a03b2176c5532acd0b661028314857b04d40c542b590460ad2091c0e10136048c0c442b590761ff213dc00704f6490c15a41f9866207e215cc37906320af4aa94197a38655a42d084088173092405c40cb8492274c1c780cb018a065ca268121043104b60968198856b1ec435c960921a50ace0aa8188854f0e74b77429585460c64b7442878dc209b213dd18b000d09b636390d681731ccc0a383b501d205240a782a70172513212bcb5d063e2e42123c087003d07e6154966a83971f04193838083770c9c4684123824604cc00f41b186562f720d3c31d0b0d012e1d4890a80871cb41be8a1e800f00bc02580430f5213d4a7d802f00960b34017804300961ea41e683170dce522c2ae81b1000e2cec5578b410e86534c47187bd0eea1cb40d34007a886001a004c6d30395001e00380430dce012c01787a9291606c42ba883d079a0c5c27a8b8d0a0648bc33e89c1023214444c383ab00120d1c04484c50cce103cbab41b18f52266a082c52b0981010e017804b0376010c28493e2808700bc02582cd037600bc0258043155e2ce4082944315b904160828b41235e239445d86c50d2606c49f141058b6e) (ReplayFast.packedGroup 6 0x157c27982658042165c33e85c516420994352c705162517160108597016212542e2858723f61a922e2c37d004217143828b148b8b008490b873911c223a406891a50f820404a7c8565134112565738b1d16560ddc38240b180022bb457d8ad301621254a7c459780022bd45928ae1169e11dc1ce8b17048a1a6c15c455f872a165c2e2855f166e2b6c58f8b1106fe1c122eec1ed0726487423d92ed016e1f7438784f30bb91c3e33e851f068a16fc2be84fb20f91bde1d380010aa61714448919d124a3e3c3ce46db80022bec3b38af48d4f19f40918aa6857b04fc15e466582a6062a312c3430325171eb5791cd2a6d0af62bc82bc8acb0dd4a70453386f206d447b4021a88600820d2c5a3034913fe3a686f689a3000459243698b560da20e0c327038102b600980ac891b0dd4246449781ce13fa23bc0011675102e2ae847683770dd40dd44078e92001a036c14700d90e564ad8006870705d463440ad803602b2178c4d502a10ba6363898e826b02742bc83ef026a11b43ad84748043547401042e38b460b8a0a8c5a90ac20542139c2e9032505b634a84d5072900860b6802104e615842b28c3107e630b2139c16d0cfa0084609918b186e54dc46c88650bd62d8c2d49505185e166c2e385c509aa134461a883d07e60e0a010c2f102da541433e85bf04e604c48c58199017e101c01083d707061892010c6b90f6a008480044078ac2159469083f31a2509cea828131033202fc13983d787e624b2139c67d0bd654140b682f123160f5cb898131033209cc2e38893234a53e45cf8cb70db604940aa82bf010e062c1598579066e34745f3931709a219840e78fb70f1240421ebd713172e32bc69385a911490e86310873a85e3541424b83a105e205b42f5867d080e0f5c1c1c4f3013a04c40cc85790706062c0aa83430ce25d1423a9309278a1a9a1ebc5eb02da0bc41d08407013a53e446b8863119e20a434d87812a0a19f435c83d70aba04c40cc818b015e0554ab78ce5173232c43898d2887af1e042df87b50d360f5a203c273107a1894b8a43a185e205b4a8285eb0cfa0e8441e840707e63482203c09d0cfa54140b68caf0cca338c09881990af205540c543a1995e01ec68f42f185e20fcc1788353aa0a04c40cc80bf12590bc60b685eb0cfa0e8404e835309e6462c5cf8cb71a6604c40cc85790706062c18b815519da0d0c15182f12d390d4ea82816d06a616fc8c58d330d721ed4010856107af15e48ba43a18bd654140b683530b3609cc41e862509a21714448919d23162e7ca698d3286a7462c69341a589a20692139c5a30b522e6a0d2c55f2a99008634d802082db0d4c1eb95050cfa462c29982730b3619f40b681b50b520e8442088650b92171c268855d034a102a1d0c78504e719f40b6839b036a16a4610870f234204c40cc9189027e101c60d83a10ac230441398125062e0afc04382b28a67305c4b88c4c834b0274098838303160c5c0d2435387ae54142f58b670b3619f45af879316d61e6c8c58b710f321cb41a98b650a66046404e857323ca2d823cdc3d70bd61e4c5b5918b0f3220f41f9c131282e101c0cc83f3016e24523ccc5eb07ae19f45af8b7100f62da23c9c3d70bd654145b3859b0cfa2d7c2d1918b16e21d9c2638b688f0b0e6c0da96ae880f04c42b684fd078206640c6818b06be02dc04384068d770afca8145358b4e25221ebc3d72a0a125e098856d282e066402280b7125a245435d448d872e5db21ebc5eb0b4e0ddca82867d0f2604c48c581990f0a0e6c29a879904e204c40cc918b19b20f5c193812502aa125c15f855d091914d62f595050f26462c09881990f0a19f429a859d0b361b3c6654785815e19f4b8c87848f33167447a4793aa0a17ac33e81b50262462c0cc9719015e1e163c98799175a1e145da47998f3653e434d88cf11ae4674431956f0f311e6e5c185fd8e8615842fe4793ae32169c5df856113a2239c43287930b891e664e88bb48f2726945d946ad8d26434a313c39b06ee59bc356862710711e261ee8fae863b06540a0831c82970ecc092c14b02490c2e04e830a858b233c29382c48f0b1a6c43494f88c4f46848ce8626881725c462141a5827e069209ac09d07de139cabb846d081604d20e5c39d2402072c4744527a342467429396968f070c946c541e1839e07823a5c2a3063257320bfc17f00bd0d6e23c88f885c7157c171431d863a1d1c1ad4737898e1d9a39acd0b19f6339c6138c732d660e9c2e68d0887470c7415183a28e5f0d7cb0b471d86ea1c1208bc58d022d0ad6122837506320ad43fe899f10761c94912962513bd04b6344873301d2163c0a78149057e02b4096801e8ccb1584332470586320a9a332c31d0cc9025606184e7012a03ea267c4cf2a7904ae1bb812a8def23cca2c45979122224c8ce91a528b2165a37ac6a3136e2aba379c37f25f91bc6463975e8dc72d545738ad106ae2d021d9c4bb0766039c15594ed003d1b7e5a6865f15950d5e34a84d506ae171236dcd33074233b204bc33d055207ccb56960f012e007c07195ee8db334cc0a08cec8da3315c46f8c588d970ddc46046c3abba5a5c49c873d12fd1b0602294ac80d701acb3f436b8e66053c0a4814701d20ed4048809b06d51ace3c9870b0f2d1a964aa8b208d4300043508b4e8d4700042b08ab28d43)) (q (ReplayFast.packedGroup 6 0x8433e8151010a04f40648174827b008400b80b1072a510c09e8043163a0c745734151872a2c0c0218b40810b510c010867d0162005c0428113961a086c56a408580d60eac90a8317288600840588395002e158409e8395010a044a09ec04315f502c60b6806b02a202c400b85a90042000409e8477169a166c1d495e509aa224444a95d32b9e46848ce88bb15c21d1449c8989162e07cc565413d82da005c010813d004205b433e806b02a2005caa081630b362c0c563949103ce5b9c56e416382c605b60588021000205b423b8b4d2922487457080af0d2a07f45a1416d804201ac0a88017016205b44518743292219f40f38c9f243a0e1c96b83170ef6068400085bf2bba238c3de819f0ac20bec3bb8775107a1964392809f0476277c2de83d103ea166408882be833f2c2c6c08b1a82db008405894910cfa079c0b68b03167e2b1c56e8743039e484c106901c82db166c00b802102d905460a88021002e0ea4058800115ea11dc5a694910b9a2b820a8c19f004219f40588017032a52440a88af116062cfc58989c515b9054633e81a50b3658ec0a888e309aa20b458587131635067e058806b070e005c010800129ba067c57a8477169a1b7c26a86c70a5d067e035838729ba008433e9491243a02bc0cf8af116062b1c1568adc833f008400b80b1033d06962cd82f115f1067e2cd816d880e054209ec13d08b503264888b04816711dc4888b42816300844d3806b80d60084059867d000202c40cf8b02816305b401080b30cfa06dc0588b0b069a2c32058c1b7004205b41ca80c90166005c2d481a106ea02c410881c705060d3449f81a5119d0846b0e8699069a2c6a0e3c375002e16a401096d3170220e4448957f2bca0c9456741b7804205b41ca80c9016619f400b800104222c1c586961d06f22bf40db81c710222b52108c02102da0e5406480b3000208445a786a1002e008400081c90ab62c5c3438532842302cc36741c78a4e0a1418b8534836f00840b68395019202cc00b81c90ab61a6434382c52dc105b6010816d016619f45818001033f1b3c59d416d802e032401080b30cfa166c0b6819f16164634582419f8b36005c010800106ea067c1c88b4c834b587429385350d96071a0cfc021002e0dd420381a482db0324059819f002e0084000816d15c22d0c2cd8626827b0ea409e41a5ac3a166c1d485a9032a1724ae788912342149c8c485350a5a0c5c2a7828508f22c520b6c59b02c70b2400b40df86ea207a064c017004202cc0008877004202cc00b80c90fce2bc2064c017075204f4059c017036a01ae00b80211642166c268879502a1005e01080b3155e005c0008ab30b46032455b95e511262244433919d09aa166c03540b180022d3405884768167005c010800103da02ca058c88d169d0216000855313222d243a1872d0de101ae1a78ab0802f008406480b1002e01ac5578ab709aa19f44e0933501ce0084557859b00022acc351947b0e860a6c35f898e80d7008400085bf0e66037ca2189c1070a18a45c6838f00d601c403284f7240602141868354802f02c406480210002005c5598ab70b46510c55181630dea2ae20b1c02128862a8c0008ab30b462abc2cd921d193e02dc33c81650d4605b41ab86bf04222a8200bc0210e66101c09f8017288619f40f6816316162b545868b052a7a2bfa0b1c6b90b7e1ec4000824904861ab4056cb4d16521d2c30540178d12163c39980e9076a008400085bf002e02b464f816500d61ecca7b40b1819200840588ab7154a2abc26a859b00022acc351874305d102c601086a7019216fc05883b7075e510c91089c101b248540db838f01ca1fd49d187c7027e1eac2df84f7083203dc0f683b7004219f40008781068e1d5c10580831dda1d0c1d1873481630084a2181ed02c6165c2df87b104421b84058826d034902c60588af082c70084a21822103da000490e8c9f015e04640b18af515c20ad458b4163804207b433e80010b7e058a110c4d715d9069638e8b1a82c71ecc1a2851f0e865a62064c02104420324b50816315720004559867d266a2a9c351837282c70084000816281a70e540008b4901a6131c2b0898e822700042a9839515ba2b7c39b8ae681930884010800101922aac5578ab328860e7455182650cfa2a9c5558ab3058e1c7455440c9844200840008689076a03a4399858f027e510c33e81ed015a044c06481a5161a2c0c5838ad5023a2bf20d2c021000209240d28b3b16421d2c58941a58042000412194f9119e46740d2858709a106960108001048653e446d87c111ae218c34d8495034a123458b41a5a9f2233c8ce81a5053d125627980ff020202bc04f90232ade0d043c18ac8853f51645884249963a2cac3a58b4e84872b8456c874b15ad03261c98c9f257e571c0b2810103fe032435940178492005c12142218042088414f84c3138216041c7c0e527460194080429f84420084353867d0002270414f8aaf1566169c2cd85290ece2ae214fc02100025acc0728553072a4e8c36d86f700ca0e3c27d4221a886008435380010abe17141108aaf15462acc025826583d62ae2110c1ed0042165c2618265092a088414f837d0d49157ea21855e8b8b1a9c2ee8aab0e422aca2afc0210d4e00042a9855f155e2a94558859b0d4624922afc0210002154c0f685dd0b2e) (q (ReplayFast.packedGroup 6 0x53a447188e511ce21e43df87ef0a6214dc2c481050db231f40a58b2a836f038c68e8d2d098a000469b84f5036a34cc0718d1d1a5a0ff42b18743227251a48af40c1800234dc2dc80c11a4e515c63e81b51a66038c68e8d2d0bb213d469c86c904d21efc472962e836b000469b85b729f9038e0008d3709e2038c0cf8b9e81c7038c000862b1a6d06960008d370aee2caa071cd330752038c0db419f800234dc2dc88f11655038e0008d3709e21fbc1d485ad0a4215d435e85df0b1e34b4595809d26161d0c0718c7d033e349cafe83ef0e0e1d449b540e3813a367c06880e701c60af40d4419f80020ea424085ad1a6e1b4c3d088e511ce1efc3f78269074a347409f8575000e027424140238efa1dfc0114175800230a43a68c5482db485c8c7856482d701bc812416390f60da46ab41058b5a0e9436980d70209057e90088e90f820e0209cc6951b2d02f609896152a0615b4a0b86c1019a062c0cc80bd1229037e09884fd2a0615b44a3892d121e06340ab82aa81a7490411c40c98812102c06488210866449a064c43f2e7d02ce000832c811f00040d88cb306522f92045c0011a320c9c65e408580025b1a040c09703f101ee2bd816a80d70e5c1be83b90c26161412c4043ac861e1a01dc419010100860009648802f34ac000c03b002e0084000807b036a296402186a702da2a9a021c0430002005c067803b004201ec0da806b01a6021400c80b315c2133c06f408580d6000403d81b5004200ec00b80d30976010c06791d314b2031cb8683b7156602140458165107a52942658aa12a7a03242768ab680d7010c00b80cf0076008403581390cce13b40d2406b8086000400b80cf0b4e008403d81b5076e02145528ab1021222840688503156d010e00b8001019e031c02185a70076008403d83b7011e2d3c57380190b762d2457d815f0b0500ee00b8021000201ec0da83b700d600ec55b8a590086033c1ce8aa7011e5b8c042407b82c6008403d8175003200ec5924175802e01ec25d80c702ea02c430341758042005c0678aab02ea0a942ff8b2880f7058c00b807b004200ec0e9407b804219f457f8017019e067c03581750f0201ea0cfc02102ea16745768aab15b20764594417582c6010c0108b2a82db006458340df956e00645a640d3956200645a140c984160782000c0430042058c33e8001161a14ac57f400182c6005c01080010192034c00c80b3019e05b2069c16301920084000807b06ea0e74b64825d0b8e20e455c8615169d01ee0b1801700422cac592808b164601ec58f40c9804220dc064400181be05d40108af5000204e406940df82c6071c0698021002e033c06f819e83cf04e433341d382722c920cfc90d049a067a0e3c1630042005c65680cf16922cac4278ae682eb00ec06940df827213b433340d382ea034c0108aa481a700840ba867d154e034c55c859d02c609c455540d38b4e005c010816301a62aac06f8ab682eb071c0ba80210b3a058c1388aec82eb071c0108afb02ea16a400b802102c62bb41ba80d313061dca0e3c1d303c61e04010867d02c62184af081c683a7005c0e980d3004209fa0e9c67d03a6078c2d48021168e037c58241d382c60084430408b818e139c04541c7960a54dc13f41b791ce53a20d2cb4d16862b844508af4833f2c8c56c85a51651022e34f847d2aee15ac1f783d90116244c0b2416d95c22d3c5a685a51685058ea8d801682a34c5ca1f8198827b2454a9a801e8253495c762806f0355048e9999257022701bc07c40ada3a604841d9403b80d6005c010803b0cfa2c2ca8d8cad019e2bfc5868ad5099e2c1201dc03b0042148403580172a36044c8e98733027e02b4344858f09765c342df87810f62033c06382b703da181c34f813b0486571ca52807105c60d0410b8ac48077044c00b970d06ba033ca8d806b0a42008401d84e50986139c0d5813f015a048c0f682428247167417183050de502b60f680ac8227005c010951b195a2cac38e81ed163903263678b2a80d7005ca8d802100d619f40648aff0a72005c069c0c70d5627544ef85150bc10326064806b0042034c2b08aab0e860ea44d793fb2ba2165425a8b2281a701ac36740c9802e13b401d406b802e01aca8d80170042032452c8aa7036a2bfa064c017024602ce07485028163031c276850300c6040a01dc0172e1a0d841ae91d3018e148427291ef035603ecae3803b02c101ae00b951b00d5023e59581b5157101ae00b804309da005c8e980c70a420084035813b0252023c05881ed09ca196c256408f8b3a06d41d4808e816316742fe8aaa810b2a8c0da8ad880d71c845954043995a005e058806b002e16a401080010b7e02143d5804308ee2d3c5a686290d221354a3f8af4808702c40428021072a005c33e815100860bc45854043802e00842df80b10f5601ac3148385027a5374a2183950b52158402186e2810b00840008085016619f458340b380d60084000838501622d3c23b839524320db41be872d11aa235c58b882510260eaca6e921515960c5c0598af503ee2b8434d9517039e1e2c1ac82ba8167005c010800101650216058806b002e008404281f70cfa0544089802100d6021433e838525ae518c064834703a62702064c06b010a19f40108017016205441ca89c101ce2e3439886bf0086034a042c0b1002e) (ReplayFast.packedGroup 6 0x34520adc92702b610cc20d8f1082b73c04213910c82a7460c8bf86ef22dd04ae1d2835703e606dc39581d8808f001c02391c70295011e0a9812b1762056c1088571076e18ac023415b82b6054a095c1530256056e0948d62825704ac8c58d6a8257054c0ad8cff06320844a21953f09e2312c1cd81950e5a09640958bfb013602f20adc1b50421054ea8e8d248253054c186800709d632b40f38129156d054e0a9815b0bd60e020adc153076e15dc2f5918b2a0a510c33e950317722f149858bb116de052c05784c306b5054e8c581298252054c5aa91c702960edc0da85770c164c2c0a08747111235d42788163105d054e09485af073606841db867d02960c9c0a981b50aee182c98581410e8e0be427887eb097d054e33e814b076e001c27591d326161444bbf86872bd504a618691c70237052c01784d707365414a21821129fe0aea08bc02f09ad03961ce811a81c319f40a540c3802200bc37387b101860ce4b6040c38dce00bc3d880e9076a00bc09980192886056c0d580c323a6031c17f40c38dce154a05dc0e10dce0aa401780bb06d602440be8183030e0ce43708129075e4e8c1e381af022e1f7205dc2a90dce02ec06186e101d2039408040c38dce0aa40a98339076a03a43999573020203e410780c309ed054e15486e7005e04a63d890d681cb164c27b40bb85521b9c09983af2bd204a405d84f705ee040c08080e906721b8489e8f21084210b488f9163008a3d7a05dc6e7055200bc07280c30176083c0a993a281cb1b9c154802f01f203940a9c7dd075e1eac39783ca81cb1b9c09982a901f203a437083392bd20ebc09480e107ee040c1d7802f02fe06bc25780e52b0e072435796bc81cb1244072842d084244b2072d14d08724442070c6e702660aa401782db2bd22ff40a9956705da1ec419c86e101ca03842829177048e007c79b893d086e44ca16dc6e70552156c01787ab28a65bac1e686a9000a0b6a2adc6e702660aa401787b12886164c2a9c5310d7213dc8b582f7899a134c26842db804219ec8c042b98ae2011a099c2a90571011eab6945705b6559c0a9813305da03844ae8505003e432c12386650322011c1a1898d270204142ab42b98572510c0d242b9857200441ab42b983b20e741db82b9036e0bdc24a8147073f153c0af42f7805e07cc34982b9036e03a41da801106ae0bc494b836b0e66102c0ec8149029e53d408e84c305ee074a15cc02f03e607b424a839f00220d5ca2181a5048a1a4c15c81c7238e0bc21c6d44318590b663a188bc85a3011408142cda43a1eb2154c2a909d60abe2f581e6855317ac00342a1805e0b8a139c02f0d721ec4298900084a703c413941c98bca59ea0b0c18126e903661c287a52a3a2422008c2d1002203640b093a281b3488405b80bf041e05845c695c70202072406c416181ca0a82008c385033a214c1a8838529ba0ebc05f82bf018a02dc0b08011055e094c2fb85ef0ea60b620e4c2cd021e04be2768006821f00bc3d54011875e043c9c881af00222e32087c3af070a16440878b8c81030aa48e4812f2bae0e2c1c640018a9e0c5c0e4808100020ace04d82b28a9f001c1b9832714b20d0229cc61d0c461c5a191c323090514de1bc94bc840b021c04d82048a671cb41a043eb886614ca0d8c43507d621fc2674001800206c229ac00120850ce60008338805f000401742578002095a003c001000d136600084d880cf0004033400580020012299c0012b4d14c600096088a5f0004653452b80022f82294c0011a0d149e0008ab48a3f000457144fb8002303a272c00116f913860008af689bf000464e44db8002136a26bc0011af913560008d6889a300046ad44cf8002159a265c00109c1131e00084de898b000463a44ad800233f224ac00119e9120e0008ce888ef0004687445b800235b2205c0011a9910260008d60880f000469743d9800235da1d9c0011af106e600081b8874b00045d343a380022eba1cac00117210e460008b88871f00045ce438180022f021b9c001164d0db60008d3686b300046914357800234621aac0011a690d3e00089fe869b000460e43478002331a1a0c00116110cb60008cd48653000466e432580022d2a18ec00116310c360008b5085f700045a942f180022cca174c00118510b8e0008c5c859300045b642c780023142162c00118910af60008c328577000462d42b580022b32156c00118050a960008bdc853f00045e8428580022f2a141c00117c909fe0008c0884e300045fc426d8002301a134c0011ae509960008d7084bb0004681424d80023002124c0011911090e0008c948443000464d421b8002324210bc00118f508460008d66841b000468641fd80022d120fcc001176d07de0008cce83eb00045e141f3800235520f0c0011aa507660008d4683a7000469f41c7800232f20dbc001190506960008c3e8297000466d8b0b034a335c2db85710296176a0d2c00119b62c2c0d281b5aa0604c40928577016e0554123818a834b2c2ca218c1f195206941c98cdf023a541466441a587822c2a0a5c14b2a3a32d20a5c3b70f5a462c585410592c6482a071cb8d0f5903060d280e31a3a06d46998563018206d469c8d2d0d8a34cc3d6874322ee4f6c8bc40c1800203045cf81b51a6634b42d580e31a3a0ff469b84f5036e349c1d485630e86))))) (q (q (q (ReplayFast.packedGroup 6 0x30f200dc14119c2006c5c580eb1621008e27a93e2803712540998cf709ea4f8c03f8495107a515c637801b242e33c200dc14119c2008c24a883d28ae31bc47487c112f240bc3fe801a80471254011883d0266210c67b402382823384011814102a633820a0c011107a12540ae87a909ea05020aed51b19de125467b8133107a2e2c0ae87a719f2167c348944318460dfc177899282bb18a4637951b19de04cc5c5877919e103ae0d0883d01d61254a9f807e82a712543d180eb092a0506a7d807e81d7125427a802399ee33c448e801ba886308a00ac071002a050400d814d034d006e0a0927b003611d40ae815300460fd400a830300e2492c075815306c60c0c038968e82a7054c00a8a130035054e00a927b0282006c239854d02ba0c0c038924b005e1a249248169020604047a4828f05120dc41c2967107a21c4402f87b102a5006e0a0927b003649040d5417ba3520fe200dd241060601c40ae9365044600540e89329248e05a40bd801b171a0d149ce823083a30c0c038815d2496006400a415d8282005493d830300e25a2c32a8653035605ec0ae81a7857e040a0bdc169022a15442db82f082830054181807102f608a40a08a170b76491c1a4414189fa00569e2801480ff1d5ca448fc8802b49ec00a847302820c0c0f4813f062e069c03f840a834f0c0c3ab814124f600542399489219620f47e4407f89fe125200ad27b060601c40bd82292c6a17cc00a9673042a232403f945708d60254017805f0e22172cac44141a4f60c0c20c81ab04520852021c72d06fa1e0415b81d1042e050419381ed098a079c24781a70086090a0f3c7af098a0d143a296de83a3004427281a102820e14396951b0492167c90c904711aa131441294dd053e510c5c6889709f5050627284e10282069e2cf95050491050610b832707521cb4309411d866e0aca08dd2170499045e1c3965c80f71ea403d402180425272070c1d906ae5a1c24a40df84523eea067c0df0179020601782fb238e00bc06782fb01020ecc1b6808508ee123c0fa85b506520db41ba8397297d02060178477019e0db404282fb0652017c04085eb03e902063a3953902821c4c068882f1b3e21ec04081f2819f00bca8e82fa81030da4134405f861a03840678081022e00bc02f820d05460df4a8e85eb28860f04a82950306aa0e0415d835d06c214c40578397032a0a64a178220819f1b8408d83d9025254741aa408183d2020418b805f041a033c1ec811d09fe017c106813f02821ccc1c0411d819e0f6402f820d022e020418b811d06aa0de415340cf805e046c08e87b106aa0884040805f041a1d14067814b067a4f24a5585352309033e08b805f041a069c0e0859f0576033c023411d805e020402f833b067e1eac1369601040221ac10e411b97fa0e0402f8211041903761bf81d10d2e097a040c0dd0236037404083d900be083408e82bb23ee09941d786770701047602f820d01020f6406e8117023a546c02340dd83ce00bc06e42818a6a435a0f3c08107b20d542d6805f041a1d34a7288e1234a032c0f382ba8103017c106808104422ff41c0821181960aeca6181e7822e53e4a82804682371a34110408181020344ab3838101ae099205cc02f2a31020604080b92bd20e0413b805f041a46c447288e710321fbc14083670dc20bac84140b9810209dc01780b8810309dc29a405f83ce02041d5805e8103079c1aa821107020c34040811a84230d54ab6812907b1079e186821103ce0d541988337029609b40a3826502da0882108c1e706aa0e0418683310235079e01787ab289107863f6841281ab035417681e1075a0c541b083c712c255644e041e1862a0d841e041ab8356079c0f082111e1d035618a836107820c5417683ad06c20f1c4b083150c52174c1b78251049e13ac23f859909fa0bb4a2b801509e2035424b89c08673434418fd0d50dd642da18ac9c1075a039c14b867d070a48541e0947a8617050c80a42ff869a53e41a342ab85560d3217cc7010f55077e86286eb218d00f60ef9317007a040a17bc19726590bb6176833505e7546c00342ed87624852155c3290d26052a143c3b1294d09ce37e86b8845f0ec4179420f890e3e2442584ca838f18ec9e141b99a861a54621415382a6250437586ed22f9053e0e3872d03e505261ac8347063212b204ac011012a00bc07440fb805e08ba074c6e701bb1ec4061c5352d8102e63d896c0812b02e407d80dd0186510c163969f11c246945ba82c50a3e12ec0748733012a083a07dc0dd0022510c15e40dd802203a405c80190e66030c06e840706e655a40a7814909060474155835881bb1a242c780c3003202e400880dd01f6116c5108b75050e134207dc39d073d037613987330172004401786e70f6203a413b81a106d6053c0a481b90fe21f5406e953d09860afc07d40dd81ba3dba155c2ab063d09ce12a80110dce1a24139858f01860a1e063869e8173004401786e70f6a02e414384de817300bc008836d00321ccc13480c305da02e40a7830b05c654ec26a42ed805e0db41ce854f02be510c17142db813a13c40814259968e1b1c579421183ce109479441e78356078421d84231e21078621f843d0b8106be0398315125251a20d5c4150e461104215913a82ff04cc0f0415b82b6249c437895682fb16d4b8241638ef2) (ReplayFast.packedGroup 6 0x6e62128000836f108c00041ab884200020d3c41f0001069620e8000833f106c0004193888200020bfc43f000105a621d800082cf1984000416389d650220afc701123d05761ce815e82b710c410741538b3e192a0a8c02b07d5038623380e080b301640e34035806a00ba0a7c2a90129051e2cf81c4826b139c09a4141885e0002073c16701ce07ec117404380860e0a045c7b30f5e1b9c045413f8b6207e209dc577000d04ce97881df25e21bb437790ce8127024c044801e822b064c003411182220454095412d800219cc20785fa8257062c00341178cba0002084c3370cf503ae01787a70bf10326064847500010396269800081c308d41ee40df8406000206cc3fd000102ce02184de81171e04040407f863a0c641a0406d88e606ac0004019802219f41a8812d0e6604fc00c945706820dcc18e874b06490106237815b0001008e2fd80008037465c451801b05da139200dc2c9048a0eac059801b03ea546c51483a28037036408b40018036546c000801b2a0a2c7a00dc001008220f400880230036346c6898d152886515c27a8843185a31e408f819e808301040008d15008201b4000801b1a36008c90d9443185a31e4689807f1a2e16dc17e811f1a3901fe00081eb0e863474b318843172901b600080411a26008ca2b8b95288605a461640418036510c0208c4100222ea40b48d408083006c01185090f5248bca7d83ab00fd008e0e9944300020d5c00882110749006e00d800103a20d5a00dc01b008219f4011806d29f25b14a218c148047235c43188cf0082008c91080af0022006c045859f14da2e8c8ce91a10046004441e94d32d2e577409f873d02a1022e8ce802300222e848d78d3a8083008c00880411756350ca218169188501b633e95231971008e01180011a26010468e801b0dce510c35c8d150002510c61694f911ae218c46786e701162e540ca806d0b3e16cc26484790c9652d44198fed015e0f8c27c85d5033206741c5813b0a2e553c424408b80020502036c6e7000201b2020c0230dce00043d3804100db050441e40418002008c3d38d130dce010463c814102c62e52020c02300021e9c68986f9034e2e5200dc02300361e9c0008d130d2a0e3200dd4430035008e3739443004653dc099883d0dce000480186c5060a18a468a4023826620f4a2186e70d72400400dc1b90d221a4c61c400180460e7400d80412cde20e48ce891d0cfa04cca748001076e2cbc5d181e31a89010633e94430046006c60a837523d630ea011c00100da00d40208001004601b2020c041003603ac03f80df01162b1206fc0df1662083455640df83da2eaa045c01b00fe010459b85b500da010400084f500360de40ae864f23d2039441c86bf0e8646840f895f51902034448b80df02010106000801b00da13d402081b500fd01b6000806d09d6011c070808b175103860708b3500020edc15c40e1800201b4275801b01c22ea4003947300fd0386000806d09d6011c045c0e101162cd2070c1a70001022e000806d09d6011c00d8d5702a6490c620406d80da355c59a80012a7e353c00d807f0d9e13740a5406d80020edc3c0929d16690106a9f8000803720f400082010726010400d867d03d100060ec800102fe0e941cd883d005e07cc02f82f10e5606dc06581a52cde1a4c41d91a5238e053c9544001805e000400d81c10002006c190802f076e07cc1bc80e08003510c0d2802f076e0bc40f98379021201b41d2839b011606dc00083bb10764694a7c950503a5022e084806d005e0edc13b812a80db0bc40a3806d03b2022c0db4109a8860694178883d028e55a48e181d9036e03442d0810881170e6401783b705e207cc1bc808b2b4617ac1d2421182d20692106c3790f020e741db94e911d21f0410083bb0a9e472c457902e840320f40e081ed0035070641e83b7041a0804a218211038225e456d4211a8ae25e4577420d8e8a0c84173883d076e1ebc2f5867d068a053cb6f4201907a0edc33e8979160107a6099802f28861be44218cbf1882070464241e3834220f42b892432a7e13d4a4387ad243a11ec05b80f7122a064418b81e3107246848ce91b10d860c120f1c1a1107a55fcb6483771829069e0b481a1107a07a40f18201056e069a100c1690401078e0f18201a88619f460a41e3834220f42b484fd0b6e579c41c89370719069ea218c2d182a1b3c61e416982d2069c41d83a9034220f40e8966f06ad0746a8e82f082d3069c0d0883d0fd25a5c09f88e10b6a0ea433e816903a21a6c0f5837f29f2054c3ce88d70e7a204c2aa8d1701aa488464080af2a29074641d87e9034220f466096c903a24a4c6a5416982d2078a0f4c7a728a2254c03f41e789fa1ada0d3d1a529f2068441e8481034e079c6ab81f309ea4f8c03f81b5000d079e0d381e3805e00d48c58b34834f068441e86950dce095424096670902069a0e8cc8701aa34720d3d18b000d05a60d0883d2d2e04fc1d491af2bba53a439e81d902a315546a240eb8656082c1db839d02d23544205837903a20eec41c919d034e2e94a6080eb0036510c33e81b5197605441a59206834f102ca2b81a7190107460b48d5106f2102c1ce832b107a515c64083b9107246740d3d2171a8905a6a2191d91b0505761db902f23960cbc57781e3165d054e1cd8260828304cc68d40eba886)) (q (ReplayFast.packedGroup 6 0x1f0c9539367203a00c438490170c1e0872018c6450c3619d40179187093d000e02b90150062000c2328ec908ae4034225900f00aa019c01593b10075045e01586091d86001c3e284810441034e9a7900480cf00c40018057202a13c4279865f00bd000e01885750005016e0a1901909661362001c0d3201a00c4001900f08a63b240158057202a182402d88a92452087202dc06700b6000c8078057202a034c8068609202200c408b901d0a8205ac0a190190c5e090a08bc057202a034c806860900b64044018863104861d7c18586ef2041019e0188003201e114c080405b8062000c80784531d92015c80a83df041652a410f900b02024e649bf901110da0c040a1805f0e2a1c441e2878f0f5d000e069900d2022015c1fd804100b6000c033811701e23cea08bc057202a056c02b865f2029019e80880d3201a015c1fd804100b6000c03390150c660ab408b8f3b1f121f9442386e7061646f44369005269e0f6c3a3901c822f016c069805707f60104078800280cf027c018405b81a6015c1fd80410062027c069805707f6010480a900d2022045c7ab805b0286019a02dc0d300ae0fec0208521201a404480a81171eae016ca078f3b07ca215c43884b500620f7c017806704621b9c3778481027a407c80b827312be09ac10386b0822f00c42908057202a18cc0788f3b1f12503c4238061254e4014101886d09664062069c0d30062117c22280572c0a001a069c579006300c40698ec9030e015c80a8117201a069c80782912075045e01880d31d92061c8058057202a143c3b6901a81a7015c80a81d103e6403c806850f2036015c80a875f054d00c6018805701a608eca5490151d9205fc808800709d60ad2069c057202a00c476481d102f100c602b901501a6402c0189005101607dc806403180ae40540e680311f16150c2a2900f203a069c806850f0ebe406a018c031201a143c80d812f039a0f7c08b901d0a7e084208bc0570ebe4052018c1cd00ae405409781a7201e0a4480e80f71e7615a480f80310c12045c0b3805f003a1c2c40190172452122c1f641cd825e07342be42118932001a097c057202a40440ef81b9201a403c287829104f6406a069c057202a0c5c09780d3202104be097831700ae4054108900d034e403c9208238842308440034239851a08e415a421189463d6a097c317025e4044106c4eb000d07de0d38179a482403a097c057202a034e0ef81b9201a403c01f806901a6028a02bc057201e05e47648469025e40440cf900d0a22474c7b0412f839a05e47648469025e08340dd81f6841b026c33d412f83ee04bc087901e83ef05e4764846900ae403c808819f201a07dc11a8181041907de0bc8ec908d2015c8079011033e4034287901b0a223df480582e105860d042b6832d01b207da106c1791d924dec802803f08d2015c8078235274a028c321806320320a6c7ab8f6304fa086a0bcc1792022015c8078463035640349f88f5a839b175480f417980ae403c0e0820d0af60734334820b02f21174806802b00aa00ec27187c5203248a415182110902001a151c60f24a2405a110d2290421083680f8057201e07040e6820b08ba403401584e3203200bc17c41cd80ae403c0e0857502f2015c80781c108ba403401584c300aa01e402f8101039a01f43e287c324524a9c10684c90966084481c901882f3015c80781c108ba05e480641cd8c72190480c886d200905e6373815102f2405c31c831a82f31b9c0e08151202e1bec80c84b304424af4ac2405788a23ecc76481792022078c02b93632019015e105932b1f1611447d982a3045640140e6901d003a201499182f50c7e3b240f18057201a3d5c28883c913da3df2153d31b20390a8e9208236839b114498d4057a6563e2c02b8451041607bc40387cb046a3b240f1946d201a14447be417982f206ee386901e82f3191c9958f8b08a219ec445900d04164c6c9208413203a4014764802b119904f601787b5203d0466999840d0201025ea218035800e046461291c7182e0c9c1628097181a04f402384f5076e54fc6238d8116ce00d44bc4119836a0b1204bc2c5039a19f400c8b67058a305c04b804709ea0a54a9f8c46812f00645b3839b012e1d14aee88e111d21f0408c409786420c9c1958c25182e025c5e4413d827a23a43e081bb0cfa305a08cc2c5000e1b9c33e8c1702f206ec5e48c0d029e2d9c08c9615188e36040e6c1b5184904f6b4f8c4482331c9404d82c5104646940e681190336066464f835f294a02dc05f8c4d027a4aa40da86d11b0230920e6c375133e0b2c61281cd2a150a3e36e80ba8507252c92a422985f60dcc02f834123a2147a0e1c229045601b2085c10b038509de295827705050a2690b82c684ef14ac191426d8c3a412a132c71f077d098633f808c84bf00fc1134255a12242840d290ba848f423c0e2908a830309540c08125048e02dc0cc425584aa471c1a1425583022e32121c4190cc508c620c84da845f106426742238832132a110c419098d087620c93c0842b10641f3421188320fa2107c4190809020e20c8082841b1064201420388320ffa100c4190801000621b800083e710e400041f1886a00020f4c4cd0001078e219800083bf10c400041d9887a00020e9c563000107462168000838f10ac00041c5885200020e0c4270001) (q (ReplayFast.packedGroup 6 0x15a018c0151d92014c8028055201e19540288f8b0006404c3b78769203649f480e4027804e013404f4027800e009c80a80151d9200c402d900e809b00540268ec880b7111c806804d805601340019013007708bc0338882804f005400190130cb21dc43b2900b203a017402d805d002a3b2401384432f564032013c00320261dac80d8765203a1dc4805805d04ea3e2c3288659009a005476480c90a2a3df4013810700761f0c3f0939f0289017600190130ed6406c3b8900b0cb2407c0268015201e04bc238405b841601e202bc4172039005603280a108c24054001901302b6015c7c58065014211248078461202a020c80880032026017400a8007200a1204030805b0ed6406c3b2901d060e4bd202bc065014211248078461202a18cc02680832022000c8098057209902860268083202201940019013201a028422a9015203e1dc4304876b0eca402c80d901d27aa401431a81b11efa0b5c16f9017090a1bbc069820b048622ac438822281a7000c80980650142115480a876b20361dc4805804d201a06c47be806913820582050d00f00060194041846b01c2013480880a1203212cc1018859110208bc80940a180060194041846b2026034c050878d0cde402c3b4876f000e407480d901f04ca0b3c34295fc81a7403c0018065010611ac070900d009a40448099041202e034c80d876f0ec21834805901d108e4f54953900500c2083a069c08300060194069846a81c3000c809863d0c72190480e9019200a08b49ea900b0ede406c069d395203d020e001901300ca119c80a815b00ca017403ec4e7000d0196001901300ca403c0e29015036e40440dd80032026019480781b72022071480a901f00fa0384805407d8006404c032900f038a40540d2900d0c3a482c7ca40658826000c80986470ca240543b2901c80bb02840c0404d8a42000c0269013202a1d9480e87712016034c0e9805d000e0fbc0328f8b0a4a403c328844f26d50196032830702de4d644ce404d8006404c0e9852100fa1154230900f0a46149480e8f8b0c8a027409b900b0ede406c7ae804c80fb034c001901303a61484041800707de045c322807d1f1604dc805876f26a2406a03ec0830006404c003848103a60fbc8068ec90056085442887cd00a201f209bd273060e5b5c28b41178006404c290901d1f02148c7c58a05201d020e0698ec900061484018900f0c8e020c7c08a031f15020e0698ec90a42020a069cec90006404c0e98521202a1d943b58771203a406c80593c7200a52a4029805d000e045c04fc3ef201901e691394a880bb000c80980791f1614948078651202a14843b5901f0ee2406c7ae900b24c24f1c80c82e7066e0cc4802862f03020b7c02e94a9202e07bc30286e9237a229c1214079a02a027c001901300f2194480780311d9202840c0815a813f000c80993ab038a403a03cc52100f1013600190130a4a3e2c290804d00f3405400190130ed61dc480d9273201501360039019000611842339011096607f444792c709521c1c3229045009a027c764404d8416406432285210006404c026900f0a4a00c47c5800700f2403422c84a720224ddc79d40798056015400190130ab200ec80d87c30e3e46f40698758809b01e480c8645088e11349e293b9246e40348089005046e3d5c14d804d096e04f413e8af2810700c4807808307a64032041c1371f1601440019013000200ac9a8901b01064d5209ec0032026082c19b855924c2406a09bc031082e403a018c003202600c40e3408390a2019e3e6807c8063000c80980670062082c09e85210a4a3e2c926900504264efc80540318006404c0188f8b0a4a04f2018c031201a020c22c81428107000c809816702ee402c04181370ede406a0b3c06700aa000c8098f7d004e00ec3e187c9237a22040b380d3268e08ba0b3c0551efa009c01d87c3254e404403383fb00f2000c8098f8b031e1494a1d8201200a12d40e1935b1ead04de033800300f22534018900d026e1f0c8de80d32d06148409e40d385ce0c2406941438006404c80a814302b71dc480541438006404c09e85251f1614849df8066827b00c4806805500f2000c809813d2016050c22c87712029050e80f83fb0006404c808806d00ae083c10086390c8212d480c90051eae1c049ec413da03e00c4806805507f6000c80983f1045e21f4953820f0c6618e432090152032401422c87010386533a097c3fb0006404c117887d254e083c31986390c82405480c900508b2070c9ca40678006019c80940318006404c033800307f601e41f184710c8a11b401884ef00560154809812f041619bc2ac803b20361f2438f8881045e000c80985210a4a1d647c5833706125bda097c00307f601e41f184710c8a404c9c3867520364d544268881027900c600183fb00f20f8c238802b00aa404c0188847109a214495388810f9a4d9c01d901d04161914097867524ee406c09ec22f0ede1484292900b2c060c1c7c5412f80060fec03c83e308e2404c9539367203a1914105846d00aa1c0c3849019202e18e4307867f041e14842928f8b249a40140df8213016a402c38c92708063000c1fd807907c611c48099355203611b4018820b0376000c809938700cf4074291936700af2164440822e8063000c809935520360fec03c83e308e211b401580550076) (ReplayFast.packedGroup 6 0x19bc0f48053005e09a2029c66f03d20394261861d0c32186c029879101d5014e33687ad0986187430c861b0cda19bc2f2879706ba0d84901881b00a6041404d81e904b2045a082c0390dd642540f18ee880a7130c14c88ff046608ac082803900a60c7c37587632105045e84a819f214903ae6af933f07c100e601c819f03823c0a01cd10f03c63c4a008d44300721b9c0a281172442004405780eb025a19f409c412d989e311c5b58c5917c6054a075d221171a1e9ca809773061e188428a851301d6177c07b812c827300e408b8011028a1b9ca2186b902c21b84252814f02b6052c45187570272237c867416181aa045a09ccd650272342a0adc20b097a025a0a7ccd9198a2e1c633837f02f9052e5ad8bf717b630145e7837b02f9045e08b8d29022e052c5cd85b5075200e40a28d21288630c434a898a8297053c01c414589d6031c0818117195a546c8e980390dce4c2c0c18b24822f00e437383b7022e13ac65687ad26163d6442e41178072001c147839d028a052c1bb953b176a045c0da8d00829700e400381452886313cb4f88e1234a2dd48c58c58828b356401c9443188e072c33e8cc4827b1c540b580408073510c33e8039027a315c0a581451af654142f5951d008e2ef40ed8d30828b462c01c413d826213d45c691d3033202fc2bb85eb23be03bc6cf822680732d341798b25028a056c0d083b7027a00e400380ef8cfa13d42bb81b52a0604c41e0825323be588c07880a7017e0d741b08343044e03bc2f88944807313d408080ff0072001c2bb81311b3e0b5209ec15b2a0a04f20add44309ea056c0598503055e03445b58b7b0eba2ed20adc67d28861e8c0ad85b102c2059c0b1921711c223a48d287c10ffa316462396dd1835058e1ce944302c605bc00c85eb15e905be5b58bad10e606b20b0c7a3073a19f4a2181ed16d62efc5c394ff1759056e33e944302de056c0da81ed12022dac0b08bbe82b705bc3ab815a82df2ed400c8c8e82c72efc00c8c9882b719f40b3815b02c62efa0b3c321064e32920b1d44302b62dac0b0c2791759056e33e83b70bd60d1416c9086828b13d42ef8f590aee050e42e8006827b510c5a1800715c202cc0868af4826f0fbc2ba8162825f51a49f28ec5206504a6094819f03823c2a094cf1b03c6445a029c053227e3c8c0d59120822f16d407e4107a0225d8c01b8efc80a7014c88981c11e0d014e0f1805281fb0c84a5f40e1804a423c85681e31dc501ae396806a80ff01fc1b940d3834e428a064d09b215606ac77740b585e6001c02f8cad165213ac3d6812929f62d32059c4bb0163474c058816481473b8c050c1ab211d027e0e381a51db9026612a8247034e07c484f4097839e000a03cc09706b1019e3d785c280cb3cc40f88f0a80bb411c1a6405b9e12067c78c4057a24645040d58f24804f02a401340539e2e067c791404d81660e0a013c49b08fd009601281d902823b72012cee10002423200ac003037a0054012820b046a08ac026805300ae071c00090a9004e414c845861b0c7e4fc4a1490ab1e7e429438691c10bde016c8518be90c22075433f80990fee1d043db4057809a3b4476f8eed077a1d8476e8eef1dd618749f894290e1a470475f8ee90bde015c773805b89424eba02bc64100c206f430881d50cfe1fdc8de80b50e8207ba029c04d000606f4322838900a63b4476f8ee700c219040d286111dba4fc4a148ebf1dd2075433f87f7237a02d40f7871905ce1d52029c645038e000484581710e1a42aa026c04d1dc2071c84e404d836e076476f40319dde076485c40258cf600940c0800709da00c47a68645283a186c0d94031804a060433d800709da00c485481b7216d00c601281810cf6001c27681d30ec200c40db81a5217242d4846826d265a00fc9bd80a324f2018c0ff855712062bd2018c181000e13b4853909d21564cb430d81412f26192484590a520a600fc051927900c607fc2ab8f6704fa2bd2012c02503b2071c84e83dd2155009676f81b70049009e853876121510056323801526c6104c01381d9000242341ee909a804f3b740a080259dc20f7477740158c8e000c10582350456005476880251dba050401b86171dc24e0476080270ce6179c30c861b1dce3bac01892cf1dd100c60de863b00b219fc40188090e523ed2013c2350e1a3bba012d35d0dce0094770802705163b9c9d98ec100623ba41368eee806312dc31d805904fa1b52013c0250c8e0b9407e4025a6ba4fc49c094290e123afc7608ee91dce07548df8058802b08ac10581d90002009400a905120aa1c349ae4015841608ac012800103b2191c0018027211a4e043868f650ce6179c30c80311e7a4b3c00a40318c8e1c348e090970ec242642a586470e1a19cc2f491c1005a401c0188007066e151c3ac4031805a13a4bb44027800600a432381bd26ba187413686e70e1a1c1c85990b10c7619fc3088027008a0fe424093b31ed2016440188b124c6227c34e81d70e321e0439382b70e7642d2013c0031e8200541728f68804b00040ec8003213642e4830935d27e24e04a1487091e863dbc00ac0250f8a1f0c93191bd03aa016486740038006404c00a8ec9004e064c0ec81c700024054808900f201a191c0dd8170804f009c00a8ec90006404c028805300aa3e2c802900f0062402c93d90150eca)))) (q (q (ReplayFast.packedGroup 6 0x5c00e85eb0a3d00762618076802f13d404a801909da007400b8359023e085a00ec01909ea007433e8042803b025427a801d04f2036c05795030a9d007600e84f509da13441d1819501ae001c33e81312a060d1c05780f31e8e1a3c41d81a2803b006404a84f509da00740f6804f095a19f41a3814900d5013e0f682790cfa17ac03f401d8986086c12484790b3e1a6ca7c88d710c6124c0579503000d006627a809528861b9c0278081003213b427980a1003a0d6425680072a06471c07b8347017a0a54204401d89ea1b9c02780812886017412e82e90d3653e48bd801c80bb13d4373804f0102167ca2184ed012a0064050867d00ba510c27684f5012a006402786e701020774050401d89ea1b9c02780810b3e130c23c94b509260f8c0578199033a19e41ae836101f20a7437f801c81430e541c783a3059253e433e88db07221f04246409589da0236a8e8006801300240fa4077858a0b1c16484fb00130ea4004404f809e03cc33c8198809f01dc27983b1050e0a5c14e8f9b0dae023402784fd01f202fc05b893502ca08f2046c0f72a064e32027c01909ea16f402780f906c6009c9b882be80ef006427684f309ea0d841b7824f04a211fc81880f701e602fc0cd804f04de07ec3818077025e16f4285850d004501de07389350a8e01da041d0fd21ca069c876404787520e741c7400988f20022019c047225600cc796407d8136060203cd08f0d06427a030c3170312153a02cc37506fa0db202ac09500be17ac00384ed055d014e3d7808f1069013e97683d4806f013c33d401d803a119c01b86430e06013e0088672806f0074381959c803b273400e809d00f9007684980d32189004e388813300bd0046008861d0cde0074009822d248200e2009c61f0022007480880130c3a186430d866d0cde1794105804f21e644748b4906d006e4f343fb91bd00a6104c1728f7524060162029c0130022007430c804f21e6186c8b4861f2022082c30e911d006e4f343fb91bd0cde0182027c66d2406187c008801d2022004c30e861b0cde1794301820b00a6104c17293e9020e013c02a807900b23dc47bb8bf11e9501e6831906f1daa0004835931b00f1016602c8f2121ea36bc000916d2636457202ad069223e01647b9404f9006498c0eb80551006498c0eb88070f96013c87b90631dea43d47b88fa1000219fc13e808d21de4c6c87c404f85823c8c0278f7880a7187c00890110026187430d820b0106200c93180532119020e00980110c3a19bc1058061a0f6423482a909d034a018444c934f215a4b647ce82e7216e1514b0140798ec641c202ad2ef21bd00e601c908c80a700dc83d93cd2169009684d90ab034a430a00ec01d0cda026c012820d021d00a62a79088804b007407b80f5004a187c30e86030416426c0418f431ede122c12d80a4804b19b430c8013003a0094275809b000d0096017809b01721ed42a790fe803b004c30f861d0c3219b43378603041601e4920801d09ee120401280a100523bdc87481ab21c100a602987ff0051014e81e8ecd035640d2014d10f1e0601540144025803a186430f866f0cda13dcbba802f00f24904009861d0c36009483b80a300a644d2051c66d005e004c30f861d0c3619bc05182c10556032408b87b481471eac81b4025803a187c337866d09ee120403c92410026187430d86030416009401a866f0c3a19b403c80a324820322050c6190c36454489881ab1e65007600e85d500f219bc920861d01910076337861d00f24904050801d038e0004845401d80261874337801d1de20694779401d8cde186c30e876f003902867719241014100a601487f927990286050909e804b00042ae801d034a3b2c3ff8ef2803b009400e4079802619b433785e5047d011e02381c70002445a023cf1b034a3c2a012c0251e0e069478b40338356452a012c1c70002444a00ed129228e06ac7954015802a446477e81c72211005600a8001035644e200acf0d034a3c72009c22b046a004430f861d0c32186c336866f0c06082c0018013211a42d401290ad20aa3b8401c932b1f3a00cc7c1818526563e74858908d037a02d498d90b70e3618fc2fa801d0d16178a009c0130c3e19bc00a861d0cda186c8618235008e5da4169810e80a7546c3da40138cda028c336866f00a601e497b938100260a02051c5d5021d01e69c0822b235a0a6a029c2350c3a19bc02985d50191014e11a861d0cda19bc08780c8808f005401ac0a3213d004e3378047005a179c2f2976924aa004c2758034808f4cac11580110c32186c336866f0c0642c485a8f9d263642dc8d690551206098485940399dc206ac84e403588fe14f2008c6190cda19bc2f284c3002203ac0238035090a067c40d90a2806b0044336866f0c3a00d405a809b1dba070484540358cde1794261881a8023130c30e86192efe014c3c0866f01ca18643368011006a01e43da86ac806b19bc261861d0c3200d4003809b020200e41e4857101c100d600880530cde03943499443006a30ba008c66f03d2039400884d1098654fc00340118cde07a407284d10cde130c30e86190bca17a43a9812900220ce406a815e80231d0c0084129879a08d4bb48128822f0d948cc40538cde03940758053005e1352029c0eb00a619bc0f480e50c365dcc6af40eb8986187430c977e80a7) (q (ReplayFast.packedGroup 6 0x4c4a8e80950c49021e043809d2a0a00f42c680911ebe551a043d503007a0274a82808700ee495c2c683c304be0262061c0c3036e050484540c3a13a069484640c1a13e42b40cf908e817b02f488c910b0372449a05ec0bd2272069c8ad40bd833e077c8a2400381de000a05cc145000502d609b800280f701ec00140af8276000a056c601000502960bd800281473d6400140a1a58e000a04fc7d30005025e16d8002812b06d4001408f8d6a000a046c5550005022ea418002810b175c0014083aa7e000a040d30b000501fe284800280fb4f8c00140778b6e000a035c5d1000501a62e7800280cf15dc00140658aea000a031c571000501862bd800280bf16e4001405989e2000a02ac4eb0005014e2ef800280a3176c001404d8bb2000a023c5d5000500fe2e98002807b00f407b9502807b23c4001402b805602d201dc18d00fa062a01ac035211e07cc7714035832607c476e402f8cae52444af402b8006001c2758cad2a361b9c9858003000e474c27580c7020603fc0318511095611f43034029800615d401640238ad2000a010c47100450076326801ba4aa01a40894003a886000c017801d00360154293800714b208a200ed505288600bc00186b90a6203ec00dd51b0119004e01a8013013e422a009c035013e000476f40038006004ca8d80070006547400940038006465c001951b2886000c00d801d005e0bb4026838511465bfc01088cf11ae467440982890d0e00bc026837f0a3a545200ec38511465bfc00e401b80aa00bc00182ed009a0e9ca2182e700120e14a8d88a32dfe006c0ca801d0042233c46b919d102600a41a7834d068e0a942da91b12bba0dfc122869b0c6e1b3439f883101ba098c85888850216051a014c021119e467408d80970511008600e82ff2dba0b1404b8270803b00bc194827f012e0a82001c00306e6002400e802b02050076a218003057a01541c783a9005e0304063835900b207ac2034003876e002402a802f073a1ebc00187150e2e1afc3438021003a233c8ce91b1027e1e7a010c3b7005e1ebc0018013005201640104029876e00aa010c0090e2e1c54080810302d604f403685790515000e1db802f0f5e004c0048003004200a4015c013010e049435d402982060554098818b0af20192010c003076e153c01e83792e120c9200ec3b7007a4aa40038a590a65000e1db803d06f200bc3d78013073a002437390b9003a19c433580031f6611442238eef2186426c0a880210a9e0ee429b8839107615fc8ce91a50f3a1d8495440219dde00ac29081591f3e014401d4003876e00bc3d78013215600840ac85730aae0274777857321863e7c0c58d9f01da43c49ad80032ca624bc8304021876e00bc33e8052803b00241db802f0f5e42e400980050a9e422400e90ab036e067c0e090c321363bbc29c880b007e08d47b08f4d265e1224b86401d8c8e206a009c02f00261ebc29780610041004e00e801300be00f40338029008e01ac03b852904ba0024040883900fe467406891b10202367c0f084b7097201f4873408186f20ee203fc25d0b6a065441c87c1234246740d495dd0a5a162c05684ac80ef00241bc80cb077202b441c883b233a4694aee945902ea53e4204406b80d600a403e805f0012040c05f80c707ad01ae009805f001200a40358157029a0afc07f810301220862035c02901da033a00ec067007a011c02a81f90b620e541bc80fc8027019c014803d00aa004c0fc84e500d6026c00e406b80aa095c465401380be0024014806b00be0024014801d00fa026cb00807700fe0a34a1b97210bca179c009407f805201f4017943900061ebc16e4077850a0a7c086824c80cb42e4777817f03824334bb490aa803b00a401787af004215b400e802f0f5e09dc84483430042146c014401d80be0024014802f0f5e00842b6801d0ce20192035c0c50496040a02fc02f00be03a401787b1007a019c1bc8029008e015403b806b113a07e2035c05f005e032c035869321a61ae40e480cd2e1a474c928835d06c2048410c829c80d70b1c1bc91af11c24694a3e806b2a0501de02f803d00ce0de40148055072a09748d788e1234a51f4a8284ac80d7032c06382c480cf00a4a21950500d500a6033808b0051019e01783170cfa019a035c03d00aa120c1c7835903ba0af202cc3f3000900f6017803d238e0bea01ec06b005e030417d832904d2016402f800900ee013406582a1023a09fc01e809680ef002402a802f03ea05b4086827f29a20b8a02cc02f01820ca402c8269073a0c9c90088e90f8200bc1dc80c080d700bc06082fb04d2020404286e702ba1ec417180cb0185011e02a804680cb5a2c4ac405d807e0b42009c6e50025013e0c990a08087064c000912e806301947964005800a585200ec031218500660ec81b702823bea00bc67b0022482a002c1b5000a00bc0ac856d0f5e501c176833526fa06440cb8204800b005c19b81810662514401782f7032e15b400280090e2a00644ac868100da0c4c2f482b1076249040d74005800a433200bd451002e49040ac856d0aae1d3cb7591c7005e4c0cb5280830046026c04740178ada51440ac8311002e00bc8e3930300490066b5283a10e2d005e0ac856d0bda0642004c4f5005e13b426186e70032005c13484d509be02040f68008802f006427a84ed2886) (ReplayFast.packedGroup 5 0x2c007893300ea556c2f78029008e00dc018c05121a500a6ba591c10043013cb19400f80b201541fc800b0092001400480c10d0600ec08a812b008600a405d8109001d0076000805500b200740108049033100860049202803b002400e8059008a19ec0188020808b002402c91ad003a000407c805500b20114149823b24ca017a022c01d000203e402a800900b24bdc02f926507f25e540058045079d017e02c80de80a3433437490d6803b000402c801c809f01440e3804e80a33b7c0e28ee4808b017c11d82410412492a021c009007f02f4015403b80d2141c35b401b8002016400d400580120014019c067005500c60238072800b0154002800100b200a40228353024500a6004802a804f021c0154005800a002402c867b013600aa002c055007601640028069004e011c32380c8804f17bc2f283f90a0e00340169446800b00ec00480550c8e179402c8005015a00cc02483f902560454005805100be003c08481e4800b01fc00080090599000602c800100d200a407b8077000a5da401f8032800b000401f8069005203dc02c8031008645cc0f9912a8003016400280270bde000403c8411263602342074079800a000402380270bde03dc0148059007601ce052914f222e07cc78d403b801201e2000c0270bde03dc014800900b2000401b80208003009c2f785e700aa03dc05480290012016403a840f00e6099c9058000800b001401480f70012016401b8647007601c602380c88077002402c80370c8e00a407b8012800b002401580c3005203dc02c8067004254740028ec50075001602c802901ee008402a8549000a0644038851b0685029605281a703a23c2a03cc059006d00a602c88b30bce009c03c80690a0e00a42cc40c380b21ada03cd3f100b2015445985e7004e179407b8078818301dc0f3407980f238f477290bb038e0304850407987c601e46c68ee3038a3b7c060d2550d0601cc03b8547266d01e60c981d11c7601e484f80770a8e0a0a05ec05500b2019c02240a59e6206ac89740a380a6019c0518142813b11fc2854039820a00e204bd08d212206e48454035a13a069c8464001806a424485d80011dc9025604a80bc8033030c0604015802a006400a80971dfe067c7874099a43e0f240804097802a07040f1910a807b01dc01e4095812e05a404a4097812e06dc0a0910c812f446c0d2913a812b02f40e281f12211024604b80a7020101c6038803b826200ea038c087008a28040bb92411d8a08ec2a492650a3101160988087004249940488241066e00ec2f5802124ca08ec0388045001f003c0b98111044d011601080a5008a0662048c087238e))) (q (ReplayFast.packedGroup 4 0x4a8e80032316020200cc003000e006406380b50009007600180b5000d000e010806109e6021c0488d9f00f6007404f8135000500860338004803b018c00284f30105006e0578001098202bc0008065005a0084033801d0cf6006c009800101e21274020401d803202ba004c001003a0022010c00100ca008c08c401b82064e3c00d401d812e067c0ef90a08037000411240138002004a00cc00110ba11f40584015993e144c4ef401380d6028a007c05700b6078c0e09114801b00040514009800200d485740058012001404380068013002400681d301710036063800500124ccc043800101161a1c0158085213e0014043800905e600ac047867d017202cc06c804b16462d24af58b04801718b424483448013000403e40058002040c004805d000a01b40638f5e80130004004800b006e000432380188017002c00080a100a61c1c25480070002021c00a80830131002e0008009812a0016000804d00ee0462000c00100120164002800b024600f4015400b8012001402a800b1ec200fa005c009000a002c023802680170164012800900650016000805901f2001400580710025002e000805500b2006c09185ef12660302002c01d000a016400585e50c3a188c00d8021008e00c2005c01d000203e400280550012016402483f9001a) (q (ReplayFast.packedGroup 3 0x2e016800100120464009881b0bde24840049241000a5f2c00d800d0112497c148802100060004a2181272a365dfc005970c801b00240098001005a040c08080c7014e02fc037801f0a02248a004c00d000a00640048037002200bc00a400d800a00640048037002200bc8d6801b004200040138235007200343d68017046a003c19980230add009e014922100520f34002802d0022006400480370bde004c013402980321eb40064027816e027407140118032006c0048011006e17bc0008021018e12c465687ce804b02a407f4009801200860108003000d0086002851123a5004e00980048037006c002400380ce) (ReplayFast.packedGroup 1 0x2000c0158007018e0072000c00d005a001400d80090026000408c853b0b32002c04980ab0049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35710 : (runProg 6 (evenMask 217) (s35710,get4 s35710 0) p35710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7482 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z983,Z4450,Z983,Z983⟩,⟨Z1787,(R Z5392 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2521 113),(R Z6312 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3729,(R (R Z7638 u24 24) u88 88),(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),(R Z4635 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1924,Z5545,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4072 u12 12),(R Z7729 u64 64),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1391,(R Z4981 u12 12),Z1391,Z1391⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5681 u103 103),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2871,Z6842,Z2871,Z2871⟩⟩,⟨⟨Z605,Z4280,(R Z7842 u64 64),Z605⟩,⟨(R u93 Z1527 93),Z5237,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z5956,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7512,(R u65 Z32 65)⟩,⟨(R Z1011 u24 24),Z4506,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3771,(R (R Z7654 u24 24) u88 88),Z187⟩,⟨Z1200,(R Z4921 u12 12),Z1200,Z1200⟩,⟨Z1962,Z5589,Z1962,Z1962⟩,⟨Z2763,Z6660,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z486 78),(R Z4099 u12 12),Z7745,(R u78 Z486 78)⟩,⟨(R u60 Z1420 60),(R Z5003 u12 12),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6859,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z724,Z4326,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6024,Z2382,Z2382⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7345,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7536,(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z4539,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3854,(R (R Z7671 u24 24) u88 88),(R u72 Z285 72)⟩,⟨Z1322,(R Z4940 u12 12),Z1322,Z1322⟩,⟨Z2003,Z5615,Z2003,Z2003⟩,⟨(R u63 Z2789 63),(R (R Z6736 u24 24) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z531,Z4202,Z7774,Z531⟩,⟨Z1460,(R Z5027 u12 12),Z1460,Z1460⟩,⟨Z2223,Z5757,Z2223,Z2223⟩,⟨(R u60 Z3003 60),(R (R Z6974 u24 24) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4355,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5303,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2446,Z6140,Z2446,Z2446⟩,⟨Z3339,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),Z4584,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u60 Z2648 60),Z6540,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u72 Z328 72),Z3882,Z7692,(R u72 Z328 72)⟩,⟨Z1357,(R Z4960 u12 12),Z1357,Z1357⟩,⟨(R Z2056 u8 8),Z5653,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6821 u24 24) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z555,Z4246,(R Z7802 u64 64),Z555⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2248 60),Z5802,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),Z7089,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z931,Z4407,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5358,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6244,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3422,(R Z7455 u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7500 u64 64),(R u1 Z18 1)⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨Z1799,Z5410,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6332 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3738,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u72 Z173 72)⟩,⟨Z1186,(R Z4644 u103 103),Z1186,Z1186⟩,⟨Z1940,Z5554,Z1940,Z1940⟩,⟨Z2736,Z6616,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z420 1),(R Z4078 u12 12),Z7733,(R u1 Z420 1)⟩,⟨Z1406,(R Z4986 u12 12),Z1406,Z1406⟩,⟨(R u106 Z2165 106),Z5694,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2878,Z6846,Z2878,Z2878⟩⟩,⟨⟨(R Z612 u80 80),Z4294,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z5242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),(R Z5972 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7293 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7517,(R u1 Z38 1)⟩,⟨Z1023,Z4516,Z1023,Z1023⟩,⟨Z1826,Z5449,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R (R Z7658 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R Z4925 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u110 110),Z5594,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2773,Z6673,Z2773,Z2773⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4104 u12 12),Z7751,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u60 Z1428 60),(R Z5008 u12 12),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2203,(R Z5726 u103 103),Z2203,Z2203⟩,⟨(R u60 Z2950 60),Z6863,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z750,Z4332,Z750,Z750⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5273,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2386 45),Z6052,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3310,(R Z7401 u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7552,(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4555,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5476,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3861,(R (R Z7675 u24 24) u88 88),(R u72 Z289 72)⟩,⟨Z1330,(R (R Z4944 u12 12) u103 103),Z1330,Z1330⟩,⟨Z2033,Z5621,Z2033,Z2033⟩,⟨Z2797,(R (R Z6794 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z539,Z4212,Z7780,Z539⟩,⟨(R Z1464 u124 124),(R (R Z5034 u12 12) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2230,(R Z5764 u103 103),Z2230,Z2230⟩,⟨(R u63 Z3011 63),Z7054,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5318,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2459 u64 64),Z6184,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3355,(R (R (R Z7432 u24 24) u80 80) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7589,(R u65 Z118 65)⟩,⟨Z1140,Z4599,Z1140,Z1140⟩,⟨Z1864,Z5516,Z1864,Z1864⟩,⟨Z2664,Z6552,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z334 72),Z3886,Z7700,(R u72 Z334 72)⟩,⟨Z1362,(R Z4966 u12 12),Z1362,Z1362⟩,⟨Z2070,Z5658,Z2070,Z2070⟩,⟨Z2841,(R (R Z6825 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z559,Z4256,Z7809,Z559⟩,⟨(R u93 Z1492 93),(R Z5214 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2269 106),Z5809,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3062 60),(R (R Z7110 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z936,Z4424,Z936,Z936⟩,⟨Z1735,Z5373,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7461 u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R (R Z7504 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z993,Z4479,Z993,Z993⟩,⟨(R Z1813 u103 103),Z5431,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3758,(R (R Z7646 u24 24) u88 88),(R u72 Z178 72)⟩,⟨Z1192,Z4694,Z1192,Z1192⟩,⟨Z1947,(R Z5561 u103 103),Z1947,Z1947⟩,⟨Z2748,Z6632,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u12 12),Z7737,(R u65 Z441 65)⟩,⟨Z1410,(R Z4992 u12 12),Z1410,Z1410⟩,⟨(R u106 Z2177 106),Z5703,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2889 u88 88),Z6850,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z616 u80 80),Z4307,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),Z5253,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z5992,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u110 110),Z7313,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7524,(R u1 Z42 1)⟩,⟨Z1030,(R Z4523 u103 103),Z1030,Z1030⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R Z6448 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z266,Z3811,(R (R Z7662 u24 24) u88 88),Z266⟩,⟨(R u93 Z1293 93),(R (R Z4929 u12 12) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1976 u110 110),(R Z5600 u103 103),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4114 u12 12),Z7760,(R u106 (R u78 Z498 78) 106)⟩,⟨Z1442,(R Z5015 u12 12),Z1442,Z1442⟩,⟨Z2210,Z5739,Z2210,Z2210⟩,⟨(R u106 Z2978 106),(R Z6873 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4339 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5281,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6080,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R Z3314 u127 127),(R Z7407 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R (R Z7568 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4560 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z5483 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3874,(R (R Z7680 u24 24) u88 88),Z300⟩,⟨Z1344,(R Z4950 u12 12),Z1344,Z1344⟩,⟨Z2041,(R Z5628 u103 103),Z2041,Z2041⟩,⟨(R u63 Z2804 63),(R (R Z6806 u24 24) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z544,Z4219,Z7788,Z544⟩,⟨(R u29 Z1471 29),(R Z5047 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨Z3045,(R Z7073 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z896,Z4382,Z896,Z896⟩,⟨Z1659,Z5335,Z1659,Z1659⟩,⟨Z2467,Z6200,Z2467,Z2467⟩,⟨Z3375,(R Z7445 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7610,(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z4607,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,(R Z5524 u103 103),Z1868,Z1868⟩,⟨Z2673,(R Z6568 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z380 72),(R Z4058 u12 12),Z7706,(R u72 Z380 72)⟩,⟨Z1375,(R Z4970 u12 12),Z1375,Z1375⟩,⟨(R u72 Z2074 72),(R Z5664 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2861 u64 64),Z6829,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z563,Z4268,(R Z7817 u64 64),Z563⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5220,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2275,(R Z5828 u103 103),Z2275,Z2275⟩,⟨(R u60 Z3072 60),Z7120,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z962,Z4432,Z962,Z962⟩,⟨(R u106 Z1752 106),Z5378,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3469,(R Z7466 u80 80),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R (R Z7508 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1003,Z4492,Z1003,Z1003⟩,⟨Z1818,(R Z5435 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3763,(R (R Z7650 u24 24) u88 88),Z182⟩,⟨(R Z1196 u88 88),Z4704,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨Z2753,Z6645,Z2753,Z2753⟩⟩,⟨⟨Z459,(R (R Z4090 u12 12) u103 103),Z7741,Z459⟩,⟨Z1414,(R Z4997 u12 12),Z1414,Z1414⟩,⟨(R (R u106 Z2184 106) u110 110),Z5712,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2893,Z6854,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4318,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1555 29),(R Z5260 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6008,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7318,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7532,(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z4532,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,Z5464,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3827,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u72 Z276 72)⟩,⟨Z1309,(R Z4935 u12 12),Z1309,Z1309⟩,⟨Z1996,Z5608,Z1996,Z1996⟩,⟨Z2784,Z6704,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z502 78),Z4194,Z7769,(R u78 Z502 78)⟩,⟨Z1450,(R (R Z5021 u12 12) u103 103),Z1450,Z1450⟩,⟨Z2215,Z5748,Z2215,Z2215⟩,⟨(R u106 Z2991 106),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u14 14),Z4348,(R (R (R Z799 u8 8) u12 12) u14 14),(R (R (R Z799 u8 8) u12 12) u14 14)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5288 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2412 109),Z6096,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3323,(R (R (R Z7411 u24 24) u80 80) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R Z7572 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1102,Z4572,Z1102,Z1102⟩,⟨Z1856,Z5497,Z1856,Z1856⟩,⟨Z2628,Z6524,Z2628,Z2628⟩⟩,⟨⟨(R Z322 u8 8),Z3878,(R (R Z7685 u24 24) u88 88),(R Z322 u8 8)⟩,⟨Z1353,(R Z4955 u12 12),Z1353,Z1353⟩,⟨Z2051,Z5641,Z2051,Z2051⟩,⟨Z2820,(R Z6817 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z548,Z4231,(R Z7796 u64 64),Z548⟩,⟨(R u29 Z1477 29),(R Z5200 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R Z5790 u103 103),Z2240,Z2240⟩,⟨(R Z3049 u124 124),Z7084,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z920,(R Z4390 u103 103),Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5343,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6220,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3385,(R Z7451 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R (R Z7634 u24 24) u88 88),Z141⟩,⟨Z1160,Z4616,Z1160,Z1160⟩,⟨(R u45 Z1873 45),Z5532,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2678 u124 124),Z6584,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4064 u12 12),Z7710,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1383,(R Z4975 u12 12),Z1383,Z1383⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6838 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z595,Z4274,(R Z7832 u64 64),Z595⟩,⟨(R u29 Z1504 29),(R Z5227 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u106 Z2283 106),Z5855,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7149,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z972,Z4446,Z972,Z972⟩,⟨Z1761,Z5385,Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R Z6300 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7472 u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R Z7485 u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z984,Z4452,Z984,Z984⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2522,(R Z6316 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3732,(R (R Z7639 u24 24) u88 88),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1172 u24 24),(R Z4636 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1928,Z5546,Z1928,Z1928⟩,⟨(R u113 Z2713 113),Z6604,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4074 u12 12),Z7730,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1394,(R Z4982 u12 12),Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R Z5682 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6843,Z2872,Z2872⟩⟩,⟨⟨Z606,(R Z4282 u103 103),(R Z7845 u64 64),Z606⟩,⟨(R u93 Z1528 93),Z5238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7230 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7513,(R u65 Z34 65)⟩,⟨Z1017,Z4507,Z1017,Z1017⟩,⟨Z1823,Z5444,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3773,(R (R Z7655 u24 24) u88 88),Z191⟩,⟨(R u29 Z1255 29),(R Z4922 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R Z5590 u103 103),Z1963,Z1963⟩,⟨Z2764,Z6664,Z2764,Z2764⟩⟩,⟨⟨Z488,(R Z4100 u12 12),Z7746,Z488⟩,⟨(R u60 Z1422 60),(R (R Z5004 u12 12) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨Z2942,Z6860,Z2942,Z2942⟩⟩,⟨⟨Z729,Z4327,Z729,Z729⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5269 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),(R Z6028 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3304,(R Z7352 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7537,(R u65 Z67 65)⟩,⟨Z1042,Z4546,Z1042,Z1042⟩,⟨Z1845,Z5471,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3858,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u72 Z286 72)⟩,⟨Z1323,(R Z4941 u12 12),Z1323,Z1323⟩,⟨Z2030,(R Z5617 u103 103),Z2030,Z2030⟩,⟨(R u63 Z2792 63),Z6766,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z533 u12 12),Z4206,(R Z7775 u64 64),(R Z533 u12 12)⟩,⟨(R Z1461 u124 124),(R (R Z5030 u12 12) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z5759,Z2224,Z2224⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4356,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z5305,Z1639,Z1639⟩,⟨Z2453,Z6148,Z2453,Z2453⟩,⟨Z3351,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7580,(R u65 Z115 65)⟩,⟨(R Z1119 u24 24),(R Z4591 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,Z5512,Z1861,Z1861⟩,⟨Z2651,Z6541,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z329 72),Z3883,Z7694,(R u72 Z329 72)⟩,⟨Z1358,(R Z4961 u12 12),Z1358,Z1358⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6822 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z556,Z4247,Z7804,Z556⟩,⟨(R u93 Z1488 93),Z5211,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2250 60),Z5803,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),Z7091,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z932,Z4414,Z932,Z932⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,(R Z7457 u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R (R Z7501 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z989,Z4471,Z989,Z989⟩,⟨Z1800,Z5418,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z6336 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3739,(R (R Z7643 u24 24) u88 88),(R u72 Z174 72)⟩,⟨Z1187,Z4679,Z1187,Z1187⟩,⟨Z1943,Z5555,Z1943,Z1943⟩,⟨Z2738,Z6620,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z426 1),(R Z4079 u12 12),Z7734,(R u1 Z426 1)⟩,⟨Z1407,(R Z4987 u12 12),Z1407,Z1407⟩,⟨(R u106 Z2166 106),Z5696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2880,(R Z6847 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z613 u80 80),Z4296,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5248,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5980,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3183 u61 61),(R (R Z7308 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,Z7518,(R u1 Z39 1)⟩,⟨Z1024,Z4518,Z1024,Z1024⟩,⟨Z1827,Z5450,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z4926 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1972 u110 110),Z5596,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2774,Z6676,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z495 106),(R Z4105 u12 12),(R Z7753 u64 64),(R u106 Z495 106)⟩,⟨(R u60 Z1431 60),(R Z5010 u12 12),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨Z2953,Z6866,Z2953,Z2953⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4334,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5275,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7402 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7553,(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5477,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6496,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R (R Z7676 u24 24) u88 88),(R u78 Z290 78)⟩,⟨Z1333,(R Z4946 u12 12),Z1333,Z1333⟩,⟨Z2035,Z5623,Z2035,Z2035⟩,⟨(R u63 Z2801 63),Z6797,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z541,Z4215,(R Z7781 u64 64),Z541⟩,⟨(R Z1465 u124 124),(R Z5042 u12 12),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2232,(R Z5766 u103 103),Z2232,Z2232⟩,⟨(R u63 Z3012 63),Z7060,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5322,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2460 u64 64),(R (R Z6188 u24 24) u88 88),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3357,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,Z7605,(R u65 Z125 65)⟩,⟨Z1141,Z4603,Z1141,Z1141⟩,⟨Z1865,Z5519,Z1865,Z1865⟩,⟨Z2666,Z6556,Z2666,Z2666⟩⟩,⟨⟨Z340,(R Z4054 u12 12),Z7702,Z340⟩,⟨Z1368,(R Z4967 u12 12),Z1368,Z1368⟩,⟨(R u72 Z2071 72),Z5659,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2843,(R (R Z6826 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z560,Z4258,(R Z7811 u64 64),Z560⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),Z5812,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3066 60),(R (R Z7111 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z941,Z4426,Z941,Z941⟩,⟨(R Z1736 u42 42),(R Z5374 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2509 113),Z6264,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7462 u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7505 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z997,Z4480,Z997,Z997⟩,⟨(R Z1814 u103 103),Z5432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3759,(R (R Z7647 u24 24) u88 88),(R u72 Z179 72)⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨Z1948,(R Z5562 u103 103),Z1948,Z1948⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),(R Z4086 u12 12),Z7738,(R u65 Z446 65)⟩,⟨Z1411,(R Z4993 u12 12),Z1411,Z1411⟩,⟨(R u106 Z2178 106),Z5708,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2890 u88 88),Z6851,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z617 u80 80),Z4308,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5254,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2322 109),Z5996,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u110 110),Z7315,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,Z7525,(R u1 Z43 1)⟩,⟨Z1031,(R Z4524 u103 103),Z1031,Z1031⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R (R Z7663 u24 24) u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1299 93),(R Z4931 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1983,Z5603,Z1983,Z1983⟩,⟨Z2781,Z6693,Z2781,Z2781⟩⟩,⟨⟨Z499,(R Z4115 u12 12),(R Z7765 u64 64),Z499⟩,⟨Z1444,(R Z5016 u12 12),Z1444,Z1444⟩,⟨Z2211,Z5741,Z2211,Z2211⟩,⟨Z2979,Z6875,Z2979,Z2979⟩⟩,⟨⟨(R Z776 u77 77),(R Z4340 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1591 93),Z5283,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2397 45),Z6084,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7408 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z7569 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1091,Z4566,Z1091,Z1091⟩,⟨Z1853,(R Z5484 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6512,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3875,(R (R (R Z7681 u24 24) u64 64) u88 88),Z314⟩,⟨Z1347,(R Z4952 u12 12),Z1347,Z1347⟩,⟨Z2042,(R Z5630 u103 103),Z2042,Z2042⟩,⟨(R u63 Z2807 63),Z6809,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z545,Z4220,(R Z7790 u64 64),Z545⟩,⟨(R u29 Z1473 29),(R Z5049 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z5779,Z2237,Z2237⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7078 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z901,Z4384,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5340,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6208,Z2469,Z2469⟩,⟨Z3376,(R Z7446 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3704,(R Z7622 u64 64),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z4608,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,Z5526,Z1869,Z1869⟩,⟨(R Z2675 u124 124),Z6572,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4060 u12 12),Z7707,(R u72 Z383 72)⟩,⟨Z1376,(R (R Z4971 u12 12) u103 103),Z1376,Z1376⟩,⟨(R u72 Z2075 72),Z5666,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6830,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4270,(R Z7822 u64 64),Z564⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨Z2277,(R Z5830 u103 103),Z2277,Z2277⟩,⟨(R (R u60 Z3074 60) u64 64),Z7129,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z967,Z4434,Z967,Z967⟩,⟨(R u106 Z1753 106),Z5380,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3470,(R (R Z7467 u64 64) u80 80),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7509 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1004,Z4494,Z1004,Z1004⟩,⟨Z1819,Z5437,Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R Z6400 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3764,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u72 Z184 72)⟩,⟨(R Z1197 u88 88),Z4714,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨Z2754,Z6648,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),(R (R Z4091 u12 12) u103 103),Z7742,(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨Z1415,(R Z4998 u12 12),Z1415,Z1415⟩,⟨(R (R u106 Z2185 106) u110 110),Z5713,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u49 Z2895 49),(R Z6855 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4320,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2331 45),Z6012,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7533,(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z4535,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1835,(R Z5465 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R Z6468 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3829,(R (R Z7667 u24 24) u88 88),(R u72 Z277 72)⟩,⟨Z1315,(R Z4937 u12 12),Z1315,Z1315⟩,⟨Z1998,Z5611,Z1998,Z1998⟩,⟨Z2785,(R Z6708 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4195,Z7770,(R u106 (R u78 Z503 78) 106)⟩,⟨Z1451,(R Z5023 u12 12),Z1451,Z1451⟩,⟨Z2217,(R Z5753 u103 103),Z2217,Z2217⟩,⟨(R Z2994 u124 124),(R (R Z6947 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4350,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R Z1629 u64 64),(R Z5290 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2421 109),(R Z6100 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7573 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z1114,Z4575,Z1114,Z1114⟩,⟨Z1857,Z5499,Z1857,Z1857⟩,⟨(R u60 Z2639 60),Z6528,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z323 u8 8)⟩,⟨Z1354,(R Z4956 u12 12),Z1354,Z1354⟩,⟨(R Z2052 u8 8),Z5643,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6818 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z4234,Z7797,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),Z5202,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2241,(R Z5791 u103 103),Z2241,Z2241⟩,⟨(R (R Z3050 u124 124) u127 127),Z7085,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z923,(R Z4391 u103 103),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5346,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6224,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3386,(R (R Z7452 u64 64) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3722,(R (R Z7635 u24 24) u88 88),(R (R Z162 u8 8) u12 12)⟩,⟨Z1161,(R Z4627 u103 103),Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u124 124),Z6588,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4066 u12 12),(R Z7711 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1384,(R Z4977 u12 12),Z1384,Z1384⟩,⟨(R Z2107 u42 42),Z5674,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2867,Z6839,Z2867,Z2867⟩⟩,⟨⟨Z599,Z4276,Z7834,Z599⟩,⟨(R u29 Z1505 29),Z5229,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2286,Z5858,Z2286,Z2286⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7166 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4447,Z979,Z979⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R (R Z7473 u64 64) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R (R Z7489 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z985,Z4454,Z985,Z985⟩,⟨Z1789,Z5406,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R Z6320 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3733,(R (R Z7640 u24 24) u88 88),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1173 u24 24),(R Z4642 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,Z5547,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6608,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,(R Z4076 u12 12),(R Z7731 u64 64),Z406⟩,⟨Z1395,(R (R Z4983 u12 12) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R Z5683 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,Z6844,Z2874,Z2874⟩⟩,⟨⟨Z607,Z4290,(R Z7851 u64 64),Z607⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5239 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2301 45),Z5964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7515,(R u1 Z36 1)⟩,⟨Z1018,Z4508,Z1018,Z1018⟩,⟨Z1824,Z5445,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6424,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R (R Z7656 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),(R Z4923 u12 12),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1966,Z5592,Z1966,Z1966⟩,⟨Z2771,Z6668,Z2771,Z2771⟩⟩,⟨⟨(R u106 Z489 106),(R Z4102 u12 12),(R Z7747 u64 64),(R u106 Z489 106)⟩,⟨Z1424,(R Z5006 u12 12),Z1424,Z1424⟩,⟨Z2198,Z5721,Z2198,Z2198⟩,⟨Z2946,Z6861,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4328,Z747,Z747⟩,⟨(R u29 Z1567 29),Z5271,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z6036,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3305,(R (R (R Z7399 u24 24) u80 80) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7546,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4547,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,(R Z5473 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6485 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3859,(R (R Z7673 u24 24) u88 88),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1327,(R Z4942 u12 12),Z1327,Z1327⟩,⟨Z2031,Z5619,Z2031,Z2031⟩,⟨(R u63 Z2795 63),Z6770,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4210,Z7776,(R Z536 u12 12)⟩,⟨(R Z1462 u124 124),(R (R Z5031 u12 12) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,(R Z5762 u103 103),Z2225,Z2225⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7000 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5308,Z1645,Z1645⟩,⟨(R Z2456 u64 64),Z6156,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3352,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7583,(R u65 Z116 65)⟩,⟨Z1120,(R Z4592 u103 103),Z1120,Z1120⟩,⟨Z1862,(R Z5513 u103 103),Z1862,Z1862⟩,⟨Z2660,Z6544,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z331 72),Z3884,(R Z7696 u64 64),(R u72 Z331 72)⟩,⟨Z1359,(R Z4962 u12 12),Z1359,Z1359⟩,⟨Z2068,(R Z5655 u103 103),Z2068,Z2068⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6823 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z557,Z4248,Z7806,Z557⟩,⟨(R u93 Z1489 93),Z5212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2259 60),Z5805,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3060 60),(R (R Z7108 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z933,Z4415,Z933,Z933⟩,⟨(R Z1733 u42 42),Z5368,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),Z6252,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,(R Z7459 u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R (R Z7502 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z991,Z4475,Z991,Z991⟩,⟨Z1811,Z5422,Z1811,Z1811⟩,⟨(R u49 Z2527 49),(R Z6340 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z3741,(R (R Z7644 u24 24) u88 88),Z176⟩,⟨Z1190,Z4686,Z1190,Z1190⟩,⟨Z1945,Z5557,Z1945,Z1945⟩,⟨Z2744,Z6624,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u12 12),Z7735,(R u65 Z434 65)⟩,⟨Z1408,(R Z4989 u12 12),Z1408,Z1408⟩,⟨(R u106 Z2171 106),Z5698,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2883,Z6848,Z2883,Z2883⟩⟩,⟨⟨(R Z614 u80 80),Z4298,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5250 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,Z7310,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7521 u64 64),(R u1 Z40 1)⟩,⟨Z1025,Z4519,Z1025,Z1025⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨(R Z244 u77 77),Z3799,(R (R Z7660 u24 24) u88 88),(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),(R Z4927 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1974 u110 110),Z5598,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2775,Z6680,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z496 78),(R Z4107 u12 12),Z7755,(R u78 Z496 78)⟩,⟨Z1440,(R Z5012 u12 12),Z1440,Z1440⟩,⟨Z2205,(R Z5730 u103 103),Z2205,Z2205⟩,⟨(R u60 Z2959 60),(R Z6868 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4335,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6060,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7404 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7562,Z88⟩,⟨(R u93 Z1077 93),(R Z4558 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5479,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u78 Z291 78)⟩,⟨Z1335,(R Z4947 u12 12),Z1335,Z1335⟩,⟨Z2036,(R Z5626 u103 103),Z2036,Z2036⟩,⟨(R u63 Z2802 63),Z6801,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z542,Z4216,Z7783,Z542⟩,⟨(R u29 Z1468 29),(R Z5043 u12 12),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z5774,Z2233,Z2233⟩,⟨(R u63 Z3018 63),(R Z7068 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),Z5330,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2461 u64 64),Z6192,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3359,(R (R Z7443 u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7607,(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z4604,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,Z5521,Z1866,Z1866⟩,⟨Z2667,Z6560,Z2667,Z2667⟩⟩,⟨⟨Z343,(R Z4055 u12 12),(R Z7704 u64 64),Z343⟩,⟨Z1369,(R Z4968 u12 12),Z1369,Z1369⟩,⟨(R u72 Z2072 72),Z5661,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2846,(R (R Z6827 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z561,Z4262,Z7813,Z561⟩,⟨(R u93 Z1495 93),Z5217,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2272 106),(R Z5823 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3067 60),(R (R Z7116 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z959,Z4428,Z959,Z959⟩,⟨(R Z1737 u42 42),Z5376,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7463 u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z7506 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z998,(R Z4483 u103 103),Z998,Z998⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6360,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3761,(R (R Z7648 u24 24) u88 88),(R u72 Z180 72)⟩,⟨Z1194,Z4702,Z1194,Z1194⟩,⟨Z1949,Z5572,Z1949,Z1949⟩,⟨Z2750,Z6640,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),(R Z4087 u12 12),Z7739,(R u65 Z447 65)⟩,⟨Z1412,(R (R Z4994 u12 12) u103 103),Z1412,Z1412⟩,⟨(R u106 Z2182 106),(R Z5709 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2891 u88 88),Z6852,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6000,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u110 110),Z7316,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7526,(R u1 Z44 1)⟩,⟨Z1035,Z4530,Z1035,Z1035⟩,⟨Z1832,Z5460,Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3825,(R (R Z7664 u24 24) u88 88),(R (R Z273 u8 8) u14 14)⟩,⟨Z1304,(R Z4932 u12 12),Z1304,Z1304⟩,⟨Z1984,Z5604,Z1984,Z1984⟩,⟨Z2782,Z6696,Z2782,Z2782⟩⟩,⟨⟨(R u106 Z500 106),(R Z4116 u12 12),(R Z7767 u64 64),(R u106 Z500 106)⟩,⟨Z1445,(R Z5017 u12 12),Z1445,Z1445⟩,⟨Z2212,Z5743,Z2212,Z2212⟩,⟨(R u106 Z2989 106),Z6879,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z787,Z4346,Z787,Z787⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6088,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R Z3316 u124 124),(R Z7409 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7570 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1095,Z4567,Z1095,Z1095⟩,⟨Z1854,Z5494,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6516,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3876,(R (R Z7683 u24 24) u88 88),Z317⟩,⟨Z1348,(R Z4953 u12 12),Z1348,Z1348⟩,⟨Z2044,Z5638,Z2044,Z2044⟩,⟨Z2810,Z6810,Z2810,Z2810⟩⟩,⟨⟨Z546,(R Z4223 u103 103),Z7792,Z546⟩,⟨(R u29 Z1474 29),(R Z5052 u12 12),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z5781,Z2238,Z2238⟩,⟨(R (R Z3047 u124 124) u127 127),Z7082,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z906,Z4386,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5341,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,Z6212,Z2478,Z2478⟩,⟨Z3382,(R Z7447 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7626 u64 64),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4614,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1870,Z5527,Z1870,Z1870⟩,⟨(R Z2676 u124 124),Z6576,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4062 u12 12),Z7708,(R u72 Z386 72)⟩,⟨Z1380,(R Z4973 u12 12),Z1380,Z1380⟩,⟨(R u72 Z2076 72),Z5667,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6831,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z593,Z4272,(R Z7826 u64 64),Z593⟩,⟨(R u29 Z1501 29),Z5225,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2279 106),(R Z5833 u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7147,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z968,Z4436,Z968,Z968⟩,⟨Z1754,(R Z5382 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3471,(R Z7468 u80 80),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,(R (R Z7510 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1005,Z4496,Z1005,Z1005⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3765,(R (R Z7652 u24 24) u88 88),(R u72 Z185 72)⟩,⟨(R Z1198 u88 88),Z4715,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨Z2755,(R Z6652 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4092 u12 12) u103 103),Z7743,(R (R Z483 u12 12) u42 42)⟩,⟨(R u60 Z1417 60),(R Z5000 u12 12),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5715,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u49 Z2908 49),Z6856,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4322,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5263,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2332 45),Z6016,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7335 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,Z7534,(R u65 Z64 65)⟩,⟨Z1039,Z4536,Z1039,Z1039⟩,⟨Z1836,Z5467,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3830,(R (R Z7668 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1316,(R Z4938 u12 12),Z1316,Z1316⟩,⟨Z1999,Z5612,Z1999,Z1999⟩,⟨Z2786,(R Z6712 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4196,Z7772,(R u106 (R u78 Z504 78) 106)⟩,⟨Z1453,(R Z5024 u12 12),Z1453,Z1453⟩,⟨Z2220,Z5755,Z2220,Z2220⟩,⟨Z2999,(R (R Z6972 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5299,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6124 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3333,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R (R Z7575 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),Z4576,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,Z5501,Z1858,Z1858⟩,⟨(R u60 Z2645 60),(R Z6532 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z324 u8 8),Z3880,(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z324 u8 8)⟩,⟨Z1355,(R Z4957 u12 12),Z1355,Z1355⟩,⟨(R Z2053 u8 8),Z5645,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2835 u127 127),(R (R Z6819 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z551,Z4235,Z7799,Z551⟩,⟨(R u93 Z1484 93),Z5203,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R Z5792 u103 103),Z2242,Z2242⟩,⟨(R Z3051 u127 127),Z7086,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z924,Z4402,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5347,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6232 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3413,(R Z7453 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3725,(R (R Z7636 u24 24) u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨Z1167,(R Z4628 u103 103),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5540,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u124 124),Z6592,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4067 u12 12),(R Z7722 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1385,(R Z4979 u12 12),Z1385,Z1385⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5675,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2868,Z6840,Z2868,Z2868⟩⟩,⟨⟨Z600,Z4277,(R Z7836 u64 64),Z600⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2293 u124 124),Z5864,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7203 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4448,Z980,Z980⟩,⟨Z1770,Z5388,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R (R Z7478 u64 64) u80 80),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7496,(R u1 Z8 1)⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨Z1791,Z5408,Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R Z6328 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3735,(R (R Z7641 u24 24) u88 88),(R u72 Z172 72)⟩,⟨Z1174,(R Z4643 u103 103),Z1174,Z1174⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨Z2734,Z6612,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R Z4077 u12 12),(R Z7732 u64 64),(R u1 Z408 1)⟩,⟨Z1396,(R Z4985 u12 12),Z1396,Z1396⟩,⟨(R u106 Z2164 106),Z5693,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2877,Z6845,Z2877,Z2877⟩⟩,⟨⟨Z611,Z4292,Z611,Z611⟩,⟨(R u93 Z1530 93),Z5241,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),Z5968,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7256 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,Z7516,(R u1 Z37 1)⟩,⟨Z1019,Z4515,Z1019,Z1019⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R (R Z7657 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1278,(R Z4924 u12 12),Z1278,Z1278⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨Z2772,(R Z6672 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z491 78),(R Z4103 u12 12),Z7748,(R u78 Z491 78)⟩,⟨(R u60 Z1426 60),(R Z5007 u12 12),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,Z5723,Z2199,Z2199⟩,⟨(R u60 Z2947 60),(R Z6862 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z748,Z4331,Z748,Z748⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5272,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6044 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3306,(R Z7400 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7550,(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4548,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5475,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3860,(R (R Z7674 u24 24) u88 88),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1329,(R Z4943 u12 12),Z1329,Z1329⟩,⟨Z2032,Z5620,Z2032,Z2032⟩,⟨(R u63 Z2796 63),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z537 u12 12),Z4211,Z7779,(R Z537 u12 12)⟩,⟨(R Z1463 u124 124),(R (R Z5032 u12 12) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2229,(R Z5763 u103 103),Z2229,Z2229⟩,⟨(R u60 Z3009 60),(R (R Z7041 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4363,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5317,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2458 u64 64),Z6180,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3353,(R (R (R Z7431 u24 24) u80 80) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R Z7587 u64 64),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),Z4598,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z5515,Z1863,Z1863⟩,⟨Z2661,Z6548,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z332 72),Z3885,Z7697,(R u72 Z332 72)⟩,⟨Z1360,(R Z4964 u12 12),Z1360,Z1360⟩,⟨(R u72 Z2069 72),Z5657,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2840,(R (R Z6824 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z558,Z4254,(R Z7807 u64 64),Z558⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5807,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u60 Z3061 60),(R (R Z7109 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R Z1734 u42 42),Z5371,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R (R Z7460 u64 64) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7503 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z992,Z4476,Z992,Z992⟩,⟨(R Z1812 u103 103),Z5426,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z6344 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3756,(R (R Z7645 u24 24) u88 88),Z177⟩,⟨Z1191,Z4687,Z1191,Z1191⟩,⟨Z1946,(R Z5560 u103 103),Z1946,Z1946⟩,⟨Z2746,(R Z6628 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z440 65),(R Z4083 u12 12),Z7736,(R u65 Z440 65)⟩,⟨Z1409,(R Z4991 u12 12),Z1409,Z1409⟩,⟨(R u106 Z2176 106),Z5700,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2887,Z6849,Z2887,Z2887⟩⟩,⟨⟨Z615,Z4306,Z615,Z615⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5252,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2319 109),Z5988,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,Z7311,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z7522,(R u1 Z41 1)⟩,⟨Z1029,Z4520,Z1029,Z1029⟩,⟨Z1829,Z5455,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3800,(R (R Z7661 u24 24) u88 88),Z247⟩,⟨(R u93 Z1292 93),(R Z4928 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1975 u110 110),Z5599,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2776,(R Z6688 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z497 78),(R Z4108 u12 12),(R Z7758 u64 64),(R u78 Z497 78)⟩,⟨Z1441,(R (R Z5013 u12 12) u103 103),Z1441,Z1441⟩,⟨Z2209,Z5738,Z2209,Z2209⟩,⟨(R u60 Z2961 60),Z6870,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4336,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5280,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7405 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R (R Z7567 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R Z4559 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R Z5482 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6504,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3873,(R (R Z7678 u24 24) u88 88),(R u78 Z293 78)⟩,⟨Z1337,(R Z4948 u12 12),Z1337,Z1337⟩,⟨Z2038,(R Z5627 u103 103),Z2038,Z2038⟩,⟨Z2803,(R Z6805 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z543,Z4218,(R Z7786 u64 64),Z543⟩,⟨(R u29 Z1470 29),(R Z5045 u12 12),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨Z3041,(R (R (R Z7070 u24 24) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),Z5334,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2466,Z6196,Z2466,Z2466⟩,⟨Z3373,(R Z7444 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7609,(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z4606,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨Z2670,Z6564,Z2670,Z2670⟩⟩,⟨⟨(R Z352 u103 103),(R Z4056 u12 12),Z7705,(R Z352 u103 103)⟩,⟨Z1370,(R Z4969 u12 12),Z1370,Z1370⟩,⟨Z2073,Z5663,Z2073,Z2073⟩,⟨Z2852,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z562,Z4266,(R Z7814 u64 64),Z562⟩,⟨(R u93 Z1497 93),Z5218,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,(R Z5824 u103 103),Z2273,Z2273⟩,⟨(R u60 Z3068 60),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z960,Z4431,Z960,Z960⟩,⟨(R u106 Z1749 106),Z5377,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7464 u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7507 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨(R Z1817 u103 103),Z5434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,Z3762,(R (R Z7649 u24 24) u88 88),Z181⟩,⟨(R Z1195 u88 88),Z4703,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1950,Z5573,Z1950,Z1950⟩,⟨Z2752,Z6644,Z2752,Z2752⟩⟩,⟨⟨(R Z455 u77 77),(R Z4088 u12 12),(R Z7740 u64 64),(R Z455 u77 77)⟩,⟨Z1413,(R Z4996 u12 12),Z1413,Z1413⟩,⟨(R (R u106 Z2183 106) u110 110),Z5711,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2892 u88 88),Z6853,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4315,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),Z5259,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3209 u110 110),Z7317,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7530 u64 64),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),Z4531,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,Z5462,Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3826,(R (R Z7665 u24 24) u88 88),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1307,(R Z4933 u12 12),Z1307,Z1307⟩,⟨Z1987,Z5606,Z1987,Z1987⟩,⟨Z2783,(R Z6700 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u106 Z501 106),Z4190,(R Z7768 u64 64),(R u106 Z501 106)⟩,⟨Z1447,(R Z5019 u12 12),Z1447,Z1447⟩,⟨Z2214,Z5745,Z2214,Z2214⟩,⟨Z2990,(R Z6880 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),Z4347,(R (R (R Z798 u8 8) u12 12) u14 14),(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨Z1606,(R Z5287 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,(R (R Z7410 u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R (R Z7571 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z1101,Z4568,Z1101,Z1101⟩,⟨Z1855,Z5495,Z1855,Z1855⟩,⟨Z2626,Z6520,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3877,(R (R (R Z7684 u24 24) u64 64) u88 88),Z320⟩,⟨Z1349,(R Z4954 u12 12),Z1349,Z1349⟩,⟨Z2047,Z5639,Z2047,Z2047⟩,⟨Z2817,Z6813,Z2817,Z2817⟩⟩,⟨⟨Z547,(R Z4224 u103 103),(R Z7793 u64 64),Z547⟩,⟨(R u29 Z1475 29),Z5198,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,Z5784,Z2239,Z2239⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7083 u24 24) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z907,Z4387,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5342,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u110 110),Z6216,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3384,(R Z7449 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R (R Z7633 u24 24) u88 88),Z139⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨Z2677,Z6580,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z392 72),(R Z4063 u12 12),Z7709,(R u72 Z392 72)⟩,⟨Z1382,(R Z4974 u12 12),Z1382,Z1382⟩,⟨(R Z2077 u103 103),Z5668,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6834,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z594,Z4273,(R Z7829 u64 64),Z594⟩,⟨(R u29 Z1502 29),Z5226,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2281 106),Z5853,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7148,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z969,(R Z4439 u103 103),Z969,Z969⟩,⟨(R u106 Z1756 106),Z5384,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2515 113),(R Z6296 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7469 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z1009,Z4498,Z1009,Z1009⟩,⟨Z1821,Z5439,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3767,(R (R Z7653 u24 24) u88 88),(R u72 Z186 72)⟩,⟨(R Z1199 u88 88),Z4716,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨Z2762,Z6656,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),(R Z4098 u12 12),Z7744,(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨Z1418,(R Z5002 u12 12),Z1418,Z1418⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5717 u103 103),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u113 Z2921 113),Z6857,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4324,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1564 29),Z5266,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z6020,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z7535,(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),Z4538,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z5468,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3831,(R (R Z7669 u24 24) u88 88),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1321,(R Z4939 u12 12),Z1321,Z1321⟩,⟨Z2001,Z5613,Z2001,Z2001⟩,⟨Z2787,(R (R Z6719 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4198,Z7773,Z512⟩,⟨Z1456,(R Z5025 u12 12),Z1456,Z1456⟩,⟨Z2221,Z5756,Z2221,Z2221⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6973 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4354,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5301,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2435,Z6136,Z2435,Z2435⟩,⟨Z3335,(R (R (R Z7426 u24 24) u80 80) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,(R (R Z7576 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),Z4583,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,Z5504,Z1859,Z1859⟩,⟨(R u60 Z2646 60),Z6536,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z325 u8 8),Z3881,Z7689,(R Z325 u8 8)⟩,⟨Z1356,(R (R Z4958 u12 12) u103 103),Z1356,Z1356⟩,⟨(R Z2055 u8 8),Z5648,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2836 u103 103),(R (R Z6820 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z554,Z4239,Z7801,Z554⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,(R Z5794 u103 103),Z2247,Z2247⟩,⟨(R u60 Z3054 60),Z7088,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z930,Z4406,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5353,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6236 u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3417,(R Z7454 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3726,(R (R Z7637 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R Z1170 u24 24),(R Z4634 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5543 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4070 u12 12),(R Z7726 u64 64),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1388,(R Z4980 u12 12),Z1388,Z1388⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5676,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2869,Z6841,Z2869,Z2869⟩⟩,⟨⟨Z601,Z4278,(R Z7839 u64 64),Z601⟩,⟨(R u29 Z1509 29),Z5231,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),(R (R Z5906 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7204,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,Z4449,Z981,Z981⟩,⟨Z1786,(R Z5391 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2519 113),(R Z6308 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z7479 u80 80),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35710 ok35710)
