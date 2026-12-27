import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8707691947592964833302) (lf 57349)) (node (lf 15503646887) (lf 9371729701549977747484) (lf 15503646887) (lf 15503646887)) (node (lf 47834057990151) (lf 109963377180726) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 91269867634726) (lf 7315726437) (lf 7315726437))) (node (node (lf 1646729) (lf 3408215) (lf 8707836071577133973542) (lf 1646729)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1144024264971239496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478797) (lf 1130538761970434152) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 1134992876326379548) (lf 9076870070726705397868) (lf 1220629)) (node (lf 65424633159703) (lf 8264952087519248678956) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 698136016694919176) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194641) (lf 9002983960264349253640) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478020865789331144716) (lf 963880277192015939) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 11677581358) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1071941932995690510) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 7969885230639977381902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3326247) (lf 9002983967960930648086) (lf 1335443)) (node (lf 101166211170440) (lf 7822284264148849655836) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1130522266074546232) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 8707836081472738623544) (lf 9887797112474035109892)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 123158993305676) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823949) (lf 7969624018563054534664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954848892909928580) (lf 963864884029186092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1044920334828765192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 7969669056758351577100) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399822) (lf 1335374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 7896026217641687826484) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 1044920335634071572) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678942) (lf 675621313334919188) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1220741) (lf 3277113) (lf 8560118002699601379364) (lf 1220741)) (node (lf 3020201997) (lf 9298077833243826683932) (lf 3020201997) (lf 3020201997)) (node (lf 15638012041) (lf 9371864829330008408128) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3277173) (lf 8781623065464292442182) (lf 112711552966797)) (node (lf 64324987297813) (lf 963857187447881758) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623764) (lf 1135039055815114830) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856700463) (lf 8559964864919107715080) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 1135002771931029550) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 9371954890327439704108) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 1130493675819008012) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980628) (lf 9076689873965052117004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 303139) (lf 16107044899) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 7822338320538517733428) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 972859988789911574) (lf 14967038111) (lf 14967038111)) (node (lf 1729451533659799616) (lf 891794095449096212) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8707908128071660404772) (lf 13355786375)) (node (lf 1062952877763625100) (lf 9371909845535072895004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480331) (lf 9298122889031309770816) (lf 15906480331) (lf 15906480331)) (node (lf 16175145189) (lf 138005084799056) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911371) (lf 3506559) (lf 1071984262045827152) (lf 96217938911371)) (node (lf 103915996881045) (lf 9372026940224896368670) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 138552827412566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144045712696983726) (lf 9002839845076273135624) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155861) (lf 12215148598) (lf 5973155861) (lf 5973155861)) (node (lf 1564827) (lf 9371765740242601426990) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 7305649321597894688782) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15369412773) (lf 9297870667660967264284) (lf 15369412773) (lf 15369412773)) (node (lf 14295867593) (lf 9371909858729212428340) (lf 14295867593) (lf 14295867593)) (node (lf 876647) (lf 90170356006948) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9003074038853966594068) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548869) (lf 3490079) (lf 8560181045397803286550) (lf 548869)) (node (lf 127005338427527) (lf 7896017197248293535772) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3359067) (lf 891813886658396216) (lf 11476770955)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 123158724870216) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792429645) (lf 1108015258624950299) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3557007381) (lf 86866653634590) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 7896026213243641315372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1130485978969063432) (lf 135804250415303) (lf 135804250415303)) (node (lf 925777) (lf 9076842994153359736840) (lf 925777) (lf 925777))) (node (node (lf 85837127663780156267462668) (lf 13422362691) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 95509714830349899516968988) (lf 116559910174766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6241755165) (lf 675621316220600340) (lf 6241755165) (lf 6241755165)) (node (lf 114852565098911132447113276) (lf 1044913185855504398) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 9076843001849941131286) (lf 1409359877)) (node (lf 127555698196616) (lf 105563585773596) (lf 127555698196616) (lf 127555698196616)) (node (lf 57730333810761) (lf 139650191573046) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 1071957876786708536) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 3228009) (lf 8781695115361749106744) (lf 10537246859)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 138552156323916) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 6789068426640514777096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 11543273516) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 1008900880974069804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1071941932593037320) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 7969732107153134878732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8191210140077751713934) (lf 963886874261880899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9371765743541136310324) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1130534358286712852) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 6125057704176870785044) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 59926403915789) (lf 1080949679992717340) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1080969471202017344) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863536651) (lf 3277175) (lf 8781695123058330501190) (lf 43433863536651)) (node (lf 93091568025198314593222676) (lf 1144001175227056158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 117661971955796) (lf 134704738771155) (lf 134704738771155)) (node (lf 110620845065368920025317422) (lf 7969732104954111623176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851410) (lf 864790095440904244) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516157) (lf 6715425586424339398702) (lf 516157) (lf 516157)) (node (lf 119311374647496) (lf 891797947766325260) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1107962482066587660) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 9298077846437966217268) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 1044920335768289302) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 8781541973183208931348) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 7305739406784581795878) (lf 11208417415)) (node (lf 4228243495) (lf 9298239962830412316700) (lf 4228243495) (lf 4228243495)) (node (lf 14832738445) (lf 9298167925027583557696) (lf 14832738445) (lf 14832738445)) (node (lf 1925227) (lf 1130531064315183192) (lf 1925227) (lf 1925227))) (node (node (lf 1171597) (lf 711654507528044572) (lf 1099008059235991632) (lf 1171597)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9298240000213807661152) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211053) (lf 8560181037701221892104) (lf 7584211053) (lf 7584211053))) (node (node (lf 1261056277933637652) (lf 954868679756505152) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365782) (lf 8707601871202370748430) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 125905692565637) (lf 7895981168451274506268) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295834757) (lf 138550545711156) (lf 14295834757) (lf 14295834757)) (node (lf 1892581) (lf 1044925280483049499) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 7305649325995941199894) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 972859988790345750) (lf 1138821)) (node (lf 15637733541) (lf 9371756723147742019612) (lf 15637733541) (lf 15637733541)) (node (lf 126458200129735) (lf 12214452278) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908965) (lf 1130534359494672422) (lf 1908965) (lf 1908965))) (node (node (lf 13624500363) (lf 3539291) (lf 8781541992974418231352) (lf 13624500363)) (node (lf 4362461229) (lf 8855247890182446678046) (lf 4362461229) (lf 4362461229)) (node (lf 62127843418185) (lf 138551887888456) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623227781164) (lf 1108016360619688046) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339626131) (lf 1134993975838007326) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 7896071249239915102252) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1130494775062216712) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175186156) (lf 6051171644292049518604) (lf 16175186156) (lf 16175186156))) (node (node (lf 14832607389) (lf 1080976068271767619) (lf 14832607389) (lf 14832607389)) (node (lf 16980123837) (lf 117659421818926) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130494775867523092) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 1107963581578215438) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 11611234443) (lf 7822320292945868685340) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 8855337980866691924032) (lf 14564270279) (lf 14564270279)) (node (lf 7986798663) (lf 108862053679174) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 3539307) (lf 972886377069412422) (lf 10537246853)) (node (lf 16308920467) (lf 9371810767442782191646) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 14227767374) (lf 16309182611) (lf 16309182611)) (node (lf 139104127393965) (lf 8559955857719852957704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 810743601377476654) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 1107970729612066824) (lf 6510288983) (lf 6510288983)) (node (lf 13724904574675183108148) (lf 7305739392490930634764) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1581215) (lf 1135023662652096579) (lf 1581215) (lf 1581215)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 738675561106538518) (lf 6376054815) (lf 6376054815)) (node (lf 8523751521) (lf 8707601874500905631764) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 972867685371740196) (lf 2617368583)) (node (lf 103915460010125) (lf 8265096193911231774748) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656552321162) (lf 8265096213702441074752) (lf 128656552321162) (lf 128656552321162)) (node (lf 13282160193960349040712) (lf 138003205521488) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9076870049835984470086) (lf 9961593097067773902854)) (node (lf 99517816152213) (lf 8855401012569777553438) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007239381) (lf 131955623329876) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 747672310303211528) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675913) (lf 12080930868) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 8855247898978539700270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1044920335097200652) (lf 761931) (lf 761931)) (node (lf 69826975162423) (lf 9003056020057410568204) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10773132750418740527108) (lf 1144052852273938499) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 532541) (lf 12080234548) (lf 532541) (lf 532541)) (node (lf 15101321433) (lf 1130534358420930582) (lf 15101321433) (lf 15101321433)) (node (lf 3449251) (lf 1062930883168305172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3539279) (lf 7969885243834116915238) (lf 1122313)) (node (lf 7449468943) (lf 9372080982320913285148) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 9372026958916594040896) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 900805692213190684) (lf 8781695132953935151192) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 9372081019704308629600) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211025) (lf 972852292208951304) (lf 7584211025) (lf 7584211025))) (node (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 900815588220796974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 891797947900542990) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 747675608838094862) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10846928735012479320070) (lf 6715398554930970476572) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125358554317000) (lf 7896071254737473241142) (lf 125358554317000) (lf 125358554317000)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 7305658333195195957270) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1107967979624726550) (lf 1204359)) (node (lf 12416491657) (lf 8264961085922410414108) (lf 12416491657) (lf 12416491657)) (node (lf 126458200121478) (lf 8855401025763917086774) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676901) (lf 891813891691561016) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3440993) (lf 1062950674377605176) (lf 42333143932939)) (node (lf 167130062766124) (lf 7527091324072197799966) (lf 167130062766124) (lf 167130062766124)) (node (lf 12396716473473078771784) (lf 13690847308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127639757) (lf 5534653800828964536328) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 810742495423397932) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 85221278613512) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913395) (lf 7969660049559096819724) (lf 7986913395) (lf 7986913395))) (node (node (lf 34636696838159) (lf 1144026463994478659) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 9298239972726016966702) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130512368053829652) (lf 14832803997) (lf 14832803997)) (node (lf 8523800687) (lf 9076842997451894620174) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 9002758795676143108132) (lf 10000375941)) (node (lf 15771984011) (lf 9371846795140289593372) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 8265060184905422045248) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1130522267014070342) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758603405) (lf 3162479) (lf 1098987168514834502) (lf 13758603405)) (node (lf 31339638464533) (lf 9298059819944828796958) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158293) (lf 1144031961552699470) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298226494919463764140) (lf 6789077433839769534472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 954858784151855150) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 117659287601196) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 698139315498287116) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 7969885229540465754124) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843357) (lf 1135024762163740739) (lf 1843357) (lf 1843357)) (node (lf 12953575599) (lf 9371810779537410097204) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 891797948437413910) (lf 15101321431) (lf 15101321431)) (node (lf 8389533761) (lf 828743700665794580) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 1098968476817162276) (lf 4765048839)) (node (lf 1062952877763674276) (lf 9371900838335818137628) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285802504266) (lf 9371900858127027437632) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404873) (lf 138004547862608) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 3506557) (lf 1071975465952673872) (lf 11745222795)) (node (lf 134702859493557) (lf 123155906297886) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771093) (lf 123159664394326) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374758) (lf 828737103596027912) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5972877321) (lf 1144013269854871604) (lf 5972877321) (lf 5972877321)) (node (lf 1548443) (lf 819750794927980590) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1071941932861472780) (lf 1827037) (lf 1827037)) (node (lf 113039213249465437307715638) (lf 6051207674188580175886) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12148121765) (lf 711654508266242076) (lf 12148121765) (lf 12148121765)) (node (lf 106115624304824) (lf 9371900851529957670964) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 828752501791981604) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8707836061681529323540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004103) (lf 3391829) (lf 1071947978161913894) (lf 13490004103)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 112163608428616) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1071984265065775208) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 9076861052532334362712) (lf 14161191059)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 139654889193596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722695761) (lf 1107960283043332104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 109962102161480) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 112161863598126) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 972862741193359374) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 7969822180245194080270) (lf 2072827) (lf 2072827))) (node (node (lf 12282355879) (lf 8264925057125391384604) (lf 12282355879) (lf 12282355879)) (node (lf 125358554316932) (lf 9298023804341949300790) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 7305739397988488773654) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 9002839852772854530070) (lf 90117)) (node (lf 15503515783) (lf 7084360458003596869660) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 9298059833138968330294) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 137999850012710) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3424599) (lf 8781623047872106397734) (lf 1138699)) (node (lf 131404458745999) (lf 9297933719155262193694) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523156041) (lf 116561655005256) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 1130534364192292972) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1946329107) (lf 1144000075715338268) (lf 9076897092324469669996) (lf 1946329107)) (node (lf 93694038668630720082395158) (lf 98967589650476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1130481580922486792) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584161873) (lf 9076770936559321677832) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164980977407000588) (lf 1080973872671359048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 1135002771931119662) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1130534357884059662) (lf 8389369941) (lf 8389369941)) (node (lf 8389566573) (lf 8560181040999756775438) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 729663413244969092) (lf 3457327) (lf 9076770944255903072278) (lf 729663413244969092)) (node (lf 127555698213028) (lf 7896071240443822080028) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 8781623057767711047736) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 7527136360068471586846) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 9298167931624653324364) (lf 7718232147) (lf 7718232147)) (node (lf 132507057823917) (lf 8707493781512778776584) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087519248530) (lf 1080958479508570156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 8265060173910305767468) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 1130531058946473992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546511) (lf 639043) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 7969669061156398088212) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1351813) (lf 3309881) (lf 8707691955289546227748) (lf 1351813)) (node (lf 7315234853) (lf 9371864809538799108124) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906121) (lf 954868679756595264) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3342709) (lf 9002983994349209714758) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 1008893184392675358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 16912449614) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 61030076637231) (lf 8707538817509052563464) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 131952938975276) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 747682759690207244) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513980596) (lf 972854491232206860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 16107462768) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7896125296833490157620) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 972862741730230294) (lf 17114587295) (lf 17114587295)) (node (lf 1729450434148171840) (lf 7969885233938512265236) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 9003056033251550101540) (lf 10134610055)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 9371909865326282195008) (lf 13758980237) (lf 13758980237)) (node (lf 15638241481) (lf 135250333057104) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3211649) (lf 1099005860212703312) (lf 96217938911367)) (node (lf 134702859460773) (lf 138549069316126) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 9076626821371245559816) (lf 1974385) (lf 1974385))) (node (node (lf 5973155849) (lf 12214362166) (lf 5973155849) (lf 5973155849)) (node (lf 2056383) (lf 864786791201767470) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130538755796418572) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 738668409583337486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369281669) (lf 6641602571436743295004) (lf 15369281669) (lf 15369281669)) (node (lf 15369609417) (lf 123157382692916) (lf 15369609417) (lf 15369609417)) (node (lf 843843) (lf 90168208523300) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 9076861015148939018260) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 8707754997987748134934) (lf 90119)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 112162400469046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1130531060959739942) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3391835) (lf 7969885253729721565240) (lf 13624254603)) (node (lf 1071961176664260750) (lf 7084360459103108497438) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 9298167929425630068808) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 1108015261108060268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704491029) (lf 954849988058832926) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 738675560167014408) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 8781713103371979554824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312397) (lf 1135017065582231619) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 9371900848231422787630) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 1130485979774369812) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 1062927584633421838) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 8781713111068560949270) (lf 2483101701)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 9372080996614564446262) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 1130534360702631992) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988683) (lf 3260777) (lf 8781713129760258621496) (lf 11610988683)) (node (lf 16308936883) (lf 8855301933377975222302) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 139651667968076) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 7305577260705321746440) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1080958476085739564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130534357481406472) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300533) (lf 8560027917512914272268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302685) (lf 1080980466318344259) (lf 1302685) (lf 1302685)) (node (lf 4228309039) (lf 864790089736650804) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1098963531162615828) (lf 6510338079) (lf 6510338079)) (node (lf 8523849841) (lf 7305649324896429572116) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 95119232770189) (lf 10469621788) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 12885540928) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1107994370387132486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536647) (lf 3342711) (lf 9003056051943247773766) (lf 43433863536647)) (node (lf 101716973740197) (lf 8855392005370522796062) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416787) (lf 9298122900026426048596) (lf 16443416787) (lf 16443416787)) (node (lf 140203907735787) (lf 8560027915313891016712) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 954862087988478004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 7084360467899201519662) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 1130512367516958732) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 954862082686828596) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 1130531059885998102) (lf 6510321745) (lf 6510321745)) (node (lf 3219847) (lf 9076689878363098628116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 7969822193439333613606) (lf 13355901063)) (node (lf 3154436111) (lf 9372026939125384740892) (lf 3154436111) (lf 3154436111)) (node (lf 15906480269) (lf 9371954901322555981888) (lf 15906480269) (lf 15906480269)) (node (lf 7449976939) (lf 1062968269717995608) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171593) (lf 774708756574732316) (lf 1108015258624950352) (lf 1171593)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 9372026976508780085344) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211049) (lf 8707754990291166740488) (lf 7584211049) (lf 7584211049))) (node (node (lf 1261056277933637640) (lf 963875879145463872) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365750) (lf 8781388847497343172622) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576581) (lf 139650057355316) (lf 15369576581) (lf 15369576581)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 738672807629848598) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1044917583902015510) (lf 1204357)) (node (lf 12416508041) (lf 7084369465202851627036) (lf 12416508041) (lf 12416508041)) (node (lf 117661167575174) (lf 1144014369366589494) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 9076689898154307928120) (lf 7453250302387237781643)) (node (lf 7583686701) (lf 98966650126366) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192781) (lf 139651399532616) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 1130538762373087342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 1144001175226966046) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 828747552714588168) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175186152) (lf 8559928838321111941132) (lf 16175186152) (lf 16175186152))) (node (node (lf 121506572181645) (lf 13691543628) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 828743703551475732) (lf 15101304989) (lf 15101304989)) (node (lf 1139548160517701820) (lf 8560262105793049591822) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 747687703466000420) (lf 10000343173)) (node (lf 15772000427) (lf 8265042150715703230492) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 109964048269376) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 108859906195526) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3195245) (lf 1044943972181082182) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 7822320294045380313118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771796639890) (lf 1008923970718318670) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298240007368016167116) (lf 8707529810309797806088) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 30238650327059) (lf 819750800632234030) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 9298113870836938735660) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1130538755527983112) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576213) (lf 7969822179145682452492) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843359) (lf 1144030862041055299) (lf 1843359) (lf 1843359)) (node (lf 8523341871) (lf 8855301945472603127860) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 747682760361295894) (lf 8523604047) (lf 8523604047)) (node (lf 8523751489) (lf 6789149498030877360148) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1044925280483409956) (lf 4764852231)) (node (lf 130304812884133) (lf 8855392004271011168284) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 127553751547984) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9076897071433748742214) (lf 9961593105863866925062)) (node (lf 134702322573477) (lf 117658348077086) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237781) (lf 9372026969911710318676) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735727) (lf 7969741112153366380552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825393685) (lf 12080144436) (lf 3825393685) (lf 3825393685)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1130531059214909452) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10773348923200854310916) (lf 6641539521041959993372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532537) (lf 7896161325630509187124) (lf 532537) (lf 532537)) (node (lf 15101305049) (lf 1130537656955863062) (lf 15101305049) (lf 15101305049)) (node (lf 3482023) (lf 1071938082557263892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899020807) (lf 3178833) (lf 9076689888258703278118) (lf 4899020807)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 138551351017536) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 1130538760896692312) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 900805692213452828) (lf 9003056061838852423768) (lf 1543675923)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 138554572243056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 925807) (lf 1044909887320621064) (lf 925807) (lf 925807))) (node (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130512367651176462) (lf 1663131) (lf 1663131)) (node (lf 9372058511608756486326) (lf 7969741115451901263886) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10847144912193109418018) (lf 7084333436405832597532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 116561924391044) (lf 8265006136212335362102) (lf 116561924391044) (lf 116561924391044)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 747680006884605974) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 8560262110191096102934) (lf 1335431)) (node (lf 15637880997) (lf 100066027552796) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 1130512370469748792) (lf 2007269) (lf 2007269))) (node (node (lf 42333143932933) (lf 3473761) (lf 1071957873766563896) (lf 42333143932933)) (node (lf 167133283991596) (lf 819741998834958366) (lf 167133283991596) (lf 167133283991596)) (node (lf 12396716473473078755400) (lf 8265096220299510841420) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 6051162634893771505672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 900814494413422636) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 7822320301741961707564) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 137997836746760) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 8707529812508821061644) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551816850382935736334) (lf 116553870327875) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 138550143057966) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 85222083919892) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 9076861011850404134926) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 7305739405685070168100) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 7822338307344378200092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 8855355995265201438784) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758734477) (lf 3285391) (lf 1107994367903793222) (lf 13758734477)) (node (lf 64325255864357) (lf 7896125284738862252062) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230546) (lf 15033172046) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 963865983540813870) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 9298122878036193493036) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 698140415009931276) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 8560181039900245147660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15101075613) (lf 1144031961552699459) (lf 15101075613) (lf 15101075613)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743)) (node (lf 8389402689) (lf 7969822183543728963604) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1107975676206120996) (lf 9597689991)) (node (lf 1062944631225090188) (lf 8855401011470265925660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052440094493458444) (lf 8265105220901695832128) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175145191) (lf 130852286480464) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480967) (lf 3539325) (lf 1098997064119550032) (lf 10671480967)) (node (lf 101716973625493) (lf 9371954882630858309662) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 131955757547606) (lf 16443482325) (lf 16443482325)) (node (lf 1080995317913796782) (lf 7969822176946659196936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5973155863) (lf 864791194952532022) (lf 5973155863) (lf 5973155863)) (node (lf 2056381) (lf 7896026214343152943150) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 6789077437138304417806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11611185285) (lf 8264852999531353325596) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8781623037976501747732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122437) (lf 3424597) (lf 1098969576328790054) (lf 1122437)) (node (lf 131403384971407) (lf 7895981169550786134046) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 963880277192065096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1130534363923857512) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 1080949679992627228) (lf 8781713156148537688168) (lf 12013723795)) (node (lf 65424767508503) (lf 810742496161595436) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 85221278965768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194665) (lf 8560262102494514708488) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269899) (lf 109956397858883) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 963865983540903982) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 8781478919489890746382) (lf 2089211) (lf 2089211))) (node (node (lf 11745419399) (lf 8855220867485170778140) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 900819986267308086) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 828744800177422358) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 891795194960723990) (lf 155653)) (node (lf 100617059360903) (lf 7379508363183486566428) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 9371846809433940754486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 972868789379727398) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3473751) (lf 8707908129171172032550) (lf 1006739467)) (node (lf 855780147877691534) (lf 7895990176750040891422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 117661166649416) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1099008061853302892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3556941843) (lf 783713201077731358) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 9371756731943835041836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 698139315229851656) (lf 135804653084887) (lf 135804653084887)) (node (lf 925801) (lf 8707908112678497615880) (lf 925801) (lf 925801))) (node (node (lf 10478164998020038606868) (lf 1080973869248479299) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 8265096203806836424750) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1107970730014720014) (lf 6241820701) (lf 6241820701)) (node (lf 8389566557) (lf 9076689875064563744782) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1089541) (lf 3178801) (lf 8707908120375079010326) (lf 1089541)) (node (lf 127554490237064) (lf 8265006121918684200988) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166964745) (lf 131953610063926) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121271134789642) (lf 3178857) (lf 9002983986652628320312) (lf 9887797121271134789642)) (node (lf 92487031301390908245950482) (lf 864777995108745246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151123) (lf 9371954907919625748556) (lf 5839151123) (lf 5839151123)) (node (lf 139104396091597) (lf 8707502788712033533960) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087049461892) (lf 1080958476085649452) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 8855355984270085161004) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1062934733338279944) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819095703) (lf 138546787237955) (lf 12819095703) (lf 12819095703)) (node (lf 4362592303) (lf 8855256909476329340980) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443547838) (lf 8707538824106122330132) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3359035) (lf 891802891542118436) (lf 1105927)) (node (lf 4094009357) (lf 963856087936253980) (lf 4094009357) (lf 4094009357)) (node (lf 1044953874296258696) (lf 963875879145553984) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3211639) (lf 9076770970644182138950) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1080950779504345118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262711230484) (lf 17046683726) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69826438291503) (lf 8781325793804024987656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 819742003734659206) (lf 1144009971319988270) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 138550008840236) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627905638600) (lf 1130494775330652172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041812513849524) (lf 1062926485121794060) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265060178308352278580) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 972859991139221526) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 9076843009546522525732) (lf 11208351879)) (node (lf 3154468903) (lf 9371954881531346681884) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 8855446067257749012544) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 138005219033168) (lf 16175145161) (lf 16175145161))) (node (node (lf 783713206178758790) (lf 3244417) (lf 1108013059601662032) (lf 783713206178758790)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 9372081014206750490710) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 891787498379329544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261038683465875464) (lf 1135007169977540662) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 7822284274044454305838) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 7969732108252646506510) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413499013) (lf 7379472334386467536924) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758963845) (lf 9371954894725486215220) (lf 13758963845) (lf 13758963845)) (node (lf 942187) (lf 137999715794980) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 9002902903167637831702) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 98966515908636) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 1008906378532208694) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3440987) (lf 8560181064089500958776) (lf 11476787339)) (node (lf 1071961176664227982) (lf 810734799580200990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 9371954905720602493000) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 1108015258960576620) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704687637) (lf 10940039198) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 7379562415175108132908) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 1130493675550572552) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 9003074032256896827400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12684861581) (lf 1144024264971190339) (lf 12684861581) (lf 12684861581)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 738675560972320788) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 1071934784022380558) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 9076861016248450646038) (lf 1409392645)) (node (lf 3154485291) (lf 9371810766343270563868) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 900825483825446976) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1130537659237564472) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472331) (lf 3309929) (lf 9076861034940148318264) (lf 13758472331)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 963886874261880910) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 666607517010395144) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 1144008874291871788) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 11543363628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1098963530357309448) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 9002749775282748817420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12953313437) (lf 14228414548) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1130537656821645332) (lf 6376054863) (lf 6376054863)) (node (lf 8523849825) (lf 738671708118220820) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 130303739125925) (lf 1134992876326469660) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1144019866924728384) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130538759688732742) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3449251) (lf 9076843028238220197958) (lf 43433863667727)) (node (lf 101716973740181) (lf 116558836432926) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 9371909876321398472788) (lf 14295916693) (lf 14295916693)) (node (lf 132507192090799) (lf 8707601867903835865096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851398) (lf 963869282075697204) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 810743595673223214) (lf 1007679) (lf 1007679)) (node (lf 123159866671304) (lf 85221547048972) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975260759) (lf 8707836057283482812428) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 1008905279020580916) (lf 4362592313) (lf 4362592313)) (node (lf 6510288977) (lf 1062934734277804054) (lf 6510288977) (lf 6510288977)) (node (lf 3293443) (lf 972858889278717972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 9002839861568947552294) (lf 13356032135)) (node (lf 7449468967) (lf 138548935098396) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464460) (lf 131954281152576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315742795) (lf 1062968267570511960) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155209) (lf 810737553593761820) (lf 1108019656671526992) (lf 1155209)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907527) (lf 138553498501216) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129856913489) (lf 9002902895471056437256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056277933621256) (lf 1008911880586788928) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056363) (lf 105564793733166) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 1144050111280234678) (lf 9002749776382260445198) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 15369674957) (lf 9372080995515052818484) (lf 15369674957) (lf 15369674957)) (node (lf 1990885) (lf 1044925281758674980) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1062931982679932950) (lf 1335429)) (node (lf 15637880999) (lf 7379517370382741323804) (lf 15637880999) (lf 15637880999)) (node (lf 126457260597382) (lf 116560447045686) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443613413) (lf 1107976778201088038) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3375457) (lf 972878680488017976) (lf 1155085)) (node (lf 7583834159) (lf 7084369466302363254814) (lf 7583834159) (lf 7583834159)) (node (lf 12396716465226540220488) (lf 963882476215320652) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873101) (lf 1130538762775740532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 891797947497889800) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175169768) (lf 5534689831825006821388) (lf 16175169768) (lf 16175169768))) (node (node (lf 8117414155484147122316) (lf 13690830915) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1130504671472320532) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 8781623034677966864398) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 7969741127546529169444) (lf 11074084997)) (node (lf 11745452171) (lf 109961632350236) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 918839882334961728) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 138001997496390) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3244397) (lf 1062958370958999622) (lf 13758472325)) (node (lf 1482805) (lf 8265042151815214858270) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1080981565829988430) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 8781316786604770230280) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 900815587818102830) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 698136016963354636) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 8707691942095406694412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15101075615) (lf 14362632278) (lf 15101075615) (lf 15101075615)) (node (lf 8523341855) (lf 105565196386356) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 1130494776001740822) (lf 6375989279) (lf 6375989279)) (node (lf 8523620417) (lf 747678907372978196) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 1062939679261327396) (lf 2617434119)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 116561118134336) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621357445551800392) (lf 138004279394384) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9961593105864873598982) (lf 3391869) (lf 1044953867785797712) (lf 9961593105864873598982)) (node (lf 134702322573461) (lf 9298122870339612098590) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443449557) (lf 138552693194836) (lf 16443449557) (lf 16443449557)) (node (lf 140203773485231) (lf 8707610875103090622472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972877333) (lf 1135006070465912884) (lf 5972877333) (lf 5972877333)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1062934733606715404) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 6051198666989325418510) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10773348927598900822020) (lf 7084261378811794538524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575609) (lf 8265096207105371308084) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095064) (lf 1130538756467507222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3514795) (lf 1098959680724140052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989884648439812) (lf 3244369) (lf 972868784883367974) (lf 1188989884648439812)) (node (lf 91277957943849737030778894) (lf 7084324430306089467934) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 139650862661696) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 1062977065811017832) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 9076843038133824847960) (lf 10134659219)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 139654083887216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211025) (lf 1062924286098538504) (lf 7584211025) (lf 7584211025))) (node (node (lf 1286299) (lf 1135012667535679552) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 918829986730311726) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 85221681266702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 7305739393590442262542) (lf 1024123) (lf 1024123))) (node (node (lf 10847144907794593103878) (lf 7379481341585722294300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358017413252) (lf 8855301946572114755638) (lf 125358017413252) (lf 125358017413252)) (node (lf 1892515) (lf 1098968479434702884) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 7969741119849947774998) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 8707836062781040951318) (lf 1204363)) (node (lf 15637717129) (lf 7379562406379015110684) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852103) (lf 9298122883533751631926) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 101165472284728) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3514795) (lf 1107986671322398776) (lf 42334217805837)) (node (lf 167133284139054) (lf 8264961087021922041886) (lf 167133284139054) (lf 167133284139054)) (node (lf 1728595) (lf 116561923440716) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 6789032397843495747592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 918828892922937388) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 972862740790706184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 6789077436038792790028) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960965571011592206) (lf 117653516173379) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 139649654702126) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 137998642053140) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388959) (lf 6124994653782087483412) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1155205) (lf 3506487) (lf 828752496758816804) (lf 1155205)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 112163071557696) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 3482023) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 64325255864341) (lf 8265060166213724373022) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200349672429731860) (lf 1144037459110920270) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826572574799) (lf 675614716265152520) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937331252) (lf 123156845821996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123709622509781) (lf 1130485979237498892) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 8707754992490189996044) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843393) (lf 15033720928) (lf 1843393) (lf 1843393)) (node (lf 17114341567) (lf 109963242962996) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 85222218137622) (lf 15101321375) (lf 15101321375)) (node (lf 7584096321) (lf 8707691946493453205524) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 8560262117887677497380) (lf 10134560903)) (node (lf 1062952877763674252) (lf 117658213859356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 8855401031261475225664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 138004682096720) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222791) (lf 3359103) (lf 1108004263508508752) (lf 11745222791)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 9298239994716249522262) (lf 14832803989) (lf 14832803989)) (node (lf 1144046262788374702) (lf 8560117987306438590472) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825377289) (lf 864791188510081078) (lf 3825377289) (lf 3825377289)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1098963530625744908) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 6125057700878335901710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15369347237) (lf 8855148809891132719132) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1130512369127571492) (lf 827459) (lf 827459)) (node (lf 3227913) (lf 9002983966861419020308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004101) (lf 3539285) (lf 1107976775717748774) (lf 13490004101)) (node (lf 105015105872015) (lf 8264916051025648255006) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 1008916274136858696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 1099005862830047336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 10940022812) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 129752774959212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584194641) (lf 8707836055084459556872) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286173) (lf 954873077803057219) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1008901980485697582) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130531059349127182) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 9002839848374808018958) (lf 2056435) (lf 2056435))) (node (node (lf 15503581351) (lf 95667980976156) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 7822320307239519846454) (lf 47834058006599) (lf 47834058006599)) (node (lf 1089999768121016482) (lf 891803996086911014) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3490077) (lf 7969822184643240591382) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 7969885235038023893014) (lf 286725)) (node (lf 127005875364007) (lf 810733700068573212) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 7896125297933001785398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 1130522264866586662) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3539287) (lf 9076861025044543668262) (lf 9597722763)) (node (lf 1071961176664260774) (lf 8264925058224903012382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 8855446071655795523656) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946329093) (lf 900806791725080606) (lf 1946329093) (lf 1946329093)) (node (lf 93696104703966975552176150) (lf 7084369473998944649260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 698140414741495816) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584161873) (lf 9003056017858387312648) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164998020038606860) (lf 13423108168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 8855392014166615818286) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1130538755930636302) (lf 8389369933) (lf 8389369933)) (node (lf 8389566525) (lf 972855590743834638) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 872488965) (lf 3211569) (lf 8781695096670051434518) (lf 872488965)) (node (lf 127555698213000) (lf 8855301932278463594524) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1062950675384467512) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121271134789636) (lf 3211625) (lf 8707908139066776682552) (lf 9887797121271134789636)) (node (lf 12282405043) (lf 7896071241543333707806) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 131955086458956) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 5534689829625983565832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 11544059948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130533257969762312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 738667310071709708) (lf 2007157) (lf 2007157))) (node (node (lf 14966579351) (lf 139646433083459) (lf 14966579351) (lf 14966579351)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1071941933398343700) (lf 6510338127) (lf 6510338127)) (node (lf 1148555359906676926) (lf 8781325800401094754324) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 7315234829) (lf 1008892084881047580) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 1008911876090347584) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1098987171132375110) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3252619) (lf 8707908146763358076998) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 10603839518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368595) (lf 8855401042256591503444) (lf 14564368595) (lf 14564368595)) (node (lf 69826438094895) (lf 738665111048454152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963857191810515078) (lf 819754099167117364) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 139649520484396) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687700) (lf 828747552983023628) (lf 123159866687700) (lf 123159866687700)) (node (lf 1103514964915290292) (lf 1098955282677628940) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 1144046257687216240) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 112162266251316) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 1130522263792844822) (lf 6510338137) (lf 6510338137)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 9076861023945032040484) (lf 13355835527)) (node (lf 3154468879) (lf 131951865233436) (lf 3154468879) (lf 3154468879)) (node (lf 15906611405) (lf 123158187999296) (lf 15906611405) (lf 15906611405)) (node (lf 1080992019110461640) (lf 1044953871208480856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722761) (lf 3342721) (lf 1071986461069115472) (lf 9597722761)) (node (lf 6936804533563976614036) (lf 9372080983420424912926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 131956428636256) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946257) (lf 7969885227341442498568) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056275651919880) (lf 1144014371850010678) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466523) (lf 7896071250339426730030) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130485979371716622) (lf 2056415) (lf 2056415)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674953) (lf 131953475846196) (lf 15369674953) (lf 15369674953)) (node (lf 106994141370981130044981282) (lf 972867689868099620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 6789140491931134230550) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 9076689879462610255894) (lf 1106053)) (node (lf 11208532105) (lf 9297969746852769595420) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497927) (lf 1080963973643878454) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3473755) (lf 8707755016679445807160) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 8264952079822667284510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 131954818023496) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630434348) (lf 1130537662861443182) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 747682759421771784) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124990184) (lf 9076861008551869251592) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14832345229) (lf 963882476215304259) (lf 14832345229) (lf 14832345229)) (node (lf 12953559197) (lf 8855401021365870575662) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 747682760227078164) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 1098956382189256718) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 11745468587) (lf 900805692616146972) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 8265042170506912530496) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3342697) (lf 9003083065844430651448) (lf 95118293049483)) (node (lf 16308953267) (lf 9298023791147809767454) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1080980466318344270) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 7969660047360073564168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838725143) (lf 1144008871808360492) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 8855392013067104190508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130537656016338952) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798452) (lf 6789149493632830849036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 15100797085) (lf 14227767363) (lf 15100797085) (lf 15100797085)) (node (lf 8523341879) (lf 7896071253637961613364) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1130538756333289492) (lf 8523604055) (lf 8523604055)) (node (lf 8523849793) (lf 8560027921910960783380) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1543626759) (lf 3244349) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 130303739125901) (lf 7896161312436369653788) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 7896161332227578953792) (lf 15772246155) (lf 15772246155)) (node (lf 1621357445551800420) (lf 118757658394704) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9076861042636729712710) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 8265105202209998159902) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832836821) (lf 123159530176596) (lf 14832836821) (lf 14832836821)) (node (lf 140203907735783) (lf 7305658325498614562824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 761939) (lf 972862741059141644) (lf 761939) (lf 761939)) (node (lf 65428660084791) (lf 8707908114877520871436) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 1080962874132250676) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 1071941933532561430) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 1044916484390387732) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 891803991053746214) (lf 7305658333200028598407)) (node (lf 4228243471) (lf 139648446742556) (lf 4228243471) (lf 4228243471)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 109412288176133265261412394) (lf 1071975468972752984) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9530605704) (lf 864776894858919964) (lf 8707908156658962727000) (lf 9530605704)) (node (lf 9002857884217955877012) (lf 783720898397323308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 139653010145376) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211049) (lf 9076689871766028861448) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269787) (lf 12885426211) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 9371810776238875213870) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130504671069667342) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 9076536752677232869390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724199943) (lf 9297933718055750565916) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295867525) (lf 864791189248278582) (lf 14295867525) (lf 14295867525)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8560027923010472411158) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1071939182068891670) (lf 1138823)) (node (lf 15637733513) (lf 7896026204447548293148) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575462789254) (lf 8265105215404137693238) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 1130538757541249062) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888523) (lf 3408225) (lf 1044936275599687736) (lf 24740957888523)) (node (lf 7583834157) (lf 7379517371482252951582) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078771788) (lf 1008918473160114252) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057873069) (lf 5460866824533992112136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 9371810775139363586092) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1130512367248523272) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 666609716033650700) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 1135019264605519939) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 131953073193006) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 891797948303196180) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 8707908115977032499214) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122437) (lf 3359031) (lf 8560036937906308562980) (lf 1122437)) (node (lf 15772016811) (lf 9298059818845317169180) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7896125303430559924288) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 972886381565771846) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3342701) (lf 1071965570347958342) (lf 11611119757)) (node (lf 29140480991253) (lf 109961766567966) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610195) (lf 14362001486) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855504637150434525356) (lf 6124994647185017716744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 95668451000366) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 8855401020266358947884) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 1130481581190922252) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 891789697402585100) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1581213) (lf 14362001475) (lf 1581213) (lf 1581213)) (node (lf 12953575607) (lf 9298023803242437673012) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1130504671606538262) (lf 8523603999) (lf 8523603999)) (node (lf 8389533793) (lf 7305739396888977145876) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 1071946878650286116) (lf 4764917767)) (node (lf 846771849111306380) (lf 9298113862040845713436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 9298113881832055013440) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621357445551784008) (lf 129752774836304) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10671480971) (lf 3416479) (lf 1062968266563715152) (lf 10671480971)) (node (lf 103916265447573) (lf 9371909846634584522782) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368533) (lf 139652204838996) (lf 14564368533) (lf 14564368533)) (node (lf 140203773452463) (lf 7305739390291907379208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 1144013272338382900) (lf 3825393673) (lf 3825393673)) (node (lf 1548459) (lf 7379517380278345973806) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1130533258238197772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 666610815545278478) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88255274414894044026257412) (lf 7379409283991684235292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559225) (lf 116560312827956) (lf 12953559225) (lf 12953559225)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 1107966880113098772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3375445) (lf 1062940778772955174) (lf 1122439)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 9372081002112122585152) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 954848888547205148) (lf 8781713147352444665944) (lf 12013707411)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 9372081028500401651824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 1098953083654373384) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302683) (lf 1144019866924638272) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 7896125293534955274286) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 137998239399950) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 828740402130911246) (lf 1040507) (lf 1040507))) (node (node (lf 10847144912192639614982) (lf 783712102304301084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125358554284164) (lf 105565330604086) (lf 125358554284164) (lf 125358554284164)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9076545764274534137878) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 8781623039076013375510) (lf 1335435)) (node (lf 15637880969) (lf 864776895597117468) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 9371909859828724056118) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876133) (lf 138001057972280) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 8560262128882793775160) (lf 9887652997285959254020)) (node (lf 167133284139052) (lf 8855256897381701435422) (lf 167133284139052) (lf 167133284139052)) (node (lf 5839167571) (lf 117661435084876) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 630578719991365640) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 810733704834072708) (lf 94568939372588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 918828887218683948) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1130522262853320712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 675616915288408076) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 131948912164931) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808193998979228) (lf 819754093462863924) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353181) (lf 972858891627593748) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 6789077440436839301140) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 7969822192339821985828) (lf 11074183301)) (node (lf 3020251173) (lf 112160655638556) (lf 3020251173) (lf 3020251173)) (node (lf 14564270217) (lf 9298077853035035983936) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 3195253) (lf 8707836089169320017990) (lf 112710479093893)) (node (lf 64325524299797) (lf 112160789856286) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 16107044942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574767) (lf 7969669054559328321544) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 11677491246) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 9298167914032467279916) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 738675560435449868) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 9002902897670079692812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 123158188507292) (lf 15033172035) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 9298059832039456702516) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 137998776270870) (lf 17114587351) (lf 17114587351)) (node (lf 1729451534465237056) (lf 9002839851673342902292) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 8707836070477622345764) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 9298122869240100470812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 117660629778496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789388489) (lf 134150821412944) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3383707) (lf 1062977062656868432) (lf 11745353871)) (node (lf 134702591025301) (lf 9298239963929923944478) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 9372026971011221946454) (lf 16443416725) (lf 16443416725)) (node (lf 1144046262788341934) (lf 8707691939896383438856) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972860937) (lf 963870381587324982) (lf 5972860937) (lf 5972860937)) (node (lf 1564843) (lf 100067235512366) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 6789140487533087719438) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148056197) (lf 86871887822876) (lf 12148056197) (lf 12148056197)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 827427) (lf 90165322481691) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490004101) (lf 3359063) (lf 8560262118987189125158) (lf 13490004101)) (node (lf 131404458746023) (lf 8855211861385427648542) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 13422411848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 9076897090125446414440) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 7896017206044386557996) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 698134917183275016) (lf 119311441748167) (lf 119311441748167)) (node (lf 925805) (lf 8781623031379431981064) (lf 925805) (lf 925805))) (node (node (lf 33537050976269) (lf 963880277192015907) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074909) (lf 1080959575597367342) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 1062934733740933134) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 891790796914212878) (lf 2056427) (lf 2056427))) (node (node (lf 12282290311) (lf 9297942725255005323292) (lf 12282290311) (lf 12282290311)) (node (lf 56630687948871) (lf 8265042165009354391606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560117995003019984918) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x392949c3170c6a01340389293130e057c7d680f522b2065c0d18f6301de493c01c808300454a4e31c8635009a1994948927100e94a4631a81c307b61f6c3f087df11a2214444988a110ba207c20481f509c6098c948876e834f411431a81c320a2013482d928710b6215444988cf103e1f640fb807505e60c040af802524ba3fac7d6818b01ea45648e7814b034e133428e52918bee1c5c36d85e70cd6415a947c215251b4144945c16320794a260c58039239d4a1e1ed863109ca102292fd25f10414a16007861b09aa0fda941c18b001e0064940c4d7024149fe007801909b20b7c092527d9126207a93dc63f0ee649e62fb86e08a0f141c2818574a4ef49cc3295275912622b2939d1db11490026034903300d6411431a80631ec6000c0008007001209ac92781f5032e2084428885d0812138c2728149062e416a938c0291f5a03d421e90510006058c81e8215062e40cc0a281970346493c7b1526f84da07d2936cf6324d7068c0a44525886a4792291c5230ac61492934c06d22bd499e2538520a4cb1c6c30d85fca4c7186c26a91e6a4c30c04929525f90a222bc327525d8056009c793525b8c6213c4204521380720074044921306e149660d3922ca32318943a987ab0f5e19548c8833ca4af224c3ef432f8c8a018420b432d865a0d741975255809e021400652538386490a928c1c305f207dc8fad1f50ca9493e0e1826b03ea033c926c81b2497231c3f652498a16105a923c013001e0512922c00f028d490e314805503ed4906033841485e3077c08e82ed85e20d54176523f8a1210420a6c55f0ab20f0c3d24149829a00640a4523d81ea047a3a4c72d14a91d163a485ed0e8948ee3138652a473187c0f55237864a0c5c1115235899a15d2919c71b0e8548c61e083c5041548be1df8326a45b03d40a3522ba12e426c3729098a45312c42ba424990a222ba0e9c1c1005e09240e9522781ea0492912c6710d71488e07a8087004548862b383708edb1db42f98770a43f072490ec6470415486e2c6858f07f121361a88853109920ee466883aa43312a43925217914e485646888bea4270b3408f5211839608c401151ef809a47ba907c2f903ed483631a920b87b6101a460c3db00b21022409c81311762302904c2a706e1481e0208120a40b072432185fca4071b7c3ec520181fa140c25951ff898e479a8fec075101f203c46887daa3f722a48fcc8c7105147de32881f523eb1b7c45251f3919e20928f8d1db10e547be1ed840723db01d442a88cf0fb147ae216841f1a2d47a6117828490f7233443d51e7887e479601b83f6a3c717f43be87210ae9478621e8666a3bf0f6c20151dd901a476e4678854a3b307040e951d7850a1b6a38ec77d0e3947563f28810a3a71b6c11783708e3b1c742ba51d18e7a1e428e7c0f502414736224857b08b51e9e2e183c90f4d472e3bd85bf0eca1e928e4c7a3062a0a328e3c173075a04b40cf51c582e60ec406681a0a3871ce439985fc8f271dec1de85bb0f4a18fc1c885910f26470633891bc99e316ec675c77b077a1e9a674c4f718d71f444024c698f5633ba632cce918d631943d58c6899d333c467587af19d133c63d987b919e146fe2cd8792a37b1de43c887930e3618542fe41238246004c09451bb80820fca8dcc00d0f971f2c3e451b78cee11428dac06b23691fce46687f2a36b146c3228418a3670f1c3d451b18c220fc28d7c6ef235b188c32a51ab8c0a074a8d4c3c30f45469e26c8546a34b132c26d8574a3471d5c2ed8652a3430abc1b8519f8b2a11b28cec2a70651466e0208124a333142c20c5197803a051a8cac397073607aa8b8c17522e1464e07a814a8f531dec3d451919156463e45d8840a31b071c0218022a317129c2ba5189886645da8c3c61708ce0fe28c2c22f04ad22e646788b89b03360c6c08574a30745f445351818c3e010c1fa517f8c8210628bec8d1101d45ee38d876ea2f30ad41a351778c7610528bac0f706e145ce07a803f05ca0492049c17b012545c62ba835b032945be3208649050d45b62d585b5165145ae00e814ea2af0ee41ec4801a2ae20028b4c47d22cf1f4c40351658ef61e9a8b1c6710db145863bd820b0c86191c3d4515f8c9210528aec1c90415456e07d8144a2b303d40a2515791be22528aac1190226008a8a9c22f051545463248418a29f0724324820a8fcb231c3f2486991be21a245ac8c71169453638d8740a29716448a4c397228f1de43c95145912a21fe46f887e91071fdc44b47d38fa621ba3e8c7d11105450e1c6912ca28320cc46687f88f471dec3d1513f845e0a1a89ec6390ccd44ee2f4876aa27317cc2fb86d8a26f17a42f586d891b31f5446c51358cfe44b2899c63f0ed544c61988365051d44be0e581cd06e144b6117825ca25703141475129889a15d2893c357050d1fde46b87f6a24b0764891c39304ad20c646b8830a243127c27b511f80d6105288ec2a7223708bc1c98370a23305c42c581848faf1f5c43f84f6a22f186c1fb489f901a1b7e46788168dbb1b742f886de8f8f1f1c44f85e6904722f4411511581ea008a889c4a709c1235646b88d4a223237c4004809913a202246ec8df11b9443e1c98258a21b169c2d58ac68fab1f543fe510b82e616ac1d3819ea213441c6538485197d441e24684931931441633e836b0ae9) (ReplayFast.packedGroup 6 0x1da295bc2150f7f01dc81e90451d8e1efc95b52d189ce4b423dfd03d008a003c94f8069206605747d68635038619b403a87bf0fbe416c449850d103e135c94891cf0a8e0bcc0d78148a53f4a7c7f552e38c1a19c438586b6a5c318b423c920aa5bf17dc36d52d187b618d496892cb85ee4a420d3c1a71d8e414c96592dd8c7610ec20a52dba49a034a962c757258a2082955c05925554b661c68256a597069c7639053043e4b2a96bc4e302914b561239054a597411410b92cb20654b4693e8408a59740f49688feb01da4b2c79352d389ae1522968c63500b20f6c17b9291104203b407588511e4e3d8c42e8085249e04bc20452cf81a6492c42c52cd8bd61b6a965d2c90c6a01640e183db04d602140fa924f103220840cb88d110a21f2442e840909c648b40a38fad01e200b400652c981d63d8a963c1f5053a47ce8f98816a5770d5c14252b985ee07da8f0c03d23c14ace286831702910b3616b82cd06e14aae943927d241f070c90752a189c61db2924c63b2491134e2e984d30a99492621b9248a52717d4011528f87b60c0492d929124fb49f442d52718c1a00f421991e188d60fd2473c4691087118c2ba46698c2219a2287c50f0ae90bfe2e8854a834f414c0d382fe8f7f012c17c81f7102e233c3ec92bb00e91cae02692868bbf1c7c1b841a78bae4a4c0d392a120a2177c395903300964aaa395d2b9034e4a8495b45dd86360c841b841a78bbe175c822804d0bba18f431b86392066415c0d3866d00ea1f7c449881f24dd177682285dd0e56069c94790328e570134949866d00ea1efc39590328f7f416c026866d00ea1f844288215207a07243ef88931056232c2eb91ef252617fc2ed91e10e164ad482b82630d8e082c17987548e9f068c91645dda08a4a4c2ee9051251e40cc02685ff0bae1cac03a8159004a49747f5846b24e20fd2395c5df0bae1f7c449881f03ea098c13690570e161b0a2eec04d252617fc2ef85dd0bae19b48f780750fc21f7c428889310ba239c40f884310561024271872b206607d43a791e08e574ae40e485ff256641648f086e30e160f4c95a905704c61b1c10587bf05e61cac19e52b38e364acc3b75293a312415430390590bfe378482292930be618f431c9033034e10f426a84ef07ee46c43a087471f5a00f42cd8397032a28d40858c82a527013482a860720b217742eb92c720a24ab43f0885110ba4a1c82d871b25254ab603a816302b2057c012925d207a3fac7d6818b05be48f2949c5dd0bae1f843ef88511126217440f84092526138c27392ad20654b1e026866d087a135403a87e110a2217420484e30a914b1642888ca9143234445085e6a587137c16f8746a583056482852b189ae184427742ffa0a6462417f52aba5561f7c449881f03ea1d3c131863b04da1b0c82b520f8c66483a94cc6710d6d19a6219866685ff0bfc82992990cd240ca3a7c70b04da415a361c6710db519a68228635009a1834334802524ba19b482881a708d60fd40ac92711fd519a631a81c3009a0f6c03a91ef0fb61f843ef88d110a2224c450885d103e102494881f504c64ac482d874f0bce19a43619057257f1c2c95ec6370db54ac631a81c303ea098c1ed92b0a57719b495b5299a0a64a6495cc21520794a6694c92b782c6414294cd0530c7a072417f9045009a183433680750fbe224c415929905e6082c13191e1256b1b8c4245299a08a013433680750fc2214442e83db25324acc21e8c00a5670c940ab8feaa56318e494985f70e2e179c3619057255f1c2c36d52ad8ede0c947f542ffa0a6462417f52ab8c7637946f0807502b2057c012925d1fd63eb4219861107ee0fd420b84a709ba118c954c5170ae94a9e3fb8802a54b08dc1b852a3838618cc18081f6a54318ec21b8414a51b1c5c38c90590c1e1d1a17fd05520a6411417f928c89df01042775291838618d40fb42ff809a19b403a87e110a221741ed82ff20664a4494cd05b0c62496c2048feb09c6085481e815d1f5a48b426b81b30a8d4a4617f9033009a19b403a87df112620ac9488feb25320c5494fc15720794a762ab888b2537235c44b85cea53318f40e4820b042a098c437903ca52318f40e48215064a40f4105826310df1bfc424c3d305390bfe026866d00ea1f7c449881f0fc2214442e83db038618d417f905b24b607dc7f582f3109119b601280290cd9212682d863503860f6c6f287db0fc21f7c46888511126228442e881f081207dc0fa84e30e9e098c0a485e70cd219ac82b86370dc20f242e187a485ff18d40e1804d25323fac3b887df05fe224c179881f03ed1dc603a8151004a19b67d684d70c2213be21e83f685ff18e431a81c307b6378c6ef87db0fc21f7c94888d110a2224c37188a1117e2174473881f241a102494981f703ea138c27787170e360bf417f826b04ca09b43b885e720b21e5c336847f10de1e0c45e872f0f7e21241ba8350a53318d40e1804d07b6143494c83170292052c07880f51f5a00a403a91ef0fb61f7c46888930f92207c00681f50192068c7b152998c6a070c026903d25320bcc0fb8817119e1f6403a815d004a49747d6818b09ae473a94cd03d0a1a05740a580f51f594a5e13581f4a5270f6c0e1863503ee102417984e30edd4a368289055251a4a4c0ac8feaa5274114828928f20664a4c0d3529584c6)) (q (ReplayFast.packedGroup 6 0x1f6446787e9019e020c981c04100454ab6004842f07b6189c026840910b6215444988cf115a1f648cc92ad20b14bfe0c5811ea5a7002476381290c9a4a2c11292d302be3eb2969c1591fd601a41899192a587139c204528b9d8e4a2c094526f838649ba960c06b08254a7e3149296a537019c20c412982524142941d29b10f149fe3828654a4eb1c6c30d92c2a333180c91d44d38e0a00220c9c6730ae904a6004864d044a04a47f580690326082e324919883270024326822902523fac112806903923b1c6f28de1208a0f6c3138427009a134c10584e30a7e102442a88cf0fb249d47d680f50082473c011807524ba064c04585068417134c0268009084e0c4c03481c91bca37840a58149003a004c07a80fb032e3eb493a87e10fb206940d18851119e3d8c42e87e925c2415c321820b04c609e40678371010a0f5c7938347031a446c06181b30a2b0f842a344d3809a0024213862707b60c4c03481c920a6138c2048855119e1f6493a8fad01ea01346f28de109a6141c28a802524ba022c0115275809a00242139151805201d2829c54b0fdb06cc0a4412980121934112812900da192421884148fbf224c3ef80748a0b01b48a842ff8f3233d2094cec702a23eb4024812b001219341148225208a0f6c313842705fe135c02087ed09c615042048855119e1f64282807524ba062c0948121068a03e40df85c10a4d141602084d703923784323850500ea4974941818b02520d140df80e9246206a23f6c0090c4e0f6c2a385d30ba21c143f6905b24b6216c93a86548fdb00243268de51bc2191c18a876f22f617b4390905907f215d423090550e2a1e34277c78319e50bfe0049045084e189c1ed92d309c6102442d8893115a13bc012925d09ae46ec1fb846b0bfe0bfc82a44ef8012411431383db084e13ba28ac0090c4e0f6c21392d309df138c8f6840884931f841248650899f09243f042ff8df61942004d05305fe18ec004841b099e4bcc76344cfa0a60bfc31d800908361fb427784cf06024a7c82d450f8a2a143a924c7df0536224c415511f80d64922277d05305fe18ec004841b09de41440ac87eda23e3faa277c4cf0386012c960905b0c6607dc41088511196002420d905305fe18ec27787ed00d63fac0a88fad24fe416438c92ff0ead4b06004841b20a60bfc31d93011fd64a7e94f92c0a60301ac28d8416a5ff138c208529fa0a60bfc31d929f0011133e82982ff0c76002420d84cf20654bf62ca84e089df0bfc829863b0012106c27792f380c21052976c41b08294a7e20d923e89df13bc11047ed85fe002420d917720a513be82982ff0c76002420d84cf80da105217fc2ff1d8e13bc10f905285ff133c022800f208a002420d90531bca378421290510c224ac41fa83f71f5a1654263929f0c4218f431b903320ae070c136815103ea3fac40d8063118e3d8c3f6847901a60214793846305fd4a7e8228009084a4144267800f20a6184420d83f7098e0fd42ca92b11f5a01146f28de10cce1b8c94f8215206618d40a88feb00c63d8c1359297102e233c412829b05fe118c23092d5a5aa3c9a974c8d111654a7e26792ed00d24a7a267d0450012414c27784cf20a2109410f8ec6a51b233c3f444cfa0a6087c26747598f061a42267cec720a600249588fad0eb218f481981511fd6188402681c30c6e415c13681f51036231c3f6861108364ba401e8f27099e065c0d18f630a07021406744cf8012106c76390530c221d6431e90330c6e415c9588fad0c72416c0a88feb25d2004c310804d038609b40fa882110a2232c2f88de51bc2491c0a382f309c6140c2678341251a1d5a267c011099e0fbc22882fea5d337946f083f507ee165426382ff08c2415437492f28eb33b1c97490530012106c30882152066199c371804d25e600f4793875901dd4bee22980a08eb300540098011206618d437181a3248e4acc0a382f30622416c27192911042205c42888cf1196209407282630536091c82a870b20ae0a1c11b87990bfa1c5c3ac52f38c6a01346f28de107ea0fdc2ca84c705fe118c2308f2720aa091c9798f6304d64a5c97cd1f305354bce0d192f3102e233c412808f25ef039497ac26305350bfe28382ff0ae94bce31a81c3252207d41798263028a4bc600e80e4a5d3414c9588fad02a23faa963c1c3258d13be2779044a56b13542a444efa0a6184427748c390421cc442888c28ee3068c0a344ef89de4bb47639033207a18d402c81c30012106c82987711ec609ac0fa88171036233c46388250fda4ad4333863720ae11e4069808525d14bbe12392e88ee313bc3b892ed80e20882422c817119e209442444ef908a13bc82848458012414c21282171d8d1efe01e80ee89df414c30884ee8ee303ac76344efa0a640f410b8ec702ba3eb426b84ee834f237c42283508013414c0d3800900ce3d8c0308ec700d63fac0369033008a4b0421b863b0ee21f7c449881f252e18cc91f905a8cd318ec3344009834e414c3df821f00114ba60768f26a56f17fc26b91e68013414c0d39045256e40cc31a8ec70f7e0024974466d87260bba004c0631ec6011494b8817119e1f6403a866d0012414294bc1c3252d4bae0988408a5d33b1c7f5815920a219b495b904520660114973c0750c6a0f6c3f087df10a2224c42e881f081204c494852e58e36) (q (ReplayFast.packedGroup 6 0x21443f047cd91261f3242dc89310b5219645e886490672334419482d91ae20b23e2c8d70f89218646b8860908f237c423483791be20da444c8bb11910e26463838890eb231c43a42a591a20a923f1c8d10fc50036467800c8cdf22c433745e79146179a2abc8910aad213e44685569097223c2ab48479112155a416c88b0aad0e26427838886a3212c1a847c5908e0d42152c82d054900363e2800c8f9b1f3400647cf8f9e0032457c63500b211cc90548ab8c82104244ec05325c1215602c92908e5710943954841839248c2414c1c7247120863be921883a718240e9481780b248323fec779237d1fa62da91c48f97071c8ca40ff82f203fa392c77d0e4908ee0e5823a8f431dec3d047a58ef61e920cac175032907ae0e381ea8cfb1dfc33e47918ef21e423c7c7790f1d1e363bc878c8567073415941a982ee06a23cac7790f291f2632293008f830f0c8e547a78ef61e9a3c2c06d229d176e02980591eb900261b2835f065100160049045000a014c2ed44038c4e0f6c93b84028a4b129c28e40098252002421a878484c319242924009825210d4819812904c2017420984150a22145c2f4864120ae00242edd2ad1ec5149602e8414801304a40048629038637846f2805104e607d440b88cf104a00dc29283f50b2a15d423184610dde4b5414d432381ae008a130c1290bb6017c7f5826100ae4114324841502523fac1308057086a4112130c7c10252176c02f800506461924976425b84b60d5c13047c18fd2176a3a4c4350829176e7f58129001240cc0e1862900aa0014030874920a21f2c921882110a222bc46587c90f82176a3e4c7c900091f2e0948055000a0184180905b0c8a10543e4c4350251176e20a80090c8a190482d90570dde1d5c2ed864e8e9304a402a8005001218a40fb905b0602494c4108851115e04a498880090c9e1bbc3a490568f8304a427184e9065e416a3c2c64925e604a2191c32320a240f40ad8fea864704a40028009262207dc82d86250e92415c19191f720651d2621c85e580c2140e3208414864710e4030915e83ef10e4284832e820b19c435940f38646001e0d28144800b0024822800720a2108c3138105000e4144002800901e63fac82284230386189c1ed926c820b233c452927e81e70024822800720a2108c002815502b607dc9478fad207a180c82d927520b1001e2f280071f59029630b91e0800f140c20d81290012411401b80f3000a498c82c80a52622070c31383db01da03ac7938f63005a0214135924f03ea065c40c92b311a2416c3e48719001a041400340f3800a00240e190450c4e0f6c0948feb01e603ac0768f631e4e09ac01681f524aa1f2c40c45e5800a002409490450a0600dc20d93110386189c32684d707ee17a42f5861720aa1bec32788a5119e205c0fa826304da415c38a86da8a0704a49888005038600248228627258648ea0fbc1c30c4e0f6c91d88a5119e205c42a92eb03ed101e1df911c814b00140f680090c9a088a003c02d0fc622fc39884b502164bec1f94005880e106c094903300124114109903d0c4e108c82880051f5a03ac7b180ed1e4e0214016926320b20af4176931107b6253c38283d30c9e2ed445381b711a228343e48103001900160948037262200246f18ddf0202135c1fb83f30c2e114c82a86fb0c9e229c45488d1118e03b407588b30fc620b44148f271ec64bbc042824704de099c052829f01461a44346858b06f20cec19c8007000a17940c282a509a71ff41a8889d1095101e81985030fd23eb4822903d080e41440ad8feb01ea4c1c42d8893115a4c240044407a07a3eb495b812900be0024822862707b637946f08de31bbe48ec45288a91156233c46388bb10aa23944208409080e138c2d6930520b6191c26991911fd613ac098812f261a17142e885d307a61f0c19e87c107021e5c3b4871b0e4241642ba8785088e155c44488df0fea061426b872d0e9206bc566530d89ae151a982c009208a189c1ed92b72476229446788550812138c45588bb108204a4019805f24b63fac07a814b05e60f4c19e82b509ae04928c8c0f52609140e09490330426140a3f4c2130251140e0949045001240f40a981611fd64144988919123460c942868263029248ec0cb81a3114a3d8c46780ed0fd2140c7935191a07a416c0b0905126220024822862707b604a491d930d114a22a42e288cf118e215447283d30e0a10243e187c123220af4987531182520024301930fa4c64162986c009208a189c1ed81292476229446788550812138c21f854aa617214441053098c4e49fa983c12900be0024211862707b6102494384e320b64c16192814aa5df002437d812925de0a6a969c44d08d94b261858370a56f4adc09452c3914a233c40b81f504d64b228fbc1c304da1bbc8fb526d902e21540fb81f508120bcc13584e324d94ae69398650a55b03ac094418d831a030a375c6eb0c9d48fe322923e90f3235c43c528b87b64b0a92ec647062a45ea259c0fd096548d626e9234a43b070c0fb5213838618a495c51a380d20724192921c9d8f18a40e181f71042214445788cb234504a69458ec702524b4c27192ad208a0024217864d1bca378411281c900da05647f58313229e098c0af8fad01ea45640cb81a503463d8c023930500ea009492e80230316484c16b923ca60b) (ReplayFast.packedGroup 6 0x233c042826b109207d424584730dbe41244528f689bbf18a431a904891e340c420f903691af418c20f904c919f3cac20f8f24909309ac6ef40d3800a212406988f11eca416c20e8f609093017c468821711ad034e00280d3220a087c46b40d3800a034446790332072013c0769057010a034c20e8473206a09ac96d888c81a70214027903105ee09ac0f8881b249647e4069848b1091233e03088cf1f5946ae02983731fc946662ff83f49fdf3fbc3138707241646569398656a3233f9402883731fd12dee5bd813516b1463e2b185d4a2c318e4972514f855a03fa898c8a50caf195c2eb8654a23b137c88b510580c2104a832cc85026a300282dc061119d415e792841d1e51414e2e181a8a07b16ec2ea5039a076107481f50339fda10747f44f11889a024a6eecddb1bba15d2763cfef083e3fa2459c3bf22611f3e1b283308bb71f3440f40d1806e034206ac053115e2164925826b01a9034602e800501a2104c2ed8217043e40bc7af903b0c6a014413584731e21176e02e841301a2001445980ed0bb6084c7af904120761c1c23990568bb71f3c81984731ece3d7438386270bb63d942a581b302920bcc8fa88548bb73d747b385db0446173464481b302920bcc18b8f6f09ca3b1a819d0491ec23fae818894f0c5247d46f64faf8116118c8db48b380ba104c068800511ae2fec616821301da22cc2458473209240c46f686290dbe4ad4452904d1ed3180c3274f1183ea206c92580d30fd702140768f228f9f1f3c3f590591ecd1fae2ed87eb06e6415c81b48b397f61f3c20f85db206e22cc7954ded80a24a7a472c62903e91fae4a78707206e18d43f588e51bd130c643a8498882f190420b4c2da082107c81d4bfb9ece107c7b04b0d8c4e1c1c90591f1093123c67b284291ecd1fae028826b03ea493406a40d180ba001420980d10fd6085c07688f117f630b42398de10e120f4c6f68f1118621c2c12d8f69048e2c32616c3d3185a37b60de854a9bd3205c63dd27d10a92fee7b0903100a209ac3848bfa91e30174076821708260ccc63d88f1091211cc1fe926325620f4c7b682ed1eaa0af45ed81bd175d23c695888f099e31c2467848f180ba104c10b80ed18f6176c1998de91eaa498c4788f6c9bd3085c19987090a9606f46788fa924c60f4c1769039057a2eaa678c63504d631f61e992c691e30bb44784c7b9ec240c43e7805104d6122c5fdc54b036605241e982f312ff0a748f981f08fd70014068805d082603b410b897f0fd62fec2398f651eba05847b180f5245a052c0d582f3247a215415a881d231e0f4c19e4bfb98f613b4298816118fa3d8c0d9922c8fd7104c3f5497f800a1fac20e85db1eca3ca481a8473116709ac04286351bbd1fae7b090311e4a014413580851bd203d4916814b032e0bcc067924d03e11f3e7b08f25010a40c413580510fd6034c07a924b0296206c17981f081a301744598cf111662fec02e841312fe22cc3e780ed066603442398f5524c60bb47b682bd1779034606885d30a951f3e7d5894f0f9e2fee91b90528f9f498c82682bd0f9d22ce4bf805d08260ccc1118bfb1bda48b445981b31f5e11cc7b28f6f09ca32127d7d047191214c46424ded9bd211cc7b281611ea92fee2098c7b17f60c946f6922d036631f4298905d2066411a6f6d03d1bd12fee0a48bfb03620ce46164de9a08e05847d5497f80ba104c19982231bd225fc24584891bda107c2398f669bdb235c1998fab24c60bb482682bd0f9e0c940a481b303622ec419c8ba28f9f41248268603209e189438c87cf0a9137a646b8cf1a45a06cc2a5497f8666017420988d712fe107c7d7926305da23c4831497f80ba104c46b83331f56498c176904d11e30af45e847cf8c9e12d47f544ed8bb63d9481a83738c6a09ac137ccf1102d034682c83db02563d9c6f48ded20ca3cac7d780530c620214016920b10b2217492580d301a2099c1378197028e03c43e781c512fe13b40cf88030f8a0dcc0bf819511e1416638190578c4e195445288a923b621d4905849500a6114c788845720a23da282ac45308ae412c828c61707e94116383870120c140f6819905d02c23eba819c6270e0e195445291db2416477c0298f6509ca3dba3f5cf6120623eac79281c304d60144016808501a61fac925881b03e207d417985e3029603c48dc4feba42e1cc27d6c22311a2235a054c0a900453d8e2ed8f551f523c9e457863504d633c26f2d1390ed1378e31b91629bc311cc2388f6a9bbf034c92681f491af235c823841f20b933c642e930b03e9253e383904891cb065c179814891bf3ebc20f8faa91af10a420e904891a3192420b48cf8c76105a466c051249d232e314925091930f0c8e448c78c5247da45fc05925a122f60e4916091771dfc88248b380d24642458c4232331228e023929e9127012c94b489180b24a3a447c3db24b5223602c92ca911707048d548538ef247423c9c79319e1214624291cc830b05c40c2419b82e6066a0d0c17303411e263ba878883af07040eb41d1838207420eac1c103a9061e0b88186831305c40c4418182e206020c1c1710305067e0b9819e833b05cc0ce41f1838607c2204c3db081107d60e181f483e7070c0f9479b8eee1e6a202c3db0809102e1ed840a9017214c40547ff90a61ffa3e7c8510f9d1f9e42887e68fc3)))) (q (q (ReplayFast.packedGroup 6 0x4716153832aa37f068c81651ab80ea480c0fa51998c5a418e23891eea0730004787815102be40b488f90f89fd710cc1fa4fe980023c3c130c42121d500060768081000242b4109908704c240b402a821f21fa18a410c90671ea600bc120888b101a1b7c94b8f9b00b607d4136910122fa229c7f58503219e43ac467c707083e1942130cf53000242b41308219043e084c83390fd210e18141208629232220448be91f9114e43ac38386510536106c20f826d219e440428588aa88874ae490540e780a2233a000c2610002421c07390fd088640e431a8fe8a073418c81c5191805e09048ec506384c24644833860b20c54646073821d21f940e607390fd0002421c8c8902d080a20648be9038a323039c87e8001210e098488f90cf00b203ac7cd9297103245f407390fd2073098493192b122063f8c10e82bd20ce00c40ea440580aa0bdc90e40e78002421c130862901ce433c030843920723fac32788a50dbe101402a902d22bf142c8824feb84c2180c83144058c5207d41368fea81cf039c20251318dbe2294382864e880b098493191030c0600048438629080a194a000c261087e0984107906700020aec831d2632205416643d884e8003085c87e820f20ce181402f8000a0af1bbc88040018002457c8674001a0ce085c87e800101cf107c87540018c4e48ec45388a522fa476c0ea8001005e482c7a980e71f3611cc875504d853647ec32b50498ab21482820c5e9082940d61c9912c84c3098483390f9043a43f481a842921d540d681a806101020984833821d21fa40e410790870cae101645286df1bda101281ac26120ce43e4867903521fa108c1079087080a1514875503584c20874833440581d63e6a201d17d114e1942130c0eb21d641248168f9b21f2101413090cf083a11cc2a29087042e14c487e86050805098687c805d086a14ec130908701a64102130c43504c1101602e840500a2014c84390cf0c921d22202c05d209a101423984751fd6433a202d04d00ba43e420290fd22ee433c20e85452069101687c84290e0e101424c5055915a195a826c41b086a110486790fd161b11cc58650499f3643ac87c815b215a087c10990fd210e10a4069504580b218d49375041a2ee43f281dc05104d618a496350398dde3faa81bc4e7083a102281ac217210d40ce38390eaa0630d7c12e4fef80c24b727f5c50322013fa6867806122ed0ade3ed87d922fa1b7c0ea91d903ea48741be82b7045a0eac3e28839060909be31a805904da11c41374c2d8c4e107c905885923b621d44528c2c9fcb0a047d6c64322b90c8e07a832324593eae1e0832a9f53015c9454f6f832e06fa7b6c7090929093e12786751e4d3dae1db83d89ed320b444b4f6780a6227413892ce9ecb0a9c1734f63855e20827b0c2370bf93d7e189814886e70dcc90546c984e21b227aec4df07f13d562f886b29e5719e4793c0890475379631f8de49d8f14c466d4ddf832e30c62e281be8b7b16f42ea4bfb8b1e17524bfc3c306e1253e2c8878c91bf185c1fc48b180aa484a3f5c8470fe900ce04080328a8b014479340d39bda1c1c36f913081a3062c091404f8ce24992019c00501a2034c02780331eb2017c4688f6100ae085c1098f671ebe189c3838657114a22a48ed88750812139c7b2803702a63d5426b854507e61714229849a8067013c10b803286e747c424a4033800a0344069804f06e6017c4688213006611cc03d80ed0fd6152c0d98c85025e2ada3f5c7eb20b241023f5c15b20b24172276c11501fd105e3018652806741244a7903b082e056c019904701da3c9482a8657115221d424d85c509ae1512202c8751152195a1b9c05f11a23fa402984731fdd013e06980d1009e0dcc82d8f611eba18d47ac8055043e3d7c446881f10b610242738f650a960f4c0978ab7036a30ca1b9c04f01a60344002821f080a11cc8d58373205e054c0ad8f63256213b21b9c05306e5101610f905b1fd240c44bf903a809f013c7ae80d11eb2034c7b391051ec218a402a807b080a3d942a581b3156e04b4097921d24fa1022202c4e702aa10247aa91db223a22944588f6c81ab135c1fb404fa20a034c0688005009e11cc7f59048809f1fac027807b01da237c5fd840510b2476c43a88a501aa40dc3138707185b12543288453233103566f4812d01a92fee02784e709da2fec81b86270e0e482c2a588590b8a30c25fdcde9026a035246fd04920623c9431488cf810a2122466c08511991fae7f484732321105e81d81531f550cbe381865681a700143f580d31eba017c468821717f5034e06887eb1eb20014069832f25623d5410f81531ebd0cbe5fd8f6700c20cbc20b862924c63dbc7b58f6d06021bb4301925f24a51fae3f582170fd6017c46880d301a200147638213185a233c23988df0a8a479c0de8617208a1c541e98c4891bf30b426b815311bd233e002894f01da233c61683d302a6237c26b854523ce06f430b825b20961c541238b1299e30d4c19848f1806e235e30883f48fd7235c88280d301a2001410f88f10fd6087c81792b102a63ea23f5c00501a2441446b821f11e2013c678903b08e618d43f5884899e30014068910511ae087c478897f809e0bdc135870907a625fa478cfe91fce3f940298cf091af441400288f11bbe0014069926311ae0344763804f01da) (q (ReplayFast.packedGroup 6 0x433c87e84d90c82028403392ed00023c3c3a78fe3005249f4364474f80023c3c32a90cf0e9e3d4c01390fd09b21904050806725da4a2a3a7d03320ce00fc26c80a100ce3e6c0e380011e1e021c01180f5205a10c49484655a1fa00047878627084e19540128029004e3f8c7a9923121fa189c0008f0f084e195401280291fc6009c7a992dd0812229436f874ea5bb000478790fd084e189c42d88ad246340cc833861f21fa105c9189102a5b746b41b852d580ca3f92968c1a3237f018c978814e8cab000478790fd084e1b2492b88ad21fa000478784270c4e43ac3838654824f0e64093474f89c640cc83380a100023c3c96892d5205a46fc10690ad02ba1d3c7f151bf8142421c42a82f30292464c8df52d580023c3c0ab8131215a21541069086a5a302840328063210e40b40988854a37f46fc7f1524f805647f4939503380023c3c92790cf009a43f481991d0a49f028492790fd09b21904050806725da0004787802b039e49cc1148225102a3f9492b831300ea012481652cf8142019c26c864108320004787816302ae43e4285902ca5970f242e187a4a57303a405052b780ea1f6c8be9191249f03a47a952178b761e9288ec0a109b2106c7cd8fe9219d3e6e033850291730b6c09147df82c642b21b9c7df103d09862fb8746814309841b9908700023c3c7cd8047014243e495890fd223a419c01588b8a23b0dcc84382610082028487c92b121fa135c7cd861f24de03541fb8453219e106c87588af08e6216443a870309290286130911d21fa43ac90b80a0a23b0004787842f014344740508f5304c201040008f0f1f36011c03a815902c600ac81690ad249e419a88ec373210e00047878f9b0fb21b7c88e88a321f944763ec91db04c20dcc8438f9b00023c3c8759217115e433c219917700d6056481640a184c201041b990871f36000478792b721fa18a495c911d2206180c05090f9085e415c267865281434adc87e826100824ae488e91030c060dcc843862900023c3c7cd808509ae0fdc1f9861f08a6419c0508819112502860008f0f004e1f8c8be80a103aa05f415a8122a573106c95c52c38be64b7a95cc373210e00047878f9b256e43f431490570fb21b7c44952b79f360004787802704c20dcc84392b121f24adc8678635084a43ac23991eea56f184413092b109b218dc020843307ee133495b856522ee10440358520a56f0984308804108660fdc26e8feb012a11b281cc2b903a109867f18261207243f2928c61f24a140e61b9908700023c3c0148f9b008e22e66f6881f24ae22e403a426180023c3c0148373210e3e6c0239039219e18d494b881f24ae098403a52b58b9a126a956c81f08361f7a8e6c80f03a90dce1b990fd239a085485651cd80023c3c1b991cd21f94a7e38f82b2a523056487c524b910213ca1b9c373219e00047878f9b008e492a947c03d07e5492e26c864300da4bb40008f0f24964a2e03a927da4ae22b48198656a4971364321806d25da00047878025005600a48338fe30c3e43ac383927d01ab10c406a43739f36492c87c903306e5492e0008f0f1f36011c213924b24ae22b493fc7050cad49f693e90f886e70004787804723a2419c313842724fe114c875847306e549fe0008f0f24de135c8758fe308e600a48f7527da0aa492a93bc5170831492e0008f0f00ea00ac0b1924b20cd49ce3029190a4df187c02183f8a36f022c8db526d82ba3f8a92dc07520ab495c82a51e1a3f20a6a8e8c627084e00ac3028248a35b19e411d51018bee17ac3a344038c0a188c37784032321415e013804700e913668e890fd22021bbc26c9257115a478488091d1235a43f226cd057205a000478784d9008a012c023804d210e3e6c867820b21f2068c0008f0f02be058c7f190ad0626456226cd1e100023c3c26c8f5324ab009c03a5057a3c2000478784d91ea6009c024807524ae22b48f0910123a243f4311865523a2415c87e525180860fda124c24900e947868e890fd000222e478744d9a3a243f40008f0f09b222e621690ea8d93000403a8f0e89b313640008f0f01d23e6c023807501d23e6c88091d121fa188c3ec9257117222b437786510bb2478436451bf80023c3c0a891bea497083485644d9a20243ac26c847501d23e6a26cd1d121fa00940008f0f0056419c0148fe32496440c30184d9219e440431186ed0ca222a443a849508a6460421890f902b2058c81690ad249f062c07a924d85b6047a925c61f2463137c17283f9017607aa26cd10123a243f431180011e1e0fec0269231241647bc42c8025005600a443a90671fc6187c87586ed08861254616860308a6111488184d907f148e626b91ba8887188c3768471088547460008f0f23a2433c130910123a2433c91c908704de43aa91cd10123a2433c31680011e1e0844833802b2471490e020911ca47347bc918c47121d548663059190a42f0004787842b256243e28e8d1d100ce46228fbc6111fd547d6317926ea3a344040008f0f1f36474485691f70dbe47d410a9086a3ef4744856921300023c3c02387d900ea00047878fe9219e40e47f192b123ee43e2909c0011e1e00ac10d9066a41b4ac48fdc16321f147de21590eaa3eb18bc44951e188ea43aa8e8c0011e1e47360b1815d21f24ac47f151cb80d645da831c62d004e418a8e4c44b0cf9) (ReplayFast.packedGroup 6 0x376a53bc457000924660bd8177050203923e3c07101dd031e06382630d061f1c53b891926d300dc67f49198dd2091c14d882722fa074c45dc043006e342a3e3c36b06c2031c14382630d0600949b193550c5618248ec881123f21bfc14d462b808236340bc817702ba05446ec8db104930c4c0a240c78d060d641b5825d26c64d5406386e926d218ac685824923e6375a124d36326d218ac685835906d6097434180c70dd20094124915d117608546ec815d0f8d22ee6858229062636c40a887c780823632124c6210c9218f46ed8deb009a180421382488c5718ac1ac836b04ba1a0c9b180c70cd64d54374860903a6204445a868d08ae47e4576817b02ee03946ba462ba6d20d641b5825d0d064d8c06393550ac215a42b9856f1176009469f8cff0c12476440686df0c56350c362c04b23e918ae33586e91a7e182401291d922fa229c406936b1aa218f410a915d1a8e34fc0e0801506b20d9c02086111a720b9c2fe82b90e2e246457487c70c561b146b0875d16094dae3118651084e10bc6a48d4f0082082c69c81511a754da601b868295db09c414d40c7a6aa031c6f94a77806e34a2063cd59004a074c40887e51ab215cc2b0846d1cb6115c2b985690ac215bc0bd817715da29dc05180c701ca36028f9c26d0c5e012c14d91f303e94d569b493551aa94da612082471bdd4d9e9b3827104d6383a9b3c5730ad215842b78d6b04da36029b2c17b02ee03929b1c17902f646329a7c17902f64d3a341d36502f205ec3418243048e4d768c68d3ea6b705ec0bb80e504c646aa9a7c1c7004524760bc817b123a008a341d36506b20dac12e935d0ae605e42b0817b231a008c2fa891f26ce11b448e93630102106c0ba88eb0bf217d42fd817902f64d3c4918683090e353468c80051c62026c9ad536782f605e401185ef0ae615849b3536586b20dac12e935d0ae605e42b0817b1aaa008c0e385ef1bde090448f936526cf11b41fa536586b20dac12e85730ac24d94236891ca6cb17e42fa85fb02f205ec040934f1246121c72b5363882a4d8621a843304494d7e0408224a6bb05e40bd81c900454d6e02691fca6b345f4453864ea6af05e40bd891500454d561218d3ea6a704bc0ce48538b2e0e5c4295351813a061a9a7c665044a071c01181e30bf94d3634a86a10bf94d2e242857b013a061c45f933aa6931dfc9a3c6770ae94d160e581c905094d0e2bf8fe8a68304e409f8022a67f0804112533d846a0a2a99dc57b26014ce634f86930bf94cde39a873b0bf94cd62f985e90e8d22163e98884a667186c92183f7017f02fc0ca53318ad61594290532f83f20a22996c67308a14cae1ce8790a653127c29684be869f167c1a7532783f20882992c61d03d54c8e2aa84bc851b16fc3d24289851a0d7c14453218cfe451a98fc49f108d4c763699314a6371d2c3d253198c2607aa98bc5bb262b0f1c8b253138b22451a988c4af01fd4c3e1c89146a61b16fc67551038202440a130c61504c21ada985c23f05854c163e288390605062698288d903114c260fc8286a60f187430c8794a60b1a2c2c38788869f0e748a342c5869e08fc16253018892117294cc61525314bee102922ea5e31d743b192ef8d461a5c2fe52138736484a970c0b325c14bb60ec82e6a5d718f433352e18156008a96fc1d904414b7615382eaa59f159423652b9845e039295bc61707ed4a462b5846ca51716443c8526d88921162918c83b1009484e2c890aca41b1b4c1e3828700ca0a2a8fdc63f237945e63ff887ca23b129c28f51158f5a3222881c72705d543e6224847ea19f019401144d98bda1362856c6a7228d421e35490678176097282dd16708fd3fc632284109fd304240c24fe385de0d9412c4f5386be0962787cc8f0a723342767c3b905153ade26485749d1b0df42c0809d021e0622744c0df051522fe43287fa8fbf1914979474f88a215d232ac7f70fe113662fb86b2887707e414242b7856e10ec02c80571d6d10ee15b8ecf00aa3aea15bc049009601347f840a18876416a000c0a100023c3c3a7911d117e0adc95b8f52856f0adc7f18f530fbe182c9219102856f3d4c45f84d901421f7c7cd90cf0e9e19540008f0f1d123a3488e8fe9215a0854843863521f2419c15b8074a0cf419c3ef84d90caa18dc2ff8666a1f300040a88f0ea0cf3d4c83380011e1e1b8c88e874f117e01d43ee91f9053e0904918506789b202843ef8f9b219e19547f490ad042a421c31a911d1ea622fc3a780011e1e0f2c03a87db0fb245f436f885503ea0bcc148917903a140b636d85eb0ccd3fa6000815d1e1d3d4e32a9067043642b40008f0f24da195410d90ad0002483478748bf89b202843ef8f9b219e19540008f0f004a00ac01480272426419c7f18f53215a071c10892b1010e3fa484390f9117e40b4875c06322291f7e20d874f00023c3c87580750caa10f487c80011e1e484c3ef50fd81ea4632875c6550866433c3ec86df2516476c875843d21f2106c3a780a123f642b410a90870c6a215481b90fca5171d3c05084d904c60a04843927d8c6a07d28fdc0011e1e195421e91faa1fb102487e902ca4634ae47a951fda3fa464287ec2f32067138c968474f89b2195405080011e1e013486786c988663e6a32ac0011e1e40cc83386550096013484390cf041a4b3c85646558caa))) (q (ReplayFast.packedGroup 6 0x38a631b817902f6072401183e50ccd37de120817902f637da702c20b02f205ec0268df7a31a376a6f3c2410492082c6bc9255009a012c6fe8ddb269e085401f8e1902ba365a6d8cdb902a2365a6c2cdf3043638a26bcc17902f635446c28d511a42394c71d817902f635e46d8804d0842009c0bd817720c601d48fe8e790fb6175c3f188bb1af64d6c07282811c1136c60268421004e05e40bd8177231a37ac120807523fa1f742eb91f923de11cc24392f71af5082e1248db1231234840bd81790392008c0208da102a23724105815f1ccd376668282151a2640e440891f907a60a7a6d9c075240647d26cdcd9b02ba38726d8d18907f609240bc817b1aa234847298e09004e012c6d88e79231a37ac07789e323fa175c9ad4db1809605e40bd86f504da47d440d91f9053636161208d79a31a37aa6b2c17902ea00fc9264d3f9a86383c6fe8df71ad5260e8ea80a292330d642b08e5e8c5700ac0138d3e8c4b01348f6872a880718dc36c42498806092420d86251a32107c9498d148c4b0924201841b085a109c9498e30880705e40bd918d0492100c0bc817b085e10b42138e4f1a9a396c0028e310dde0904939881123f20a6c1368e010392082c0118dbd0082188e0a88d9a880733fc6948d0b0dde188c302935924e509266d882490806353c6a6870723a24d8c69f8605005649fc92b88ad0ca218843128dd91b09100e0bd8179231a36c41248e051b6618ac9398403123220549b992570e0e359472d462b9b6238146d98d79049219340bc817b1bce001438384311306008c3158224a5273e6c0774e05804e05ec0bb8627009a47bc927800520c638126bccdb1049205ec0bb86e326e2009c6bc93631b66189c0268e1523de00142388e0588e637cc6b4935b01ca0a046eb4db38c9a15cc2b485610ade377492784030096011c0248e431bfa35c46dc8fe5062608a26bccdb104924dc40bc817b1b6624648c68de69233493c201804b008e39bc70289191af136ce1248db126e219346d98712a0ab17dc35c4db38dc641546b2c02720ae01d40258049252636cc48c8d64a6e70904939924f1022011c02491f90536098c94993651ac94dc63718d4f23a24d8c69f802b24fe495c45686e30cad49fe03a8049252634ea8e8c17902f6463469f8d491c2b01348e848c780b2231a6fbc08508f23d9a6ecc509083136c667f817902f636c2124c17902f6092467f8db1a31a342c939917d114e195c3838d18849305e40ba817b231a092469f8605005636c4453917d03aa0ad40ac815f1a7634e4020923c9b63195c3838d4c84930924939917d24fd09260bd8179231a092492b88ad0cae1c1c0024249804e05e40bb807502c605640258dd91b6209246eb4d859ac237dc92784030096011c7488e15123236129b7d36f0c8618fc70a536f9d22191c707536b809a102293fc8a724fd4da63389204a6ab00dc0bc817b00454a4e0bc81770a16051a329c6250ca546460f28256a30705e40ba81209cbf397c3c84e8b82f205ec9494e85850e0392591c5f10d7122d65f487af17d51a0e3858666818f1a0c0638d55004a010c01b804126aa37bc6928da5116a2c8c0af8e6b02a237347428e751116203436f817902ee057492381471c4a0bcc28583131c7e21547064e85804a05446e6911f1c7e013403a84211cad2c8e3ed917d23b207442ff860b056a3a14591815f1cd52c8e1ac84d507e21ff43a248b5806e34940218def0082369401283eb07d222d43ed87d922fa476c8ec81d124e6182c15a8e751d0a10cc21e8e3f1cd61cac3a3871b1d1522d620d807502be013473584311c7d1b260ba86c91641031e3418037018d1b2608589e6818f031c34186c9116a4da245dc085014522d668e824706b20dac12e85730ad215842368d1908ae17542e68b22818f0d641b5825d0d06031c3649369048e15cc2b0803708da3464380845701de22ec304918316323e6c0e98d151022107c45a8d210d2246c426a87831a59460e304843d0862348468a8627119e460c0e94e5f8c1e199a57cc41b0cad1b260bc817b231a1b246a6870100e21a0c01293551a7e182457c935523b234fa592c04d02f605dc07282811a861d6631a935a8d931b2412380710d061d6422b8e5300861bec002927315f320448fc829b04c64d9407747598eb215cc2b0846d0d9201c40638683004a0d641b5825d02f605dc0778af91ca638c47cd841b01ca0a04700804b0c524d6a57cc24715f1278e20d842d1f3638ea3acc5730ac211b436482470d060d641b5825d0eb2278c57cc70114ef1c5459249e3809a05e40bd8e530df647448c680048eb3013422b8e5300861bec8e880048d93091c0638683004a0d641b5825d0ae605d42b0836714ee073c0e08609232220349b5846d0d920f6c02691fd0842397c02082ef1b360b044f18af90132040c00646c9a6d618248c88811116a091c03880250d92106c0778f9b1c62391c38084570eb11b263049191102a495c40887e5048e47f482b800b0146115c6ba86c91c614dae9b5824706b20dac12e85730ac211b4593536da6da38c42158e36a6db10842128e4ea6d71824012845700824dac20d843323fa0134718536b88ae114c8d884d51b36057c7274a77818e05e40bd918d048e01c41ac836b04ba15cc2b08a7708da00140778701164a19947cd8b190842) (q (ReplayFast.packedGroup 6 0x2c362b9856108da10842168e3f1cea18447f585e3801e031a099c421085a10ac71f8e75223e39aa006c1c3251a1b7c0fa81f1019e178c099800c95db03740054a778b6e06824f3c05b018d2796033936493c710844f149798c02194249bc06501c9246e72d88a1a3ea3802426cdcf02b239ba40bc56906c245923c3c68308ea11cc72146838ae615a42b0856f1aea36042388d708cdf107c586447f82f205d49404389890a11fa134cdcd048b055c712417f86b20dac0bf825d19fe349412385730ac234642368457164d05fe0bf82690de634a20bfc17f0016246c68080671a2a0194687863519fe011412282411a16086c68982691a1e34a41368c7c848b05fc005891b1a020194687804505fa34a431b824484d305fc15f841b04d10bf613692f923e90afe30686370d0509a668c817f0016246c68080631a0e019468780671a2a22441378d311a5218e4122c70b0ce2037436d417f8016246c68080671a2a0194687863503860f6c0318d0719f633fc00d816f1a4224dc134826d04ca34a468c841f112234c431f89790cfe19c430b92650bfa34b438b8603119e229c45288a922fa228436f91db24e6223442a88171a16344c17e846f1aca19bc682884d048a05fc15f83d10f0e0e224bccd211a321c1c67f857306d60d642b0825d1a4a11b4123845714ed24de68080651a1e34840338d150c6a018c022801b03ea206c36f91f9114a247c69280dd126e25e468c8635119e09bc3018d291a5a19c431f926492f3345420f8d18926f341c6878d150ad20d841b3856f1a620cc429384f106022d6a48fc2470df60a6a48dc0c501dd24660bc8175005218ac9268d389177148488248498bde008a3acc0511091002e005875903924d52415d2730fcb4784408475990561d641b593630016031c1b082851236247c9b38923126e00bc120897924e620443f28617006e02041fa8453117624646b849799af609ac70449379bae09ac6b449238ce24afa48fc91b06c20dac142875906b24d8c12b800b123e17d448a82410e92376a48fd3550015246e3ac800b1a92246601b8e8b0e911d663ac800b06d605e41b0817b10560a1448c8d431a6a11cc135893700f6008a48cc36b10560d649b182570eb2002c063836106d60a1448c817902f600dc0118081123625e412084731ad124660bc817b006e3a2c01185f912324abc9b38915126e09046f0491986b20d9c20d841f083a4adc6f58e6709aa135c1208e7d1b420bbc1608916905703ac0054759801605e40bd8759038e00d401147599c023534005836b06b20d8412b8005048203ac1428d7504d601ec9ab424981d60a12005c36b06c205ec0bb875900162bb2105c0e501dd002e0058d19041609246bc817902f6072410a93031b351d6641580c70ce209241058d790e1618dc36d800b1a3238c40268b1906d60d8448c82850eb2380248cc0c70ce209241058d790e1618dc36d828101dd20ae10582491af2031c1b5817906b205ec20d8919231a095a364c63523dd002e364891f1632248c243848308a609241058d79018e15cc1b5817906b215a41b085610ade05ec0bb918d04ae4b8c4f28b1b1bba390c12089e708ea209c4158d710fc645f492b80e503a201d4143800b0392027c01181090082365a58dc5730ad215842b7817b02ee013423884731be6360412080e500ea098c92449e593ca352258cc17902f646343154923923e082c4918d49084247bc3168d59164a03ba491c91f0492082c6bc80c706d605e41ac817b231a095c0bd8179231a15cc2b485610ade248c6ee82411659248e0bd8179231a108459682411bed247e36484530492082c6bc80c706d605e41ac817b19fe34548c682571a164b8c1208d2908e2247c011804112463412364c17902f61b2458c918d1a152c661ac836b039e095c3648cff0482031c124820b1af218340bc81751246341458c870b0c6e4b8c020866707c2048258ccd1502f205ec6948471123e4c0a491c36b19fe0904017820b049235e41b0817b02ee04044918d290dea3764576ce8501dd248e1ac836b039e095c67f8241018e09241058d790c1a05e40bd870b0c6e4b8c33383e51246008a48cc60d12311b260638249041635e4306857306d605e41ac85690ac215bc0bd86c9083610849b68d49256246346cb82571bba090448e89e71c862466338870b0c6e246435a49e782f605dc37a8aed05364a546b8491d804e209c053c7e322fa029c08481d08d9309241058d790d9224746a449e588e2356248ec17902f64d7402680c70c1a0dac1ac81cf0056095c03a87d90fba476c43a8e051ab21c2c9718e291a8622bc31a935b1a691b266f38e5f06b20dac0e78257041605d44f289e7123a2c64077804107d22c843648d8f1b2d27961ac836b039e095c124820b1af205e40bd89e50046246c33289238e12248a4f2c35906d6073c12b820b02ea01041f283ef13ca2c6c0778d8f0216365a6c7c02702f605dc026906323fa01d42eb87db22fa0744072935b021e363c6d381f91fc9397e124820b1af2031c2b9836b06b215a42b0856f26c6095c6ee8df7809a009c306906300ea37cc3ec870b25c6476c7148df69c0b1bd423884949bef013472f4de79bce1f648ed8241047a009c0638249041635e43068e051bee418c9b18df30e164b8c7148e5f9bae22bc31a935b1ad1) (ReplayFast.packedGroup 6 0x22bc02680750fb21b7c005804f0d92228c034884d0bae18b46ac8dcf23fa055c6c2484d8ae615a42b0856f23de21346c084731cb5213623884791ae91b2602680750fb21b7c00580650d92213423888a0909b002c031843d1099246e31686351c1d22be02680750fb21b7c005804f00e2031c15f80ef00ca018c48d919923b61b7c0268e0f1b9e18d458c48a387f634fc9b3927c8d931b248f7862d1c1d224e0fd82849117003c01e800a88ff1f6c3ec917d23b6482c2eb862d23b237ca1b9c0e9001504a61ac856116361b62069c04b03da01d43ec86df23b647d448d88af1c85013e063847f009e106c052404f88fe034c063817902ea05ec30b803d08d602941fc80c3047a09546f5802b025238240e489e7004638ec022806500d201d46bd8dc90fb61f648be91db23b22274447860b1cf239fc9b7804e825300ac038804b00ea1f6c3ec917d0dbe47642eb860b112607d473e8d7b04c613544f2844481a711fc03880c702ea05ec0698373004a00ac235812886e7034c4fa847f06e6222c01e89e686e70114036806706e63802445ce01009618a49ad83739aea0dcc45140d388fe00f423f80c708d627d44f380d308fe05d40bd80c3047a2bb4445881524ae01d4025804701d235aa576c0c702f605d4061825513ce375c02580750fb21b7c4518aed11c9034e4fa847f018e05d40bd80250056279c383846b018608f412a8dd701a64134576c91904c627924fac47f00e2031c4fa8025005600a4235817502f6030c12a8d8d0c2e02941fc84d7088904a60618255025127d6576803d018e05d40bd8e31009a01d43ed917d08d6030c11e888b13e92bb601e8aed0fb601d4026804701d235c2576d17d00e2031c2b981750ad215842b7817b0c2e11ac05283f90186111426a823d04aa222c6ee8df5009a189c3018075099e233a4fbc88b23ba482a4fac46b02ea05ec06182550009278e2b981750ad215842b7817b118e377248cc17502f635a4463c46b04aa030a44fc46b018511fe005889f0f8e019423f89f5118e350c6fe8e0f20c63802463c00b0f8e019423f889f13ea246403189e3004e00a46a48d3b164a356469c88c702ae180c6a392751ab9278e005804500ea1f6436f88e504da002c022862900ea1f6436f921d05e6476c1b080630ad2390c6e7889108123a4427191650ed9246600580451aa2382473c80271b6511fe48c80c70ce2002c3e3806300ca227c4f18aed08fe38ec7048dc9112205bc73f447f913e1f1c4f1800b00c6011400789f7103e495c42d8075004e00a46a48d3b1a7211fc3138fa91a9d27de44f87c71232278c57680c70ce2002c031806502de27dc6fe8db924c2392a4fbc00b0f8e018c032804513ee1c1c7008dbd1122398a4f1c9e31ca6109c71849f7964a009c5ad89f71c1237244488e7e964b354469d8d431ac2109c448491980161f1c031800f164a009c69d81571232351a592c00b008a227c3e3806500c61b8c5928b7113ee38249738dc896332c6442a4b718dc6002c0228b5b884e496a592ce3b1a9238c4013842d24b52c861ac8561163746f42b483610f492c3631a889295df07ec36d404f809e39f24fac9f5084e27de2108e5293eb38ec2168e30913f002c038884980ce03ba006cd751b7a35347008849004e0214135800c909301d482b89188bc71e6465c449b8c861b0a134c07903e109160bc817b109107c6076800a82df18fc36d40c7818e395a006c00d0fb104ce44f91d8818f04cc06380ed1aa904ce692813302f6031c6aa803d02ea0dac122835904b2030c2298def04d235fc023802b19fa05bc1b080750fb61f643ee917d0dbe47e443a85e31c7e1c2424d89e71c1a0a146f6929704d639d42eb81f1053a0a6c21981d505460ddc1d1823f13ea069c2bf87f5030d279e0bc817b039201b401145e3848a37bc01582691afe011c03a87dd10ea05ec0638d55007a05d41b5835904b2030c22984731ed909160bc817b231a09145778dcc848b279c71f85e3048a3834095826913ee35fa577c9e71c7e178c1228e0d00c615146bf49f786d60d84062847304d601bc142807916e1279e035806700c234940228d7f1b9a178c1228e0d018e355401d89e71cea055c712826b11461c1c40d881f23f2495c14d8075047a00a441482db1b49279e6e68d7f1c1a0dac1b083670866086c1428e25064e09ac17b8b568bc7178c6928133885a10ac0998e751cd6373495881511b49178e9b180611c7e107c10e8e74848b4d8c02f80691a4a3734106824484d3031c0748d54818f02544fb8d7f15de2c342f189e71a4a27dc6bf8095163639d40638063043609a258dc9e71a4a009c02580750fb2476c36f85e313ee35fc0bc817b0c5248748c6806700c638fc6e68b19826210222f1c9e71a4a37bc2f18e75085a2c64706804b249d2c664fb8d7f012a019406345e393ee35fc04a85e3161b3834032800a8bc7178c577c9e71a4a025458645e393ce34940258611004e27dc6bf85730ac2025423680750fb21b7c8ed8aef0bc60fd2577c177086610f471f8e6b0c6a215481b840903ea0bcc6e684e304c646fa4f3c9f71afe02544f349f7812a2c6469289f708e638fc03080c693ef2c6c70680c50ae6158404a846d06d60d640ba836104ba0a1413589f716ea02745774b1b9632349404a805f018d2c6606280950f8d))))) (q (q (q (ReplayFast.packedGroup 6 0xb9a6f5c77f04660dc26d3c0c11b4d038e0bc82a92235038607180e0817f045c05f4de7829606a26f0c52d199d377608881170045376e3a082ec9bb316d48e34dd786723082543c3a5074e2a1a45ec67104b101968d188bd00ca188a6e7c5e92599373696a88bd00d206a26c2c36506ae0dac6c240e181c2008a6e4cc17025e2a726dec2ab0e4936e62c3858b147936ce15480229b630e4c88d912f055617f26d3c59d0329369636987129a731d8c69c4da1801e00dc20c84449b370e540ba82a71b19363e225844d0475145628a84449b1b0f1c3bd87630eba36168978f6106e135fe1d383a3153935ee332870c9af348c41834d7583b208926b5c2ab06e135a609a819a9acb17b42f4876e9ac30dc489782330bf90b2e1c982ca9abb01a445e4d5983ce096a6aac03d07f1354600e814a9a9f1c842fe4d4d811a08ea6a4c1e504b50b2e12c82cb06e1351e3dc8ce69a87170c1e487a89a7f046c0ca4d3b8dae17f269cc75d0bf934d61d381a09a6304b40cd4d2d8daa4722694c3c106e13496405889e9a2b04d42d8819e9a1f0e4c0ec8fe29a1707841144d07846a10ea682c22f221d3406168825e99ff0a9c7d54cfd845e096267dc6cd0da217f2451c3b9114525e631489788aa315449914ce987064d2a312c4250c490b161be82c48887107c22148cf8c4e233a4f1c61b13c522862d288a08ca7180c32941298c1604a263ec48526752dee2d8935296eb0dfc7f44771806240e2152c0630ee101460289296838b07141524b1987062c62424c38710912dc602c927c96b7190493b488f80ba48b206ac04101a9175e02b888e893718642eb42d585aa126a23fc61b08fd2c961c893129643167c99548f1888223c2468c06d11a120a6021882896370f1c36b81fd227d2c662c4935095df4604052825695db04640ca49f78b06042c1c3818493eb07e491749e58b760f0c3d249e387e21674999491b825a442a48cc6d30f4d2396674819e918f0d7c1a98258915f16c4097819e9147449c1ec48a18a56448221dc3bf0875227e22485810aad222e1b2835503b20962426c2870516021c86748498b16061a3eec35f06a61aa412e478780ca487a364c041246a4ada341c6b10ff918b61e386d30f4518ae2da87a50f420e8435d905b0341188e1e490528baf00ec12a81ea861311842338574860f0c241a583068adf16d48b4819c893703dc94f44958096239223fc0411eb90afe02e919284d304bc0988aa082ff14243b6412985820752069c00f0829013e03180e48007031c001826902fe0afc02792711a29013e15f8269000634640698d01009e34740bf80c702f215a42b7817b02ee0fec239841d0a8a343c0e4803d014a008c0348d070a3e139c560866503fe07ec0948b7a857f09a4001804f02fe031c15f844501490afe00182691a32348438380d31a0205fc063817502f60afc4f38d0f04d637b440d846b23f2030c11e829a857f00f40bf412984c609c41358d290936343a069c00304d20afa027c0d3009e01840f840d3825210c4027c2690006013c069426980ee07c2027c2690836013c001817f1a2a346423f8d0f0a8a03a4680447f9a42345431381c90836031c0bc817502f6346430b803d08d6008c1fc80c3008a019426b823d04aa34046828d0b08e600c44fb404f887a013a15fc0e902fd04a600180d3818e02940bf404f818e013c06380a5000601dc0bf404f814a002a001c00301a64db4063800301a6106c0278071014a4ac400580ef00c604a42108db08253188c6de40d380e2034c424800a81a7000c20d80a5018d00363cc8b608007000c445804f001a034c71882bf0422376c01581291c861bd40e480c702f205d40bd846b0046030c0228065047a01d46b887dd04e24782094c0c7009e003415f863d03921834338870b08d617f409486b2857f000c069800d1116031c15f81cf13c50afe06980031bfa012c00680c7009e376c01580750fb21b7c8fa8e430ce21c2c31b80e906d60d848eb40d3801a013c93880c6801b01c400588491116000c005800d01a6011400d80c7009e18340388d49004e01d43ec86df01de01946fe91f51c8619c438586370bad00360228e3113ce01ac0338dbd001a055c70e40d388a6002c038847f1092002c0228003009e031c6a482bf004e01d43ec87dd0dbe21d4069447f88a6002c0228003009e10cc21e8d491c6e009c03a87dd10ea1c2495a40d3808a390c37a91f5092a37f403287868007013c06980270052000c3158d392562086c6a781631a8d000e063804f1116034c01580030c1a11fc002846b01d224642a284731ece375c6f981c90c7a19c438585d78db21b24359447f818e222c0ba817b118d034e31685d7009a0fec445804f01a6084407480750fb2476c23f86830f0e227472d447f809a01d4063817502f611fc11e889e81a703a448d83fb23de1a0c3c380d31c0118b62eb80c7009e1834338870b0c5a1acc05d86b48c5b013c31b80c70e1619c42eb860d06d60d8409486db01d2481414241298c6e1c2c33885fb0251175e063804f0016006c2eb86710e1618dc094862c8d9319c4590462d8016031c02785d70c5a019430686370ce21c2c02680750fba47e43ec86df06d60d6435a823d04ae1b6c131829924fa086c1e98df88c5b18dc338870b06d60d848eb86370e1619c4577800a8baf) (q (ReplayFast.packedGroup 6 0x317aa00c10b02d14ffe1db83b90f0928ee2bf857b0af228ea5b0c3b116c14ff6671852b19ad4fee1cb93370f2941562f69054a7f31a7c35283f8a7ef0e546fe82eb05d2071c6ee4e159c2a00129f3c1c727cd4fd68c082eca7e702d401144ed855213b29f8c5ef0bf21ae2591c5e916454fbe0a480fea7db00dc1fa4a418afa15fc2bd8a40a7d71cdc4104eb78a6214ec64244d189a23ada6b0c3931ac14fa661e8b15163228a29f3c1c90441435685890d5084e3bc27f1c3931fc54f9630b83f09aab185c6aa53e386ba0d4c177538587861d749c249ef86f20ddc1bd89eea7c320040cf497f8ef60a9c4bf53d5a7aa317a9efc5370a76320a61fc57d0af630fa9eec39502ea36ce8978db306e1420e138826b21054f6e29b8acca7b314dc62a53d7a0d609b485153d58a5631529e9c5310a6e3322279c5a509e54f462988c5e9aa3005c6a853cfa54e345290fc3c9243d2b6e1d483a715b54d4e0b8810f26a64c8a9e6c1b714154ee60bb93b903514a665909299069d4f2e30a86b6a793165c8e18790a78f0a8c1bf81091cae4c0c16153c58fea2dd29e1c37106160a129e0c12f1f5537265678dc8a77f167c8de53a3875a4e8a9dec61d0e854eee30c81eaa7734ecc1b852db803a0ab496d5249879205d43bd839d24914ede18b8346a7670c749d94d4f9a9e15d290fc1770ef644bc90f53b381f64eca9dacbd50a5a2f6a9d9c72305654ec61519231875a48c29d7c17102e6276a6d3c3991b4d4d5e096935695db16641cc80bd15d94eb6034915aa4e30ebc9384a51821229429d5c5c124cd4dde1519376a6db4db45f142c786ea0b1a9cec80302024e729d4c4ad0ae94e9e0fe935084cb099418151e38c8a478a9d2c10d26514e8e402883b1cbd308e1d683b518454e86116837d0f89397e15183371cbd4e7e038816aa4f317cc93c539d90620b1a9cdc337058d4e6638f8d3aa72f0e6c1b8539583ba096a9c9c61b0e8d3d863308f60a723095c33886190d654dde1bf937726454e3e0478450a71b1a6c3568d38a0c70f243bd8177225e418c8a3538ba54e2dd29c4c3370609418e34d906290871654421531386fe04249898b74a70f0d5412e537398ce4dcc6105385855e0ca29c1c1f9077e44fa9c0c4b10e494b369668c20a6ff1df41588370a6fb16bc2d98cb2a4e316bc9384a51821a29429bdc39b0d054de60e381c904454dde08792e6a6eb1a943c65373866a2f8a2edc3db0bb54dc60978168a6df199438a535184464d44113536d8676319a9b3d14103014d961c88790a6bb0edc1a183d8a6b718ec2fe51278782449a2edc0590bb62dc29acc3b50b6e0ee40fc834326b2202447083d906aa0d5c1948e29050d4d661a183b50b6e29dc0cf80c5025647ee8fd843aa6af0eb441b91110606066c0f69355818a0a128fdc36513e946b68fd87f884f709ec8d653538fea1fe40d3883326154d4601a9324a69f08fc1a8534b855a0dc299dd2a714ed4cce33f8714a657184c12d532386fe161408781849a2b0eb468a53138ff220cc1615231826a16c41829231033d4c0e4198804a5f7183c3a152f78456069a973d141058d3d9e2c583871ece2122966c75319b14afe72b92b5a54e2c6269dc6d51a754abe3328228a54b04f4311529f80820b9a94bc5b7076a067a94ac3970e7a165c3ca4a77876a29da72dce5b1911375e6eb8c66a52710342224acf826204b456752818bee17c43b7527fa62a1e8c2df927d8c8e1dba93bc1cb03920a1a93ac20525f6018c144527383fa0a22938c7530f35496e3bf92a4a49f04f409b8022a49b0e2c8ab4d6b8efa35aa6a3cd4718cd462e2ca918aa35b02348d651e1a3c233b2924d12f0b3e0d3c83186710f4d487e2cd87fd0d32418a05fc59d072a02fa8f0d1e119dd44ee38d913b0e8138262578574822f0e5408b8e08a3fb20148fdc7f302d147be173861d05d547b6035814aa3c31ebc6334d29854e34a2472c5b10a5a23928eec6bb0e25475e470879a80bf088c114805f22b9363e6c78370a3ab166c3528794a3a3199411351bf80c605128ccc5c1035146268878c669cc70a9c73147d78fea04c43eb51278b8205040d451218c8a1daa88fc3ab0766308a7b3c7ff1ecd44661de83d89c771b2c71d44d3845a134a887ce3f19dd3d7631b8f5c8cab19540b650cf8b0a433a885c58506f2433e0858184a0c74b2c8fd87a69ea73d4c1ec505782164ca2829c3f924de00f412b504d906e0c0a81cc3930e761ab43c750378d4e1c327d5cfab10093fae1c391189fd318f411448e5893e23927f2c5bf26293eb61a283d89f571fcc0b54fa9a222395a7b3c8db0f113d8632d85fc9ebb18e43d44e9186ca095a745c10b22f24ca2168c2d106e13a1641b87f49cfb068c0494e7980ba052a73ac2290446017c90f4e6f80be3eb2735c10105dd36c61e38db09ccf14b48904e6382820caa72fc12d060903060608e249cb714e46674d3f8b3234fa72bc5b7238d390e11982589a8f351c676481390261cc2032c5c307920192348c36505dd1a3e1cb8e008bb31a442ec868e9c7f1ecc673488b8d4e222a71dc695239138a63a586bb0f3538960ec825a9b631b5c36a8db09c1f1aa412d4e0d8d4e0d3a704c1df05cd373604a818680cb01946e68d429c031a943fe4dfd839a36ca6fcc207227d37de33f90349be715649674def86ba) (ReplayFast.packedGroup 6 0x17a431f85491152380c72e86ef24c6135c17e82eb047a07aa0f7c6031cc1033e10c820f043a1dec7118e0b019e38f402c863503de0bcc17c8e8128d218fc73d91f5103e216c3b684e3081611c472a41ef83de382c71e836d06c60da419494690c7e0a1c73d826d1caa11c45c041ef9c7a382c1b683631caa03ac1428d7d04d611cc5ac40cf843a083c705805b0836086406781ef04da09ac73d8f9b1af907be0758e0b1c46372c17b836906c60c9c1b6828503de09263bf877b28cd033e10e820f1c160864711805b08361dfc1b683630ef60da43e48e8106520be406780eb050a519c0f7ce551afa39ec23a8b58819f08741078e0b04da09ac73d829d1af9016e10e805b03de033c71e41ef80b6087413786df041e382c8ed877b00b218d45b88855118247d4028826305e60924271927b1cf5033e10e820f0432518c02dc26f23b61b7c10c820f0efe0d8c3bd8369019e0c9c0f786291bda105c202877d0ace1dec2b68db71ace016c21a8dd510de36ec28f80590ee647d431f8dd0886b371c2b3856d0e960be4955852103e636ec136917f1ba1105e6f68629082e36dc6b384351baa0be442a81f31b7609b421c8f9b1ba110d63bd81f71b7601645b888c123ea098c271927b1ba1105e314877f0ef6101602a840524c207d48fa8e2b1c5e098ca3541ef841e0da41b18219019e0c9c13791db0efa1dec6da81ef1c5a37fc02b85d70812482c70b84e30ee618fc70884711c0507be067820f1b6a08646fd836906c60c9c1b694690c8a190470b82871c220bec0f7815b1c0d07be21c8b5704e251ba067c0cf0c4251a2067c26f0dbe1df43bd81ef019e37b490e82f30492105c322851b0ee5105e8ed86df23ea48741798ded0ae21df42b3855f0ef615b420b87730c7e03ac6c0441789c610240758d728493086412480eb1add092613786df241e03ac6c340cf83de083c10c826f23b60d8c1b480cf1bfe1024271843504920ca420b42498efe0db41b1877b0c7e09243704435a8be51ba20bc20f057e36446ff82191bf609bc20b88a7242a476c70b92871c0e02049289263096a384c3018719057a1cc2067c20f043237ec0f7826f251a00d41b18369038e21bc1949469019e364421a92c10a16058470340cf8c82384402e82bf22b24d040cb808301ae35b413880ce83df07bca3680810f9151b613786df28e203aca365471841e37fc029946f81d635b20f7c20f04de1b7c0f780eb28da37fc0298d6ca8db37b402c8d729bd3386c02c8dfa9153380c02c8e3483df03ac0f7429d81023e6a0f7cde9041e08641378417115247e436f836d06c60a140f7829d1bda361c17c8d6e853b37ec701870706720a720f7c1ef0efe1dec6b682711c22519e32086e09bd30204107821906d20d8c1948c0090df1914a34426f914a0864107821d06c60da420b8e231c16519c71e805904de1d2c44882f9241e0ca46e58de9103e216c46084e30292068c6be84731ca909be10e820f0432229420b94671c7a071c740826f0c7e21bca36426f9c1639ec1378e54a8db1dfc3be85fc90df08741078219114a105ca368e23104a18644378e76a8db0874740820f1c161dfc3bd826304da39eca35c63f0dc151a63bf877d038e187c2fe5467843a083c10c94639c16388c3bf836d0ae21df41b7856706c6157c1b481c70c3e10d48f185fd1d020ca432082f9050e39ec1368b56882f1dfc3be81c7082e187c2fe864128c1105e20b94609c5b189c3148dfe9197195c37186dc882f1dfc3be81c70c3e17f4310863f082e195c3838e02882f105c46586570e0e39949558e349197195c3838e1e882f518c02c84171c4238bc93186531c59105e20b94671ca239cc38388caa8cf498c74a88cb28cb1c1c73054639c72105c9318e48a8c346bc1978e5ca8bf476c36f8ded1c2222746ff545d8486476292fd25f1bd93ca61218f28a8b7186c889486790ce1ffc58c54598c6e190c11251d78b6e0ecc3f486c71012475aa2bc10b235a433aa2ac6a90e2136c63bd8db0a8a704b48e3833723f951461c9911b1bd61b6aa27c04b00e9230631a88c0a23b16e488e544da1423b7c0ac90009ea70e347a9544b8176096aa23c3bd288d51260db8120a88f0e2c1ec4f019dfa1e0c78054458306510e44185cea82f0e2ca0b83d8a8830e443c752838af216949419328a87f164c0ca51138b1a14f4889543d9fd64a9c0cf543b96ea4a9c457543987223802a1bc3c70f4550d631d8410a3931a648e45433819a416a71fc7b51c7d19be029866e9ad30eb46b4537d8b524df2696c2371a5936e62be8db8825300c4094534386fe4d0a9c0c2b127012d6e0358b5aa8630dac001867f06b2097293bc02b0009213693b884c8647018c191537f82f24dfaa17c5311671420e174924305cd3dce8418f7304da3e52a16c383030d50ae00b800f018550463089410a85316a42d585a515ad509e26a82eaa84b0e9c45754238c9217f2a10c03d07e9507e29d8c929aab11ac6aa541d847219f2a0dc56b0aba1382a0cc3970f29505e1ae835305d103e607c8120a81b071ca064d3f872a34fa276c4ab09d95056255814ea7d70aac9f54d2982ee34a2a09c6a725294b1e13692c6a82300f41fb540f86f2061aa06c1cb04b1502e12182411e894b1e31792c6a81318441fb54078afa15e462b540583be010417654038ea6))) (q (ReplayFast.packedGroup 6 0x18a40f7832f114a1b7c0f982f323b605fc68f84951a2e09242148d1a849351a4179851b1a660db41b18641050e34ac124826d081a2dca28dc77d0ef6448224ac77b00b2108c94388c1254234ca0bfc29d001a07bc0678629065e229436f8ded1a0607cc8ed817f1a66498468484951a2e016428d84e30812133e8f58d1a892b018c285917f04930db41b1877b050e34ac1368b9d0ea62e420f9c1f310aa098c1368d17049234aa0bfc17f05e60c5c9298d0882ff1df43bd817f2266345c8228d2a865f07bc00680cf053a18a417e864f0c060bfc69742fd8e0e346a0f7c0cf053a0bf436f88a503de109c17f829d2476195c301946483df0bf436f88a5053a18a4067877d0ef21514a34849503de10b41974495892a10b43838650892b38d432086eb1cb90bf6025829d05fa106c21684271bda47d472e8e351f3635da21cc7ff03050bfe3be87790a890bf6025829d0c52033c10d91f505fa397438382ff05ba0b6c7478da90c0600a432884cf289d0bfe02591f51bda360c30f8629243a0bcc3bf857106de159c2af877b038e0bfc74991e31c8a125492a8d5b09363a0c4bc88a523b623040988dd100c610e224ac7d923b64a8446042ff809647d46f68d8328d21df43bc874b24c2192c6e880670872356c92a9257115a194c17f44398096126c0438e83231a25e407a88ad1b52495c8a842fd853a37b4a34849504c618a4025921d019e1df43bc863f0872184c92a864d0e520bf432987310eae126c9de8d5e8eaf1df43bc93bd1d0d1cc630f877f0ef20b740ec8e871abe11ac35c4729853a033c314804b243a37b4a34863f0872125413186130c9a498492a82f30ef622948ed88c109c61d4c36e872903b20d145a3829118e91ca6067821b0e624b443948d368e6334f4394c49b0e291936025925505e6361c7328d630e0e01d40148daf05b6126c0008979114a476c46084e30262375403191928c271dec92b88ad119510e6a34863f0c8237b43be87791ae639349308dbb0872495c45686531c92151616e93bc8873018c025925500ea352c014808721fa366217fd3bd1d1d0bf637d8978853b0a74067821b001a348c705804b1caa0bfc73d91f50dea207c17e9257047a01d40148da305b620a217fc0cf0436395414e8e0b0efe1df43bd81c705fe10e432085fd0db2186438a4439a8d2086c71e8635001a348c02581c70c7e3a044488dcb008610e4a2787d90dbe476c460921d09c6146e179926a8873018c01380291aa6488c6d142ff9c161dfc1b683630ef60a146be86e10a8a190471e429d8836033c10d800d1a460bfc14e82fb1c790a7692880cf0436382c0068d230abe15b414e882905ba0b6c15f84e085ff033c10d8e0b001a348c6e582ff1c7a0a7441482db02a2368a17fc21b001a348c17dc4211ca90bde37482fc853b51a43208e7b047a012c17e86f51ca9033e00680cf044d07de71e8075083610940ae925105ee39a2067c29d05fe51a432d86390cba18dc06781f6857b300419c8c3283ef1de43bd8c9119261eac64740cf86d20d8c19481c70c26101492880cf03ee3932067c36906c60ca41ad842507b20bec95884d505d610e40678d91057a384a21ccdaf1d2a0af61e982bd17690bee73980cf1c0d0a7617d82ff001a348ca348d1106da0d8c1b486390c6e0ca46998287053a34aa202c77f0efa4d6a17fd4690ef60bec711865b0c7218dc7178e2b0de60bfa17dc00d0c9a089a17cc4d50e810bde26b8da283ef0db41b182871bfe0a7472240cf85f21de43bd8bf7184e016e3d78c28801b083c10c805b0836033c00682f70fbe07dc1b48363064e159c3bd856d0a3e1db20fbc41b03ee51a492884d705f6386c28d8dba85f707dc26b9263083e07bc31f8e2d2262101417d8db502a63642202cdfb1c5637a48fa42fb80b222348fa8dd085ef0034067805b08360864107843905ee159c2b68527006a0d6c1b4861f24a20fd493184b509ae0bac0f58da705f638bc6ea81531b5d0bee1ad836905d60d8c19382fb1bf636dc70d8d95060213c45d08109142d0bee71684051b6a37fc6c88e1305f613c415e8ba0880b0be42028dd31b1636ec30182bd0e32230c42a440591622074444840509e2146e0a98d98880b0be43bc8153183a2e843ab87291b590bde2b3856d0a4e0da41b18327080a38e470d8dff1b76393417b84e9183510e6006805b0836159c2b688bb001a018401a836d0ae20da42b681c701da03ac049802301fe10d630f80d484df0ce4636400d80b6106c137800d057f142c960400d86d20d8c107821900b6106c13787c906520db43bd94690c820a1c15f8e071c4239cc73882f904da003215fc20f04de51a4320805b083608643e480cf08520afa20bcb43172e0a4463642bf86da0d8c1438369065239947018e1f1cba0a7617c826d16bd09be067805b0432083c14e841b04de494428684d7082d09be1b1836904de0ca415f829d082f38b420d803506da0d6c1b4861f24a20fd493184b505d607ac8438417083e39940f78e1f1152380c6ce8e6105f21c6490e82bd1185105e1ad836905d60d8c1948e1b1bfe39346cc8e491c6a0be415e8707174909be137829d853a1016211841f1ca10a7671c84291c6909be716877b04de386c6ff94690c7e3914377826d0eda0bcc42281f284df106c3be877b083e1da401a835b06d2) (q (ReplayFast.packedGroup 6 0xcec4444f618b222fec35292ce92930cdc19c89489e9b05d43bc839d225d245e2fa81c90bf60734193832d07861da2475c917021223aa74ac5bb263932f62d585b70b6a32f2749c353064d3a3e4b88e898f762722743c2a327113a0e19a93b09cfb1a4c73e91650ab215948a383570cf939f61a9835f228e157433e4e7b9a7246a2739c7611c0d39c619a93769ccb121c87c4e618da61ea272ec1f9233939260bc817b00460dcc9a24e459c8a3af47fd815d1f4139167228ead02ae3ee2722c15302a23b6271ec28b26d20a12717d1ad1fd538b62d5857f0a76233a715c7750b0620b2711c8030fee442a710cdfb0fe9385e11b91c89c27183c8a64e119baa1e92705c7610eb617f26c3c22f22a60a148968d8704ad381e2df87a09c0b0e9c701d1fd033d37fe1cb87909bf744443f44df18b7616443d28dd522c937bea1987e8897f161408784be91cb04bc47241338056012c099921c849b093412983709bd316ec36e4dd58c7e47048a34dd380ce104a6e8c49f0b4a13d2292c5b90a49372e2d593e10b9d371e3b7897f0ed136fe01e8d5507f2186c3ca4db78ce636d60458450914b0e2c4524daf882a17c422847498e923e5423990c08e9311c423a8f8080c301843a44ae995d22bec0668a729b5b00dc1f94da981ea4bfa6d1d3e71ec10be63be87790c360be26ccc2810dc1355e93482249a8300346ab8d411be1355e12182411aad07be136802703dd3656006836d06b6095c0528d1a9a83091c6a04d918216060a0c4c387013a06223cec79d0ed1362e1b2835705cd20ae120882a816302b49f940a9816202a26c3c61926d1360e00992449b0332ac3da8c3c9aef4e1469d486390f6218a6b9c3c51d1135be2dd87a09adb214c2a34d67878645926b1c5c319d5345e1de8d169abf02dc12b4d5b8d4e1c426a9c383219d352e1da88ae9a8b0ef43d14d1b86da346a69ec6b90e2134de09281948f930e2c3e4472b8a6e1caa699c1eb045134be2d488ce9a5704bc6164d25a2f61e92691c0c5012a03ba68dc00d04b1061e1c18247030d345e1c883d89a231a1c6744d0982ba3e8a681c57f119d30b61bc9456819f127c0674c1da19e042c32a4ba58a622004a12481f878e207a5d0d32119d12d5e3e9889b0b9d285e1ab911892f34b2c91b862291471b4c0fc88a291b30434a2948cf8b9e220c9a148019002173a465c3b12875230e098945691830a8c98948bb867e511a458c10902d10e2622480cd071122a63f48449019a121482d48a59bde0f6244ec6a5069d22461cd86a70f1d22361cd90ac897f4c8c8bc84be9113509409791fc90df121c980485d817234fa42dc597108b1a9c987481f8da60a2a40ec6a719f91f8e2da8173093e3494a1247e18b3a02e40ca47df873a06523e4c33f1ed51dce1c582a7067e0baa3abc0c503391cc63458ce88e57042ca2247298ffe227a375c59120791b962dc851e8d230ee48f4468d8c125172335c5910caf16e42ea465384823d32328d2e9104d19362df85748c270e348ab45e1868a511a2edc5c1037d175e1c981d90d2244922a2c2a707264bb228dc0c516f5133e4328458892b1fe443d84bc888723647f544358b762fea197cf4304820012187c30f25910bfe338867505150bf62f485f10d6d0bee02885e10d190bde6aa847f03290a7612382f68493451c1a78591037d07f664987ad192107de37b84ee83e705f40df41ef809646aa0e1c49f20b24ca20bfd1450b9d033e2248f688107070c2ed40458cd61b94346400d801a020c022820d038e05fc30e80cf1c36055c6dd816302ba38e46cc84d522e505fe0068083008a08341b68571038e010c30f9469019e08041018e1b02ae36ec0b1815d1c72366426b91cf01ea4564944919b1cfa4fda067c77f0efa508a006c083008a003468b864928d1020e0678045042200340418d230c4e1dfc3be861f28d20bf490281fd0402191c6958d330cae22948ed889d0bae340c6848d1b08e240cc8ef40cf808a084400680831a460fec267409f89ae509a041c0450422020c17d80450422020c1068e23009a0fec3bf877d0c3e481473d80cf10b2217443a87e1013e00a46d1817f02c639a20bfc4d71caa49bc2298e04819f020c022821128d2191c740877f0efa187c9028e7b040207f4310936b113a175c2718d7d25a2372a04fc045042208340fb8e22810701143bf877d084e187c902946101060114a348647040608040fe877f0efa187c90284270c4e22948ed936b09c622b492b809f084e189c02688a523b6482c9b584e308e211cc0ab8d8325a2374204fc04d00ea00a404f814b01ea367204fcdbf0bae3992041c0450efe1df430f9205084e189c026820d1c561bbc32b88a523b6482c2388e1e808b00340bf8d11019e0a740f98dff1c06159c0e3861f0abe1dfc2b8836f23c6385c21680831c0e0bfc21884351c2636443298029115a495c0a880751b6a01140f74083885a51a43208e11008646bc45387e302b2057c6da8d9101ea01ac16d811f231a20a40be818b010608f46a28027013d07cea348043001a05fc68880cf053a086c1fd804d084e07cc70384451c061c1c61684711c2218fc70b91950e5507ce70182ff1c26180c213804d28d2010c22188cf1c222294456863f23b6495c70b85d700ea36d40148d9105b6135c91341ef8a16104a0bfc00d053a) (ReplayFast.packedGroup 6 0x28e2ec80a30fce22da2fac3970e8d00560dc80148bdf17d42f785fb0dd61dbc2a08666871f25c41c789bc9cbb115c40ec085103938463bd83c3225d36462c68d9092db129c29e852087773a3c1dd896c99fb077467e4e0f8b361e526fec7130ce21c526fac1e51bf900d611380350445376e18f831906e1374615693108fcb1a3412187e49b6f161c22485569b53165c6d1c60f0c1a1e326c8c5430ba9361e128824b0bb9052e009800f02953616189830b01fd35a60bc92e12861357e1df822f050a08143bc839b1abe4b840bc934a9abf0e6c3bc83bf045e50c48d08d869a373eec0a88eda855f0efc1b282af1c7934362958dd0849b003412646018b0a36420c4c5890311011630080448a4b14f429249cd878e39824e4c0391b51271e307923292af0d7c4ab446588ca36da4e1c35b1a3526d60068d0c935b0e0c9a949a1877e4f0a4c9c17925b5261e0e6939893070f1c93f4967866e4f1a4b0c3ad1cbd256e1cd906292af0db46c249518b7e46cc70b8e0a929716fc70587a4929316fc4a3c391077a24ca49ec2af0e4924ce7088cea924f0e543f046b187361ac4833466d873619b248bc0bb1c1d24560e581cd0ef60ef41b8490d8ef24e5a47ec3c706e123d61cc8d5e903b00bc4c191d88fbf0cd415182c68cdb1a9ca0645f9873620721b1c2df068d0ba6263920085cf27343d989c2804304b47fd401b86f216240c240158fbe006c17383630bde005401085fb038e04846ed42e780361f7c1e582e905ce1f042fc42e98bde005401085fb0e86047c889898705d10d8e1b185f880371f7c1e585f90f820d1c3ef8015004223d449681210cda006a47ac5ef0bf624b43a047df91fa17e44e481b30fbe3a542c581cb038e26d4486893d284a232c40189510fee212404a82912246249a174c2e91f7d19b60e681c70cd923ae24f84be8ed70d0472e45f9939a1ebc4e443638b1a14f481e41a58e96239200fc01b037226f4162801b003e24542f785fb0e8606941a38f4d078623ac4b8401f858a25c400d81b9003e0eea124c5ab238d007e49381c9038e069448a82d900360b7c2cf819501da089407481ab0fc20b142fc85ef069e1adc1248362803724540d282c5002a006c010801f0ed625c449388fd122e0d0416f82d90e7a25844d6810b052e0a444e1893d1c0223d40618993121a051404e812d1e29245e4b88333068e24cc47e8951021225c40e5890d037e0e9c48b89b5052e0a44a1d8889138624f42c48529132610ec0748f608ed70b144b8892713921eec3b589bc928704b4a2b49178bde17ec4968746922b245c48a8927126723d41b149318b364dd248bc915034a0b1449389170ed627242c881c90396071c3c6879106a60e5c1a382970522270c49e843b050e03ac3858224925b14f47b5476b8ed61ebc4e68e9506c5245e4de81bf16423a2248ac2c512e123d60e481cb078a3cd2476c0eb044923ae3da89cc8fbf27243b5c7b913850f061ca943e87773a244de438f8f7a270a174c8ed11ea252a0d2c2c5124e4f9c07581c903960ba44b8838f034a0a141b1438fa7ce006c07581cb0042051421d8363852224f2174d3e701d603b41b182e912e10cb62cf87de849307240e58289050a1c2c1a9824885d3072419681cb038e258419c829105d224f40968285078a24321b1d3e701d603b40e481cb039a1d2c1b1843b064e245c3b283c1139a243449e91d713410d8e2fa85fb0ed6188c4b881c7121a258419c812d05d33f9c1208f1c85cf25244a3833b12b50b161628345071e0ef417381bd1e590b9e16281c7071e0d4c0e682e705d21cf400a802128910b161c783bb121a0b141c783bd0772250c49683630526271c47583d50bf217ec9bc80eb1b4523ae1de83b9128624b414989c712ae0edc4b38337025a008400d83bb028a0f540db88eb1eb50b161b1838f077235a448a83b7077224cc498877702e604b41628803252d0b161db83b912660cdc151837d074220c416287c49ad30e3c1db8d6912c20e844a8877702e60a8c9d089269ad30e3c40183b71cae2582475c021002a047c2f781c90bf6071c00f826b1f6641b447587432872030c81782411e5d0d8e4938363071e0ef41db83b907760e844a889cd121a258449e837d0eee05cc151822d034e1fd40db88fd16320a4c4c9943913850d8e1c7892721fa4fc44e490fd077a0edc1dc83bb121a05cc4b08775130e17ec2fa876b0742072400d802112a2273449e82a32742200c6fa89bd06c6053c4da81350ea635a41358ff686c70d8c1b084a70b720c2287ec3bd21fa270c4e487ab139943f61de83b90bf217d482cc6e10e21410e26388e69e5b26f46fa89c8871f06f41c7877b1e5a37d44de4f2d871e1de44e44df58f5a27321c7c0150396006c0e6801f071e0e447a683710006002c33f87fd018536ae12382431e590e3e1c790430bde072c2fd81cd06e20f641a287431b561e0c4e44dab804205d400a811f038e36ac6fa824311d5261e4e4898712a1410e001838f225d3cd606f82849c5b410c1208f34930f1cb44d6438fa0b20e3c1c588fd037a26f44a880810362261c4868e2d09122682856cfbd1fc20aec7d850598392071c1eb822091eb042447a4f958bf217d43d28f950f4141163a99230a0671d4c7434fa38a5a230a7cac3c70db53dae2c6865691db042c08688ec9ed3)))) (q (q (ReplayFast.packedGroup 6 0xfc4007904091ef1ebc4c543c183660f043bb83a91276256448585b702e60f7c1ee81b911ee162442389b10fea055400d495983720e3c4dd85b712b214e447949bb8a72241a4acc37902e216043bb83df07ba211c3fa90ce92770f047fb89bb0f5e272a1e0c9b312260f04481893b071e14e44c643c193660e3c4c6853902e626cc2c0838f131a0f7c1ee89bb13a21dd44d389690906211c42f887708b612ec25e80950e5a04041e0895893770e3c1ce89e3164124161d283a7120925d64ba8529136e133c4dd51319e6a492a4c7c98f11d144be3678d6ea1d726e4267891092eb25d40dc88fe92eb14f429489749fef25d447f48fb9fee23ea833c1730b6e211a7fbc93b135512460dc8490899f16c47fb8c6b284912464dd84530f7226543d989cf11fe272c2489067099e254c1cb8fe7127d133e2c483dd16ea1fec37f84cea0cf0e9c4d1894d819a2532248c38f0922121c4bd4df7812a37dc4ac4fe7878e37c21c7c38f137706cc487498f9276242a0a0c1410eca4eaa4bac9af12770f7c24ac5850216125488548f990ee12ea477d179219d159e2d98908871f24ec47c8567071e1bac477493b8ace0e3c375893a929b0f6c1ee85b522d2068249dc3a711f2159c2c8838f127622bc32b89ba927723e40dc89030ace200c3fb910b1366214c1f089591332042400d48f9871e159c2c885d50b7216dc1da81b9129a24ec2c288f9115e14b4833493b927626544afc3e1135d25361c781b9037a159c2c885d50b7224ec2db83b50eee05cc1ef83dd0aae202c4a6895f115e0f844d4495f8eee05cc1ef83dd0b6e155c40588470fea0ed42c885d50b7222bc4b5910b11f12536457898e92770e3c2b389218b2217542dc85b7076a1ddc0dc88ff0b1226c409789b68acf25d41c790eb0ace22042c685d50b7624842c383e1133124868758567071e25d4440858d0baa16ec4dd812f0b461dd44d883a711dd22063ba817307be0f744908881135223e42c189f70fea211c2da899c910326bc2d8817307be0f742968e2b110124863ba8593037617542d185bb136626ec4bb8583025e0e9c4d84567a1d625d43ba817307be0f742db912f025e159c4d48583108e1fd44fb89208acf43ac897812d025e257c2db838f12ea05cc2c685d5133a3f9c49d8567124306e447c45678ad2159c3ba83df07ba162c42387f516ea0f844a6898f080e2c64490512f92ea1dd42db83b51362162c47f897503761ebc4b950eb871e16e42ea85930aee24b44ba90eb0b6a268a875c173135e1dd41ef83dd108e1fd44fb88fe936305cc1ef83dd0aae265e405819e92eb0e3c0b983df21d626e42dc85d5125a163c2c989b1132e240408581bd12ea006c3fa87ff222226942da889f238e1ddc4b287c113a144862db879aa1d743ac4e885bb071e06f42ea897503721634a1289011c4626c2875c5b102e61ddc1da88af1006201479a87d11fee14b44d881b9120216241f08996a0cf20143e88ff6910322047fb50639c56200a4b4c5b50b6e269a477c1bd12ed221e1ef83db026a13d4443880b1a290e3e2a0852907be418c43c89b70b623fdc443880b284a419c4b490eb139e0e3c89088ef0b0a448e08584bca24316c47fb888710160e746f890fd874222ba875c5b11fee221c4058d4a92d3419c2a08543136e14a42d88ff7110e202ca12812f12d20e3c94b89b2a0cf15042a19063136e14a42d88ff7110e202ca12906721d626c44b4858b037623da875c17307be0f74715858512ea06ec48050678b623fdc443880b02e63cd41a688aea0c7150483185b50b622672831c8810a523fdc4db502f878637c27fbc3df07b604bc27a4fe787ba05cc7f385b507be1dd441685870aee38ac06683db0baa16ec3f488070fa61204363899907c226ca7f3c8030fd113161c59208898313042a784c49f670c040994f5ba3c23d6c7cac7bb0f6a33e27add1e11eb631ca7b5c73705893d6e3d68c749e9b0d0496e4e8596ea3a147434f3587ba0f7c4164f2f8d320b12796c33706722ed276dc5910f293a3e5138a2b0f5628b2744cbe3199e1cb46764933877a0e442cd893297770f1c89f4a3181be0a22502ca05021204345184a05940a042c5dd48138582204c0ea456b8e4a20842ad856b08da49ba6afc6050c9d005600a8d5e9ad300546b44933802a24ca4a3c015128d252600a8948929700544a54951802a254273dc0151cf5382e00a8e0a9bab00546ea4df1802a37c2054c015015102c600a80b09aef00546bb4e61802a43aa202c0150809397e00a93fa9a9f00546a74e11802a4f226eec0151bb934ee00a93be9a7300549c64cfb802a493a4dec0151a75038600a80e092e3005469c4915802a4bc245bc01525dd1f9e00a8cfa8f2700549a0478b802a4ce2336c015269917f600a93368bdf00548aa45df802a4b82191c01506450f5600a9264877700548e1438f802a1e4a173c01523790b1600a85fc80470054011405580aa4a8a0f7c5df0f2107361aa878b0e49072e31781ee839303b412b41c78b26175200fc5b90831005600a81bd003e0e34a06867f0006245416281c9039607340e38f2d01da24341ea8220802b007c00a839b0cda0b9c0e381cb04ae503433f81c901da0e3c11242e785ce25c21c7c003071e16ec70885ef1f2900561dd801512e117ee332935e858b072c0e392d90589) (q (ReplayFast.packedGroup 6 0x2c621edc7eb071e25cc4d185a702fe133c2bf817107b61b2c6758d450b7e1d2c4e58775136e14c443143db88b605fc3f583bd12960e3c4b989a30b4e133c2bf817107be0f742e385cd07b61dd42ab89b710162484431890f0e961fa4316893e87b725cc4d1817f0fd6212c35d86d3128223ec1c785a707b60f7442f484b88b605fc3f583bd129626e41c785c70b9a268c2d387a71cf6244444389648b8f171c3f5c9cb071e1eb44e745c7871e268c2d3845b02fe133c2bf817107be0f6c1ee83bd1296272c3ba884b0aae26dc3e9880b124211ec48786bb1a2a39ec4b144f38722384222dc38f08b617342f585e902fe133c2bf83dd0b8e0e4470889af0986510433f86ad0d5624a427989948987133c1c7857f0e4e17f426189528b8f0e3c22d85cd0b8e14a42f585e902fe133c2bf817107be0f6c1ee89cb13461dd43d687eb1096273c08087d308f61aec6758d450ac615642df896d07aa138222dc4cf071e15fc0b883df07ba24ac22d89a30b4e272c3ba929c88b7116c2f585e902fe0e4447b8e110bfa240a485c5a71215240e48189ae88b717ac2f4817f12e60e4470889af08b651042fe89039206254a22dc5eb12e617a40bf83911c2226bc49584cf0d5a1aac4948995013a042c22d4973871e272c3db89c4925724ac4d1495f8c1e1c52495c38f091a121424489c5132a1a844c489138cbe1c5247bc69f288105fe4b9892b071e244c267857f02e20f7c1ed83dd0f761ed44e589cf1346169c0bf85cd12be1aec36786d30d9611ec49f886b11ee20b4487898d12961a7c4b5898f8b2e0eec3c6498da5961b3c1c785cd07b6262c719495f871e05fc49589130f6a273c3dd89cb22ca1e9c3d18e7d0b7e243c3a589b712da13f44b189711b521c4a0bfc38f12561ed44e789a30b4e133c2bf895f12161aec8b287a30b7e1d2c0bf89b692bf0e3c48989a30f76272c26783df090a12244ca89891c0224c41cb872712a612fc4af492b871e244c371835312e61eec3da89cb139e24241e483c7132a243c49f892b090a268a495c8f71345219e267838f0afe05c41ef83dd0eee16a42ab44f390ce11620bfc4cf071e15fc1ef83db02fe13ca490c4cf02e20e3c2bf8f3510d61e9c35d92cb0e96218c2e6892b1241262e20c91b500ce188a27ec38f0b4a0f7c1ed84fc90bf1fa4066885e92070e3c2679323021e1fe443d8902930b0cfc92647eb899e05c41ef83dd0fd526062cb87910f1a0d54355869912e239ec41089bc8987130c43e87ff264525f62568dbc92f71b2c73e49778eca27324bac0df0c45130e26783df021e130a267c4cf071d25769dc92ca91ff0404196485fa2ce12020d4c5c10f2606a2267c4cf11fd13f609a8d1518d613f2267c4cf10be25aa490c531133923ce705894b1c0e0f1c32086da90bf23cc4e584cf11e6257429d89890b521ddc1ef83dd07c226542bd87b50b9a0d3c4b9867f035a1164487892110bd257629889cb139e25744db496b8a6e26ba479c7ad099e23cc48781ad0f7625ca479c7bb0b561dd42be81731e6a200c0db89770a62471c479896a92db26dc29589ae926b1ec44e244cf91fe06dc267490387be15e425e44cf899e0e3c3da89728237046c94a80a51a7d133e1c788ff1206133c4e589cf0b3e0e744a485bf12e625b44d785792492243c2d587bd138a24244ca834f0d261a7c70587a113461aec49a496d92ba23fa4b4c9bd127e268c24688f692bb16644a4891312ab0d3c5908693077625363678e728a7f16fc25383c90f26350c0d493ab0a4e14fc7cd411b8b3e129c39e811b0a7e1382267c4cf136d240e1c787bb1205251e1e487651cc50e3e1c789be928b12048b381a09273169c49ac485121524ae1ed83dd0b4e11ea490c173108d035e06d80d70045244e4b987bd1389242e1ed83dd16ae11ea484ce011389133e26788ff0356243a483c597128d24162e18932899f133c47f8903836e25ca480c241058523ee0d8891088b70f7c1ee845a90c70f7c1ed913088b7160422d8863097923de1d8894c91e71f044ae438f837a0e3c4b9488588960b123f5cfeb0b161faa440cf5d0ccd159e4428480878316e44b6438f92ea0f041c789890366243c44085b90acd22064db898b099d16f601e91168acf2fec4ca43c183720f02248c411082617a400783f48783159c24883c1071e26144d5853911f50f060d981b9078216ec98e8905110224b447985bd0a723fda2dec939133616f448548f3871e25f4483897b126a23cc710910a91030e3c2b381b31202220447b897d0a5a2602440c97507821bac3cb898f110243aa480c3c112ea16ec0e348f78a7214cc4d448e988223fc489745bd890625322b3c3c10b7625d42c685d48783273c1e0856712ea248448743c1878216344ba85bc8acf06cc1c783df07ba26c42b3898d122627444d38173074e25a40dc8775090625346db884b120625143ff886516322dd442484591bee24ba2b3c38f11ee159c24187af1349159e2b3890910be1fd44d883dd08b2116c33f8095037224040b8817311d1159e2db856692031ddc1ef83dd105a200c48087af1221240653b87af1202269458c8b75019a24ac4aa9035128124263bb89b107be0f748338908936316242c381b9120124263bb83df07ba244448485870b6606e4423817111d1262e29989b692b31914920493b87e6) (ReplayFast.packedGroup 6 0x4ac09c87c1079217040bb8a2927d20e6c15993d918aa042c0b48167066601c496f52418d4e1c5291dc9e304b548ce1368306a46309b487c5223889e507201fcddd065900ee0f5803f00760cb2907cddd23dd078e0f19201806e08928fec93f114d35ee3708d7aa3eb14dc43351ed806e0fe245ec8bd0db5358e162898b1ac52bbe8c08aef04b13ece3198fb2a3a71de41a7859f23a547ae36591c28d831b0467a51e98d524dba159c7a5056645928f1ccbf172e1b1c67a51e195ba1ec457251df973a1eb45cd5067998a29bc8338cd6a3b314ec5b951d797d64c4c53751d383de262a87cc5a721f1472e33082c49a5f29b45f48d2f19f1102e31a840aa393323c3db8c908597270c1c682cb07b1470e1de894aa3831eb465451bd998a1eb466151b98a6e32728dac53b03f922f611988bca36726fc3d6853719a90a3636e816f0519272e5cd87b7172d148e291851d248e129c4e551afa28e1e3c2cb9334a35733543db8cd0a343295460a8bd7171246561d58e849c27018c8ad41219c2604847f1464d8ef619328c9c57b0af232728c6c57f0e5545e60ab9010a2eb1834995440d881a18e4291517386ca03fc90851518d8645428b4c4ad0611459e047932ca2ab4b54113515383b2362c89251519ac61b6a8a6c75f0589450e25691428a3f468c28f440f881e01ba8a2c25d22621aca6e8c13b1ba1450e3af893ca1cf472c28e4f558bd23d5217fc3b9045e0e348a1913105fe1aca37dc6e921be1bbc87346e98dd21bec870513f82f245d289ac7131bfa1b82899cfcd1de20544808513184ba186412b512fa6fe1a72820c97b1c160b143678e0687030e041bf8a2a88b311242bd8851208211625dcc2a302124e6a5dbcbb90f5a2eda875c53b1b9518ae22480cd0c55416e82d8cf78f7a1eec6794c7798ee1ef43da87bb19ed419e2d3872aa0b731b43db8c7298ef31dc3d687b118dd31de63887b718ed412663a87b118d9410604a9134a06f16fc98e4ff7912225ec4a685fc9c7708cc71d4f359c16381a73ec59b1cbd39ce4de895092ef16fc4bb4e658afa15fc5154e638afe15e45104e3397d6335c9918a6e9c13494412d4df7806e41426e3c1791c1136a6256869c9ad7111430883f89ac708cc12e48fd8ef608bc47e42b38eb61dec6b182b31bd6382a6b1c5e90bda17ac15991d28cef19dc9c74d019a023cb45fb4d3782de4592680cf2d1a01050e0a1813b0045340619d8ba697a70ce46134b57976a31cc3968c5493c70f2434b86a3129527462ad9048939f0d9468046af854e0cc234ec6af0d3a0b124e6c4ad0a4d0b4600682d09397156c2578d368e9f0074257874e932b0044092832c815f02bc4ca49c58d4e44b24dfc53719ad26ee29b8cb093730ab448649b787f6148a4d9cae313631edc56e49af95ca26ae3d68ae290af215c20449a9a6862f7a187c30f12c61f9c14349a792e218b24d2c019001e04924d1c74b099d267e66d87b119c526769e98cd893374d9c164499986821db2010c3470041265605e802293230ab4011498d8f66338a390c0fd23d912ce39084b293171ab434d82c493130efc98449738d9e22da2eec5dd0e4649f2425c84b19c925b63d78ce292d716ac4b5417f8f9a05fa4b5c5a7158125a619d8bde92cb1ecc53049638efa46824a9c7b315ad25063d98ccc8bcf25c4965417f82fe179a3e6c17f0f9924fe0bf91b892730ce460d49358f721ebc66f492f8f72336a495c1f9087603ac11349298b6a2442492cb910fd232da490c10902162f4a488c3ad025a243e085943c9217162c5ba490987c2152ca0d49059ad6371a481c7ad19c523ee953934291f316d465948878f6e336a433c12d1b95218e3a5896090bf04b460d484b8f5a33823f5c59f1089099640188050f8a20ec13245358b6a14d22e3c39b1be1157629b88ce8a6b1b0406687e922ce399227ec5a9090a11243f480cd0d8e416a267d3a3238d130e31f877902de5144153928088b719144c543df9c1614fa1eec5bf06a60d648b2934912950f6e2df84a70b2e1de43c691470e720d4c1ac894b268e45921c7c61b07e105fe267838f0afe0f741ef845b139e16a40b88777108e21dc43387ff02fe0f6c2e39439132a2c6449488451122165c39389af12d612ea22dc4fd0d7605fc1ed839108b6133c1c7857f077a130c4e289090d9e1b2c4ca84f31296268c4b68938898705fc1de84fd07b6116c1c78535121e16ac4b485f30bee13cc4a589af12da26dc261888726ca258c4b8814c8a6b05fc27e86bb07b6133c1c7857f0b86241448389951096124c48589a289fb116c0bf855d0a6a171c1de8d631a8a252c73d874b121e26dc27e89628a6b0f6c0bf838f099e50e429a8ceb0ab22114987867f132a268c67489288a6b133c1c7857f02e20f7c1ee89cf0eee16a443388470ffe21dc0bf83db287226542ae84cf071e15fc1ef8b191252211444890370b2e1c9c4d784c3097614d432c89888abb0f6c0bf838f099e15742e38ceb1a8a15642df9281261e34e433f86990fd626544d18d1112511fae1c784cf1322267c67489248b8f273c49a838e8abb17c42fb83db02fe0e3ca1c878b1cfa510498787270aba165c33e82331096171c2d487ea909725ac1c747eb899e0e3c2bf817107be0f742e38777108e23e44d745c7899e0e3c2bf83df133226cc49784bb22f2))) (q (ReplayFast.packedGroup 6 0x4d0c4fd5231a34247aa546ca8d268627626acc6a31ab146863518f8d8cc21c527b8cf8d04e209b47b8467b8cf6114283cc0ef00de177a575c9f116322baa0f4c5df1316097412d8233242207a4162451f8a3e147232cc6590e2536f62fe8dbc8cf719ec1b84f8da0f209ac7c647598c6a1d6245ec28d117a076488051938a6e2e2459890f985263342820cc35189536de3ba8db69b0f00346c35033890a43e2374c7010dd12ee61bf8bb885a30b8416849cf8726273a6a3c60503a913161db84c49a7f0ebc69f479d8c7e1e7263bd05b1a8d319663b8c649e5b0c649d6438186ea0e024e2c39b13893926117843a8ed70efc3b54dfb8a624a0a69fc131206534ee1b08e48974b16c45d24c3b873a34ea545c7bd194d0f76074803e85670e8c612409b8566026c1ee8c79091232621eec2b307ba30fc1ee82b3013644245bc8291164e246e332924085a725ec61d42b387ba026c2428c350136121416983dd0b9217343da9109158e2e0466287c118220ce4096891b1c0a200c3fb8a8b149638341594a8b86f2515c0848b19151632c261dc39711fe17f42ad878f0d3e1e2c7058dbc85a730ec16983dd187f1eec6544c3b85a60f746c0814116f20a4459342d385a6026c24283dd186b1eec66142d3813612141ee82d3175b1ed46624a8b965a504c5e842d38136121416983dc93c70acc5c0495581d2065249fc109287923fe1cb85fd0f2118ae2428c4a87bb026c62584851879046e08d8c3b090a312208dc48d092630d204dc11b07ba1eec5cd83dd0f6a046c5ce87c107ba1ef408d809b15122de45cb8b5f074e15ec0968b811b9614dc5c4859707b62554446867f13fa33a457a43dd96da046e04d811b07ba18ac467c5c51eb518ae1ee87bb15c61f042df87bb1952309c5e98cc30b56471c402883b100e1f4c09680cd0c5643e43a5923287bb1ef43da83dd15ca1ef43da8d8119ea233c2cb888d09a5233e2bd87b50b5626fc2e788950e3b44443f48cc487bb1c7446784a70b2e0f6c42988ff12f61a7c1ee90410be6384247fc5ab0f8216fc6538c2517ce133c3a5862b197d233e38e87c10b7e0e948c9889b0a6e26ec64e8c150fd203343158339025a201c402874b0fa620ec9188306913716ac6e585cf025a22546fd8c1090a330948fa8cd08e3b2b7455f857b221a21449ed8597111a1c72428c5cf10a22b344aa88531107277c4678a9290a3225c3fb910b13be383438ec2911501046e08d8c3f013617145568f5b187a0ec43e0888317ee04b46e593d9189616ac2e28f5b0f822fdc8e388051076200c43085bf0c561d2c4b08bb51a7e0254428411b9136046c63a8d8109fa312a33cc5371b95046e61e85bf11360ec43bc809b0af619e40ba859f16420d3c30a811b118231b44bd904112aa1d3c38e845101162652460c5351895046e3e0811b27b2372c0968bf68cf31f042d5867927b22fdc5148853238e23ec5da46798af61f041d885ab1b96173c0968895222219e244dc09b1559220e04d8c3090d702dc69f4857825604ec0b480a911fd1d4681c8e0a8e5727545ba8a8a8cf32a543f48bee8c3b169c2d58aa484bf1ef45cb40c98af603220d4cb1916ea2bda04dc09b04be1eec5cd825f0b8a3d6c04d87bd0f76097c3e092cb0f4e2f4c6138cf30d96382c0d4855d85222d120d4cca90af606a40d589e304b629b40e781e711822fa212fc09b04be1ed45ce825f1b02026c12f81ab0f6a0f7c269c291168d0f7e3de87b507be12862d38cc487bf15ec5378cf5111a165c4df8cd70b9e220c885425f8136097c169cb8102820ace1488b2c84bf492404d85a704be1ef49658a3f194e1d843ad857f20821e2c1ed8ff7193a15745e3425fa492026c3de92cb0eb61d842bd85a70282097c5cb89fd15ea1e2c04e83db0e562e2212fc7a70d764b2c3ad87610f8215ec2d3841720821e2c7fb83db1a020d1c12f90f910d61f4c3fb889b0b9e14dc5eb8b7514a9097e3a58065018a188c095850d234214dc135906a82834b2c3ad87610f4e0f240bb839b035205044ad898b0f1e0a342cb8679220237ac169825e828306a41e4897b2476224430e894a813706ac6258c3d013605045148c730e622c520f2c5cf112e1fdc9f44141813617147ad809b187e416c0d4923b039e0acc29493d9028228a45fb81e51e5a23045da42b3813630fc82d85a70b9e225c3fb82b3145230fc5ba8bb4856706a40f282b283530f2405980ab01d206a20f2c39313c648ec12e81e503ce08c411983de8567026c62a8c3f14520e4c4f183c90e56025491d825d03ce032e119894a813706ac04d8c3c81930274395409b96da0acc2bd85c1175a28a46258c750b4e1b1c04d8bf7224e031487c886b0fa61fdc44d93e916ea173c3538bb5252a4f6204dc3b30eee28a40b8809b27b2165c429888d176a2c549f4837f0546134a04dc57b07661b1c3bb84490b4e05c44b784e30b8a173c4678895112e2ed446e8869108e1fdc429879b21f211ec24e8c550e961d4406480cb07f6147430084a10a9a026c49f841b10ad2eb682482b385662eb46254ff7872e1cec3c74bad879225ec4a5869f25961d844c793d90af6169c2e788970fee28a49f48b751fee2ed2361c10b17590ace3e092cb0f4e01943b086c307b6312c9ec87a70d7615ec2d385cf112a225c44c88690fee1fcc87c80c50c46) (q (ReplayFast.packedGroup 6 0x32460a8597228e246c608445996ea2c64581430f8722455c2fc86a704361c52185c3b5206e16ac2bd8cc3089212145d08529236a46cc1858b45163233a43fa867f222221a438a8711238e4a5c32f86bb0fce309c095847b0ebe26da185c4a7090a0e34309830b184e116472b430b845e0e341dc830f01d21a44102831506160c4c6b492210a412fb661482cb174d29ce5ba8b1914e52dfe3e48bec960b005407489c495eb2dd458c8b04936304b41d6893e90a31e0404d83b90af62dfc57a85bf0f6e26c498a87c10f4a1b546128e0b221204b41d690eb10a20f9c8e44b7f813640dc57ac78101361eb453789af15ea2d1c3458ce923792bd62d587ad0f020e348de848515ea1f2461491c708b3200c430845895eb12141c68beb26861fec432845895d716ac2e78d03112a2fac88887c9238e30a2562c49315890c3e1179185286244c4006830e917b1ec4533471d8f5a04863d88cf2813704845bc812101361c748838af51292167c2df89070f8222f45bf919315d606c45444aeb8af616ac57585ce96ff441c090848509262dfa883caf50e3a23dc04d4af581361c7409089cb036e48c45cd8b8113fa1cc457a4aeb912a225c88887f7238e2baa51dcb19091e510a38ec12116f215ec090871d0fd72e5c3d88b9c8e3b048404d81b1036e477c1c88b9d13fa2a2438e8af516321fd48888e5726ba2d7a38ec3b50b52216c5c485370e3a12145c0471d9b96340c0968b530f922d7a1c4c57b0afe28fa090c09b036e0e24090857b249e28ea1c4c121013606dc52041218fd6026c09083890e3a23dc92283ab175248ec04d4ba98b7e241c09691b910cf372c8838ca68e3b1fac655838987121c7404d81211752219c14988bd2465219e0d88adc8713026c38e85bf19d61aec09089490b3e1f044838ba907620e24433905924fb124c5245059943647d452a486781361c742df8ceb0d760e242d58ba90242219c24987c1117a303e5a18b190fea44448e38c0e90cf16fc483905905960ec43e088510526464c3a8c86716150b2e2df83bd0f4a1d843ad89490ac21d444c58233059541663e085bf120e22f41d885ab10a20a4c8c98d03160522f62df83bd0f4a1d843ad8ceb120e0e444c588bd28811c7604d87eb0e3a06c4572471d975204843f5809b18260ec438e88530f9226fc614812d1b96124c67a4ba98242026c5d488f78b7e33ac8f5869f12be23da5d4c09b03621fac572809b0fd62ea4609c1b714dd2ea62d5809b02421fac82c8ba90f92281e6148a07168d2ea62d5927b18262c145038ba8982716ac5ba87f522221fa48e38c12a4f70e449ae50598762026c09087eb10b6224435389bf20b249ec09692411b9549ee3e48c2897b32f640858e02a0b34cd48809058a4c31edc653412182421fac04d8cab0b7e0ef40db87c10f4a06c43a58a3f18162afc1d5812d1d0a3eb45e3412181360484930926b836226ca932cb450f6e2d0a930c09b0fd6048445485bf077a1e943a587c124a63eb61c58faca4a716ac9298be9099e309a929c5ab0f6e30942678be6915333d43db8cf88243026c09088a9036e06c49298ae2a4ab1214a2152538d162b1c67489de9153048404d88a9246248ca926c4851a0548ce0d88a80915306c44d743898b5622a2090c09b0fd604849298389036e0e2c9308a2f8b5630a45378a07a56a471a1c4d253249a16ac2df83bd036e33ac3d286bb0e9628bc40188070fee1f4c58c8a1b099e0e245034a2f8b56065c919412181361fac929925524ca28bc0db85c50b4249ac3bd85bf077a33ac8f587a50d46079c6ac80b3236e1c546e38120a4d716ac5378c29238e200c3fb8cf913ee335a517c1b7145d49961c58b4724c30d1488c4a2f876216ac9308a6f0b7e33ac8f586bb07ce286c8e3812d100e43ac3e98389145d49862d5819724c216fc67591eb0d46079c39f8d591fc6025408081830fea4444919c7e92465498661485ab238e200c4309241198a11246f786bb0e2219fc9365255a4a649342d585bf077a1e94918874b1616133c58152318b7e48c467552538f821f24926c1b714de1c7638e8beaa497340c920c48519891c765ba871d0fe923661c18c1c913714dc46c47eb91361ec4653809b249606c41c8889b157e49342e6924f193a1fac593935d1816395c40187f71aa649023f5cc9d013616a43f588910d4e28fc3888715021618dc9298c0b1cae200c3fb94530c022f1c04a8e24a4a71e5c04d87c922021b82927d24f0135493644d809b249606c455f85a9249e327429b85cf249a2252927c1b1157e214c5e381b7147e4d0c3fa924da2221fa464c524b8f5a226c65450eb891e43aa44dc89b0f62026c0d88add09fa32fa8c6c5371a0534be9538e569137226c0db809a974334bc6e587c9025a309a44dc09b0362226c4d5c5a91356277c563848517424f6c5668d03019246345498a81012a1a9c7124ba18722216c2cb8ba11501246e33f8ce891370ecc2d487ad0eee026c0b984fd1986292c1c8924d1376226c2478c7f12362cb458c87f52222395c925489b9a06226c3e48bd0a49b0e44429885b17a22cb49a1837f045a1f541a882a324974d746084a438afe15dc52089491485491665587c1181549060db8a3ea47706c455f4a2f836e28ba919ccc5158e471c3e08c1096a314dc5984ac98b4e16a456449fb96a2) (ReplayFast.packedGroup 6 0x2ede3bd83931a5208c41e182a702ee37ac5db82ef0e6e1cfc6b089710d9e350a5dbc11d022a33ec06b862293430e341178285134208146b44ba9a68628a2545c9df16ea2a4a521c9a914b917be1ce843b0da208dc70841138226341c2f749b7816e0d040ec91251b1608c46ee807703fe4b7a483c4851971233e3b589fc9153504c428ca1b0b9230522e5c4571d41172643c85310af6128624f912287bf14c49b843dda8062fda159cae504d22a843a9902282330a2406e83dc81370acc08c809b1b0216fc98e83af951630f2159c1b1036e0ebc08c8abf0232290c1599261248a0eb46558ba919510ebe15981190f62329a159c1b702320acc04d903719550ace0d885a90566026c08c83af0b9617343d68abf147e32a46058391061e471c0969157164e200c19983830fee515c09f885319390ebe04d811926b22afa159c09b206e04640d88cab036e0e242d487ad19522afc1da93591816471c09688031b961fdc8dc8853027f28fc5ba8bc682330acc08c8485092632fa08cc09b07be0acc2e685c902320f1406f9199027204fc1d78c3b035640dc16543afa06e233a159c11901360f7c1d783c501be466409581ab224e15ec2e287d318ee4b2c3d388510eb626f44838b4305663fdc33f8cbf19d2299a159c7d325961d2c63682b3184a299c7428be687bf06c408c43af8232026c0d581b1206e0ebc1ef88cf094240dc53790370af62c643fb88970b9e02742bd8cc5283e419c674867f0e2205b433cc6cd131d0f7e3da8a290b5215ec58c87f7112e173c29d87b5047a19e21d7c3c501be466409f8139035606c481b83af115226ec81b85c507be3d6a454d0370b8a2c5c61d8f5a875f0f1406f9199027e04e409581ab0362449c81b88a90f5a1ed411785df18760a144db8bf9224a07b41d78bb726860cdc151904d0fe937e60ef82288d5f19dc35784509b7b169c2d48c4c98fb02040774c3b8bbe27122f7c5ef16412fb61a291568da31b4493949bb968e22a63da8b148f8f2d1c3d88b428e3b1c744544757968e1eb45a2430b877e4822090c12b0ead046604d85c5024226ec08c85bf078e40dc7f287a518ee1b5436b8c3a823304843e98119137604843a8809b0b561f1c3da857b0b8a3d6c1ce834f0d260c2c4df82af283d1f1e04d85ab0af617147ad839d069e1a4c3e3862b0b9d1f1e29d93d918660abe708816d8da2196208cc1210fa626ec0908751112a444404d85ab238e2fb41d381a1018a1ed444c87f3112e21840ba85c51eb630a43bc839d16420d3c1df867f0d3e331463e82af012a0dc41968235020217bc4df811917d60cec3e3816c97db312c24285c51eb60d3c33f889710c215ec9368c4a841308241444ac5890a2b125d0c22f11e92d4619c8aa090af0efc0ba8399045e02dc896913112c622dc3f38df88d5f08dc1434119873a167c1df8175054e081c92d81191cbe1e2c256875f1b79046615383bf0da21d9c14486af065203741998856822704640898af581b203740114aed83f21f3e3e7843a9457167c1a782fd11fd26461df8175045e00544868aed01b203744c842078ef205d41ce83bf054e0dc411a925b040e08142fe8ddd1e99281e05b89c48bdf17bc39c873301ba08143f382889377048461849b794561eb451649078f7a312c58a8d111451226e58c8b4290a30f1c2df93150daa252c3d2875b0dae0e6c4c58cfc8fa717148248e3f0f7a33d23a8cae50f6a2ab233ccc4b162a28a46198ce90bf3199499942cb8af60b2c42985f914de19e458c8b1722162cd22fcc7b5162a28a462585f918a90b2e2bd82cb14de2bd433cc7f7112e0c2e92085ce85971ed45148bb5249a312a090c1b7024108ae2d5889a8243026c090822b13660c2c57285bf120e4f6c16545f9890a0322165cadd13be443456391091a22340c54082cb15250c2e3cb91e0845740dc4d58ae4824321442bd809b024208ac45e8a6f0b7e1f045258485117a29bc5368a1b120e0eb482c422ba06e29b4537839122ae0c3c2d583b90af627b49ac8a1b1cae444444a822b10a6295429b8a4b060712142e7422b876a286c0968e57100a20ec40387d310121ddc19985ab02e628341be84cf05461e641a88303045607b45258285018a40ca090c85101360c2c09085f90ea219e248dc8952222471c61246798b56026c1dc857b24f6246c50386790b7e241c67587a50daa382c8848ff70cfe26dc2e78b5119d226ea4dbc895112e44443fb91c716322c2a3a8c09b0bf216ac2bd875112362fb433c91c70596214c8888cf5137e225424985ce923716ac9a187f52222471c6148c250b7e241c249918d182919e62bd8beb17ce2e9c2df8907092604b41d6867917ad1d4611783b907220f6419987c10f92005406e80e906e6095c48681cf0542475a2fcc3b907220f64199857b0f6217e49ac8c248bf3395c0968803100a1fdc3f98b7517ce214c6688537280104862d583b9024222a42df93150f821e9436a874b1c16494c2fc926516321fd488891c7184d17e61c5822f03ce185c12c430b8b5640dc18585f9061e197e1c8935d140d17e681b8cf8861716ac1858391061e4d642fc88530cbe12145968b190fea4444348d1c71821197e1da85ab0af6197c58c80c90fea3ea460a465f96a21d422fcc5ab0af611643fa9111238e2c2c2fc8485182117e62d59111238e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4924965874b0f4e1b3c36589190af607943b7830b072e22a42d288c9090a173c44b87f703522ea450148c996c6287c5d5890317dd07969e8857b0eba25c43c58ff711521694625848503c922a662285a7115118763d386cf0d964b2c35388911a0e263c38d895f0e8d04f60e182f70362026c965874b0f4e1b3c36586bb1232170c0bb877b0af617149e890410b4e12142e78895112e226443488370fee1fcc81980c50c4604ac0d593e9027a35446b2876f17ee114438d87231876353c5da85a10726187491a82ea8c3b0e4c095833302d20764735413d8f4e1b2c9658971027a04dc2ef8d5917522ed2185c7a70d96246496583c902ee1dec38d872311220dc411d8d4d19710c0e1c6911885ef0c0c48383950616167c1a78b2110a60bda185c09b03860c0c4838995036e1874369862d0a6216941ca81750ef615ec5569041025e12142e78dcb112a0eb48888bf716f60c2c1538d9b018a08d44649275241d187604d83030c3a26560db8c5e920f026c0e18303036e317c48385a5132a1874316874b176a2fdc2678aac932b06dc22a8993829214c42e2896b873a25ec0db8d01068e3ff42a3854b1c221b3c32c461d836e1872483c1b718be14c42d2857b120e1b4c31688e10e9641045568485025e173c44a911110fe2dec27d80c508f20a241929016920f0f0c0ba877b0c3a38344bd839d069e1a7c43ece7b0d9e264c708878b12c63cac4ca823a8c3b14c42bd8b6d20822dfc55643038386171418185e1037d0c0e30e81c30b8a0c0c0df4455826204bc54a430381360c0c68b8751059614c42d283330af621f424285cf112a225c88887f708aa2a2a43ec87d158d240e098919490fb292c0978903075a471ca1d8e031006042c3fb8bcb10b621f2481cb9f11962d623a8c3910e5725ec98e86d30c5a1564173862b8cb61c4a22ac5310b4a471c3f48b491a0627c2181c09b06061d4422a86d30c5a4a046b28d3c88ab14c42d2857b08aa12145258ac717a20424465945316b10c0e3a883028c3b070c04d85c50c3a1f240df461d8af618ac93d861d27a222a439588e192f61b4c98e89a70ab21a7c6d1870c9153288c5d7924d188921f60848b1915f521464bd88450d4e224440fc14d12be25c2315c81f0c551cae39585cf090a287c5528bab11962d8a395c895112e44443fb872b115e0ec44f98b75169518ae30e8bb527a218ac6818a28903f15ec3a8830310a212145258ac717a22dd408488cb0fea1fe488887f316f60f7c062833322322e041ab881e90a314c42d284550b9e1b4c44a889722221fdc5458b7b018a1cc640f88c9142d0c0e2bd896b196e290c3fb8897060650bc670873114b91d462bd838d17f2446419982cb0a6211542428a4b158e04bc5e88109119638bc5c144558a6216942e78895112e44443fb845515161fa432fcb5316ea27f222ac5310b4a292c5468d03115e0ec45a642cb95a6290c9538924856704c43a98e668387070c0d581c3056606dc63a42b38136070c2bd81b70ea24f4462f812f076a18ac6e541c38566026c0e184551152169429881b105950ace2e281bf0136070c22a887d056650a422a8a6f0cbe2b92159c09b0a6250a422a85c511c2214c3e48547141209a43b682b32046352c3a9885110052386298857b11c2173c2428a4b072215ec22c87f5222220dc6a58a931a7e4d7455048e1912a225c88887f71a962a2a43ecc5f19c60e4459c8ad314ba2c643fa91111cae4d7460d445589fa1152425ca6d0f5a29ba22ac757087250a461589af0b8a3d6c22a884b0f9228ba425c7ad1a964ad453644558a6215ec22a8a6f24962faa22ac7ad076a29b4a1d8be88873240c425430f8e5a4e920e1c09b061e22a427e888d0b2e224439386a7069e06c40e18a2d18b2042c3158dfa838716942bd8777145231540b8810b038637ec9948455087221f2454c1b118bd13f62e283b783623d6a187caeb0d4e0d3c04d85c509fa06fc4468597013617142a393d311522b94353888d0b2e224404d94290af604bc1db8149203a0c3c5b09111112a173c22b87151e42183c05983f8876f04bc44685970d4e0d3c1cd8b05076e1f241ec833311c229645008a110762043470148e1825e23841a483b128ae2e2a470c12f28762f62454c6a7069e26ac4488727111a165c353834f1a96200c40488e10e221aec93889070f9222a2483cd4b100621e42bd890714aa4e9450649079a96200c1da857b287617245eb44fd98be1a9c1a7888d0b2e4f4ca14857b061e13f45308ad717260ec44838dcb1a0604b45f087c9183d13f65698b9109fa32da575c09b15d52dfe09783b1090a372a5b0d1c716c222ba575caeb16fe29b4615c5c5182706dc7ad4b7f935e2bac425812f0a6217147ad94290af62dfc24291bc96ff372c68183b5075a2dfc6154aeb935e240c3d691bd0a6217147ad857b090a2bac6094f4d86720c1a743c97b134e1a7c8a34e3fa50250da53cc85314f12b2e4ee84a11595362e1e58c30920b241413d823b1973354431140bd8022003c05e803e949f121465c4a0987164d740a44921924228240868a4e976f07645db4d43890a49f2683c89112f64b2c3d3863f0bf933ee3bd83c701c608bc1c9881f241a03646b485df232236ca65cc493196930ee9a18e87075627ca5fcc22f071a0ef43bd86d31776205c3d185dd11f9) (q (ReplayFast.packedGroup 6 0x1d744b8878b1fed0e26084810b17810d263678e7a82ff0ffc200817e85ef1b4c39842cba54e354a064c0c9004206dc6c040cf85961fd2064c0c9004206c46c040c9819e0322157c3570875033e0108389019e28fc55f82af10a632ac2988d4b1006327443c84a0855f32ac1da813da8762f1a067d1c11955032604d8c9f004303240d5809b027a00843de8cdb0f7a15ec56e91091749032609e80210f7a15ec06482af019d0b560988e66855f14c42d287bd0796171463b8a6710a6334488587f7112e44242e740cf8a6216945338be72212340a064c09b027a00843de8cda8043026c09e82d505ee03240108531069e1a7c590924912f6171415788531ada17f43678e7b029209a46e28dc1019e123c242865918fd033e29885a50af62e942e78ac7019e2b32157c0210a6216941ce92491c1a25ec1a4848f090a31fc5638bd1165a0e9c097833b1c0604341488cb1055e2e021a4c0210a624924706857b0b8a2e945408291151223840a4826912d500861a7869f073a49244bd83cb0af62b4c1d38cb7090a0d249e98e110d9e39ec0a48c1b10a624e401043498b56372c2e7812d112a0bfe60d911111c22492064c2f705aa04f404d897b1b161e9c96589190d9e03242d285310c3a0bfc1cb85fd0f1e1a7c3c5897106150bfe2bd82ff0b9e12144f1431b85222e0217fc8970fee116432f829113d903263d386cf12f6297465b861d0b4e121459c8ce9019219fc4c78cc885ef0bfc0d582f685ff0b5409e87b50af6026c5378ce30b4a14c492085cf1a06225c5f587f710a6442c66b42f7827a0bdc2428bac85ef026c09e87b50af6338c5d28ae485ab0b540d5809b027a1eec17b848518690bde2bd8ce1174a2b8a16ac13d0f76026c7ca8d8b19c214c42d287a70d761eec1e5857b14da410424285cf1a06225444b889917d221a43fb87f32066503c8858b19018a025466a8b450c462edc09580ef17a64e7a0e1d2a7284906a619d88b0827b04f40d5811a827b070c04d82d5063604f451484930af60bfc2d285310b9e225c3fb887903522c642508853161d04f618d81c3027a15ec04d8a2718ba2c4c2d2853105ed0c6e16a81c3023604f404d831b092628a42bd87d312b6165c9ea8c5f0b4a173c44b88790942315218dc1c3027a31b217bcb190fee225c17b42d5838604f482d42cb90fe399a147c8bd14dd070e0d8811b859606dc556813d03860b2c1a481b7069e2c8430a867f073a05d43bd857b013616ac48386b70cea19c408d849318be14c409785cf1b96225444b83a10762444443f88610f460dc45bd874b018a13dc2aa845d012a0cb416a831b051e2db208dcc5d023604bc29885ab0ef615ec2e78dcb112a246c1d083b1222246a41b88b6b16f60c6c895490783860b2c1a481b70af6026c4838493069e1a6c5908615073a05d49e88c5f025e372c1d083b1075a2db45fb822f1cf61b5c8e94907827a0b2c1a481b70136317459087270af6046c05b832d020204bc2988dcb1bf60ec41d68c5316d626445fa48a99b06489a1a4c2cb027a0cfe2e281b718ed0bde08d85ce8597070c09e85c505ee0b2c0df42ff9622344462242cb81360b2c19f82ff13be124c2bd83490b4a14c42e788970fee21e45398b19094229e21a4ca7b1a222b0217fc2ff15a10cfe04d82cb0af616ac19f8531025e22a424985cf1b96225c1a483ad0fee0e44483935d1435241e2bd8b1908b2433c44148a981360b2c19f8907090a16ac6a188a90f92303a454c8a9132b0ccc68b49078a6216ac1c8857b0b9e4d7448d488390a62cc219fc09b05960cfc59c8a5d1a2232da19fc5ab0af6296c59b8ec716321fdc44b8a4f0b9d0b2e2bd82cb15a6169429882ff0926173c44b8879067e214c4ef84a115990cfe298857b0b4a220a17fcac513ba14c42d2857b0b9e340c44b8a9110f2214c56542cb9a2e0ccc2bd85ab059614c409782ff0926173c6e58895112e0d241d883ad22221fdc5bd80c5067e241c4298a1b28ae3052483ca1b1a062e9a19fc33f002a197a17fc57b1a2e0b2c17f83331a860d14454c48511521fe43f983df02122f3a17fc12f0a6216ac2e78dcb112a225c1d883ad22221fdc5bd80c5184a0cfc00a89fa859715ec17f84930595240e47d8248859716ac52e82cb183609241d6812d1006372c3fb93d310a626a2165ca5d1a2e0cfc5ef8d0327a6165c9b2930f05961ce43998d39137a351217fcec714b615ec52785ab0b9e340c44a8bdd22221f248e38c1a85ef04f40e18c3105ee026c0f292651366442409785310b4a15ec2e78dcb112e0eb43fb8b1914361f2417f88c98f6e29b2454c493090a15ec6a18b75179d0bde04d81e5077a1dec88482f685ff1fdc5338b7517cd0bde4d9812f0a6216942bd8dcb0b9e0d241d883ad112a225c4e591110fee184c5bd80c513420bfc6e68a1a83cb221c67041c3827a070c0db87d28387026c09e871d03ca50a40e1899f1152124c67a91e109260bda454c57b1152173c44b87f714de2c643e348a98af6478409783b51b95070e09e91e1013604f438e81e50386026c38e8493133e0bdc67a45c9821246b217bcd4b10060ed42bd8a670b9250ec668885317cd0796298899e838750a44cf91e10af604bc2e78dcb112a0ec41da83ad22222dec0628c29002a1faa09ec13d03860bdc30e809b03860bdc0d893d1027a) (ReplayFast.packedGroup 6 0x2c841a787390e661a4c162865b14864d4473787128077098401d81131bae0d1c590834f266a017c332870b1cb6153481f90a304823ccc0c580e91f763de408682711709044e93d811287ff25ec1a483fe8227044c6334459876a1602089c11304c2259c0fc84590eee117c06f8a310da210ec89386cd06ae4df459e8e011c222f8c5318cbb1942336448d8cce8b03444446e8a77252e0314095932f1c52284222cc45912cd117e08981be859319e4388411392ce4db413088e103562b6c1df81f908b2044c22f8b3d05922f8a22fc39d0fc24754020919b22024cd491382ad07aa0cc2164c3770b3e2b6465d8ca1199e16dc224810d0b022c841a788670e4e19fc401883110c20b24120845e82270e742cf811312aa17ba22cc45904c1219e0d0819f018a04ac43349a181622a2a4cac6931c21259e6338b9505222cf2130c26119cd177619b8c2084c309840d885dc84c32cf456c85dd12ce268413081b71842298c72b88030fee354c4298cce84c309846774967934217741308cef17c606dc1be8c2114c6395c4b3810910061fdc4ca49a79aa62c6464d49a18bba0984527935919dd2656120818084c309842ee83451a2d09861308a17132a2f8c6338ad90b364d943938949036e298c6108a79100620c45dc4995932a49ec0f949958bba24060db8a628bbb285c6334261967a285c13089db134217741de89a7132a240419b8c08920304241c18995192e30242da82a3238e200c3fb8831120206024cac5890d0e265460685bf075a04b498d8e84934f269c55e49db978a1a1c5e649a1942e49ec2eec9f11871098650b85dd13b609844f58a25147a28641de89a1148e16d4267874b1a8a1e9436a8559261e4f2c9b249eb942e177413089db036e2fcc94c8c47052616d45b484cf0e9650da4edd3cd1761177655481b713b5098650b89eb14c61f041e1877902ea0e7494c834f164250dc17e861504c21ccc6c689570bba0a1a4f5c9f9036e27ac61c4981951a260434c86ab0e6626f473d4a998a66322254ac397243d2a461cb8dd5228e4da48ce4a8d9a5a26044c787390dae39ea545c46d07de1134011495192a21a643558e731c1625f639a897c92a3166ca0c8d2d1cfa1cec36b895091f316c447c49f9852627e253ccc211a2a3362539c6990d5625c2530c37104f20cc2527c29317290b0e0b8837702120b0a4d5c52d28ad26864d089aa945f22bc5174a43868e00ec1144a419baa1e92517cc171bb232ca50bcce7052e2cf2508c3bf15d900ee1ce859f260e00ea4d4c9a919cd187630e814d151d28266108e71199d28067108c0c903f22342cb82b511224404353881e93f70d744c9c365055638f24a6c91919dd0b9e1ce8b21266a25ec316931d0ab20b9a22cc8e119dd0ffe4bd898f07761a7c4c9878a85a72534169414d92f611640a6876307fd27c63438c4693d72da429a8c468587162404e942d0ff220cc3ea833505464d3c161484d873608bc12c912d078e1dec07181e7109a1b5c36a8db10ac2397a4dcc48724d926ae4fc829313d526a665d85351729269e53e8687158526565948cb3132a30324d0c9a105261a1c5be49a1965214d45784373845e0e6c1e3801501d203741b99131225a258c4de8d392351267e705897c932b4f3c58c499392e23d8a4c8c0a509aa1e324b5c5ad263d05be8b287a5258618fc0b7876f0a024d2249cc3971be11c3631c870c923705c47468729893e1ca2483c58d09c122f62dd83c313ca459448a875d0ec61b2c38a9175058922c63658970914325c44f245558aaa104244cd3e523621c5243ec2a32089219e36883bf03f24cbc21d86cd06ca0d5c173833090271e2c8a347959b461c523c7ce2116311a1e2c48687013a2c6445f886e89870f243d392cb02ee40e46d8814109851cc62c4940e8cbf08bc0fd827f26fe177a32cc39b0d5a183c3ca45c987361ab467e4557845e0efc4dc420b8022003c10545558c82234414480dd0825146e00780e4863b0c746c64401827a03241c4897b0b3e100447f84eb8d9e18aa200c021019204f41c484012492026c64f8485132510061a7869f1c1a167c4bd839d02ea1dec1e184591d0e21f21c4c0210a3604fe0db813d804204f41d78021147e0324010809b0aaa1e9c36785c9027e0e241cb82f6871315fc64f8531181604c42508bc6827f172404d855501924b2c22d874b0f4e1b2c367857f02e200842e284010eba327c09f861d0f16169429887f50fee1ffc4c7887f112e151c09183890b9e3f0c7ec84eb11423272275cd9f025613ac311855701d211bc78c8247163d172609e857b8042146a2aac13d1861146e61f8c3c89ef14c4185c12f09250bde965830b0edd04f604d81b100420bdc51f857f193e14c455f812f027a302c1d68866827b026c0108c9f019204f40d88abf0a6228fc2bf84f70f922f1a27bc12f132a124a17bc021147e032409e8d1724f60d142bf80c91a2e0ccc04d81b100421d4417b8531090a124c5e342f795762ddc64a8bc327161fa209ec1b1027a1784064413d8136008464f813d05ed128619b8492827b290451f8abf075a04f217bc09b0042032417b8c9e892717245ba42f7957e302c51f8a41178e32a409f88cb24c21fd45bc91110a360bda247c60b10251216098812f153111664bd88ff069317a41a4440192f61e9c96586cf07ff))) (q (ReplayFast.packedGroup 6 0x169c41887f7112e173c24489131865033e06790ce908b188c06bc4ed01ad20d631f83c902ee2412418cc5518e627dc514456988ee343227ec4fd072e06c42b480c88ae315c46c747c7872e4dec70087c68b93042c6fd426784ce20c43dd85c900422f22418c83104ce20d43de8be70f2b4b2c2cd89310e1a1a9438d87950e8d20d613385dc9063099c3da8bea8e73494448b40db81b64a92133c267035604f2133c739106220d454a87bd04cd20d6418814d105d20c63da8b9c905f1eec5cd481f81760e4c96587a70c7e454240bd455210e1c5411986370dc11ce60d5813d0e720f2c3efc3970ad11f163dc8a668e731ce467b4763879631da3a8c3e501ad1ce635383890d8302ec3548e248d4f1eec2ae465f812a0aca09bc13709d918ae1a089468a7f170c3bd81772316113422583ed1c160fbc29f461d8d8233122eec7bb17d1172609e9249019115a690f8e010fa515662bf857914a9155e3dd8a6c86fb495458c42678f762e62060c6a90181066e0b9812d04ca066c13582672609069e2db8777076208b41be8b190fea444446e81a7252e29dc150812b06561d2c138879a8a3724647ad44c3a5960f163b1875d06c719b415942e792ae0a1a16ac2a30eee395c17388028567467c1f6888484c30d54678414f8026003c0a7425980c6465c02742079de643542118ee4817b01041fa407d8022146a03cc07d00f2008a01dc03b26f602f2101ca9919b1044e07a9206817b02f40d88112830b02cc6a441138076044c0ec80bd02ee0e6c81c82030d4e22444458e25118e1cd46f581850589080e089803b017a130c8c441858cb603b4a2c8712817b044c05e803b073607641a283d9282e3d4c1af8735224a262c0768fe925bd044681c86a7040e2242065c35f019502f601d8113030a06fc0ec80b7065a02f41a78b21022223d434d83630bfa484403b820325bd061608987c9037e044c4db803a828315842b48a41102d044e08981b117c606142ee811302820ee401d822f036e298c61082a319422b642c49357278906160a0803b002a037406c8d690aae008c117839b0bbe076c12b41418226061412c8be3007609842ee8b951202447c01d81b119de1ddc42285770d4e0e6c15982a302810ace2bb8a9d14022dd2130c8450ab20e6c35391af112248c41de8d24830b00ec089839b030a0964353885b112246bc88086e11ab5096608981b104c1061601d81130362214413041138076044c0c28a07037e2714117839b1ae6037c1e286cd050a197c2e49204830b46240c28113078e00ec117839b0ef206fc06f85c312b906160899189007608bc0ba839b16360f1c8e9414182120dfc0b89313030a073c3fa92f704b1044e6338be3022600ec0a08e0d1122223439385971412298a0a0c113068e0cec01d82b305aa443c56c895b0b2e00ec0918a51037e05042a38fbb0b0337844ce42f78102089a16acf6f056706ac130c26115b1044e08982b305aa2f8c5ca879700761a9c1cd8891111a46bc53185970212048c8808d7b19761b842a68e5b0d8e3f6a16ac2d5022600ec17b861d17c90bde0898cef103e00ea16ac1131ede0ace706803a8227044c633426193523282089cce7052a2e5201dc26100760e5c7008113167905962d782b2823332f48e341138076046442981b10f9206dc0b28ad9022630820b2c03b04c205941698cee82cb00ec08c81b70f9206c44298ad914c6269c9538a7882330464633414d829a0bda08cc119007609841bb88530b0218ac6eb8ccf0356298c4d3810b0fea1fe4148887f0fe62e5406f83c505aa4664095945702ca396c038866501de355438a42d598424b3466c85af05a918ae2c0811900760e5c1308779035634a46508a63163218ac89380df1a9a09ec34987108c571ffc01d8853199e05c43bb8cd90b5e127c44f8cba8b0300ec08c82610b0233bc17bc3970f4e0b4c36782f68b0300ec130814d19dd081e38887350fcd0466633803b04c20464103862b1842214c2c041138226298a315cd7f10a62b6467782d314c628bc95389a6840f0a4401d8261172a2c8439d87350fce0d3c315878a823306fc148803b04c22c8439d8735172a0efc10387e70cf20462386c6a512f638044c783530d9e1c343d146d18b2e1e3438887390e661f9a33cc0d9267917be1aa8e9288bf371c05842c99be60f543d2403b80762cf2089cd2f134d017e95392968077117c130803b28720e440d88113036e0b242cb87910e4e17bc02f8a0b151e2f1495f8be480bf017c5318bb9105e20d488887d51cae2c6455e405f94ca017c8a08bb88bdf165c987869307221e4427583ba859306dca1c81b1059233bc2c0ca63134e1fd48888e5715b10b260db812303624ebca1c8d170ea20ccc47b8a63159e05241c189a705921f541518b9514a208b41d58d8906a1117e0898c2080772cf401d8be285932f545ed93b5118500ee633845f0076044c13083470b0230841d185ef01be298c33c87770586328435286d1059119e64a685ef85222e522c0c33b024629446c98c2107460a8c53189ad199d117e01d81be85cf0df4418930b0f89017e5328b19194900ee59e8be304c2044c1a381ab0076017c590834f0e721ccc34982c50cb64e9a02fc2e716421c9c6778c6715b2333c610810d1cae4c0c3ef403b80762ec41488b4e8077098408983470076) (q (ReplayFast.packedGroup 6 0x6dc7ad89270da64c7411a80b91bba37cc38980dd256e11040774209856a0b9409f403f807e0e2401f82b5027e0e5c0648209054e0f1c0a0925b145604f2104c03f0192026c15a813f027a28ac94c8e3e807f0ad409f85c5007e0b9463b403f856a04fc1cb87fd0b361a6447f8235051a06dc05c87d3007e1b5c06e8208851b0ad409f85c5051a0b940df47df984a1edc61347c788d603ba226c14909d908d611a80d9089a02b4049476181ba264a12fc0b504bd1cee342886e8e6b0c2438a4691a2de4a6a33ac4212179198e7818ebf09e23b9a315c55b2521180603d8df88bfb32bc0858a488af300dc95b4537a02213c485842f58cba198c162428d83620a32172c38b17d90a361468401056a04fc14680df0b8a146c1cb86a523aa1cec39a87e71c2e0a24387863d0bf90a362e2828d18ed0b3e117839323210a360d587df0279097e01b80ee83fb08d478841659a123afa09fc2e50f9209d409b80db05ca1804097853109c6052409f83890bc21db43d68165036e212c2bf84e30b8a0f842a581fd20461d5c3a98cc482cb0ec445788050fa2200c09781730a62169427185c50a8e14dc6e28579093e34340b282f5105a11bc662424f87c2152a09fc0db04ea04dc172885304be04fc06482750a6204dc0db8760827f138c2e288530a8e0524300813f0ef20e2c2cd87fd26f64d9434c83bd0a6204bc6e183b1115e20143f9838b22320ccc167816b06e201c4127828c8c0318042f089ae8c031804a1c85e123c118060108abe8b3f09ac7fa42e585ca09d409b80db0c0217140df859f080214c4493810107a62222300c6010c561002300c59f07621004347860118aa14c409794071b9622bc40287d1100605cc2d2849f1a1a38ac2378c4a8c031a3c639459f905e1002172d05b05ca4dec29f42e5a0b61f4c06d85c5037e0e5c13a813701b605d42cf843916420d3c39d873505ca0f0c4bf824f0cea0cb473d82df15210b96271885316420e5c0a483b105ca14fe01083ae85cb1f8405c810105ca138c2e2854727a616940978e031e423fb41e98241162910e656e87bd15590a366a680ee84eb14fc146827504be178421c453f84ea0a3429f86910c021a443db8ce08237114c08d4691836e4dec09e453f81b609d429f84530796046a29fc13704ea0a3429f86010f6e0a4c59d4601910e337229fcc9f10a6166c9b28727036e14fc59c85c5133a0a4c3008cc68a7f296c14989e8851b09d429f81b7026e0a343e488230d211eb661487ad184d1a4604d9439102e1a44425857f07c207f48da875723791a4604d94390d211d5e2d587e909122002348c84b0eae1a4440187f71aa614de66a87ad19ad0a3609b809b036e0e2c14688350f8e14dc4df87b119a120d63b087c790a61c723b0c38b0e3a0a3c2cd87c70f221c9c87c86018216354c3fc887b09810a3604d81b7077a16fc49987c1261a1e941468761089619c434888030fee1804418c8c914cd18062bf86012356467c04a80bb285a4992348c5ab0fd21a42300cd530c02499404a91508a7f09d406d809b0a7e50e44d78823813616fc67591eb100f1a847c6453f9366026c2cd894923c109d613a80210a7e09d464f453f84ea026a28fc7850a3d09d613a853f100e1eec3478ce0900f317c13ac8350a7e04dc13a868f0b8a3d6c41186a70d1e41042d587e9100644443fb8895100d208e1c990870176356406548078d1e399441883e11866122429d85ce8ad7455438942f58af247d213ac68f0b8a3d6c2b587c110ba4104353868f17ee2c54a0393d90fd2444444a880710462024066822d072a1a3c1d885ab02e6173c24487e1020231cc3ba838506a230cc0968e0305ea09d433291dc902f0e4c3548816906b14fc06d882f8d1e1faa40fc35f06a6421a3f5caad0f762b8a3ebc57d0afe2782315c5c50c551e8e37086370e2915ae2df877b072a1f8405c81751c761aa484389171ab2273c705835f05ca15ac6b086cf0f511b6e3f488030fee061a315c85d037d14fe09b80db0a7e336c2e4c7bd18bd14fe29f809b0b8a31dc2b4d37b082d14fe2e28c770f7a2ab429f88c1075d14fe9bd8293162913f605d8e2489870f0c36d87a2826f04dc5a942e1893e04bc29b85790b5605cc24685cf1b96225444b834d222221fc416856916f5097ea1c813e826f036c12f81370f9206dc09e9439151216ac4fe857f17362e045af812d075a50f40858b8907c247645b984891b9504de4e587eb10a606dc4fe813d0afe4dec2cd894926ca1c9c1708b89172204dc5c042e1970e2bcc5c78e8b1aa5097e170825f16d90b86200868f05af20bc5b642678f6e2fa206dc1b101b6099c5da422397d61ec45f3414d97d61eb45f4411587fa42c201ac223006a4eea06dc4fd04ce06ac09e80db022a207a09bc48d0b9104560d586c10279036e0d5813d0362171408a82d701b606ac09e814d026e02c4261414d835604f40a681b10c564f4473190410f4e4b2c2d386cb12e220c43fb88970b9e12241f18c32822b06ac09e81b10b8a045416bca9518ed045603281ab027a06c42e1877b02ee17140a6904117ee1e9c96586cb0d9e1f5c2ca853f106a35943b78d4f0e36242417082d7022a04744228e7904411f5e965874b0f4e1b2c2d381ab036204f41e493d910a2252c62a883118be127c3eb4851835606c4514857f0d42) (ReplayFast.packedGroup 6 0x28a20b3c5c518ee14fc9bd8a671686059c6128981197e171463b83c70b4a14ac1be83af0b36334447587270f1a1e443558a7323521e944de856303990df62bf837c827f2a943438a74821f043c1d8927b027d0f162d285311a061234563413f821e04fc06d803f1062272c133857f119649aa1d8c13f01b600fc1d8813704ce04f49bd8be705262c0a133c26717cd0ec608780db007e06c41d8857f02ce2a844658b5e87630c3c4fe813d26f6299c14989ec861f1f7c41881678afe059a087c03f021e1ef4514813f0b4a14c45da8d03091a312a157c48d1a05043e08780db033b15a429f41678a62116a087d05b01b700fc06d810f287204f2087c16701b600fc087838d045e421c09e410f82ce036c01f8531021e212c2bf80bf029a2dd4084845b0fea1fe43d691110fe606c44d78b7b07be031419982af22ad043e09e8531123218b4369874b0e261c4405f86390cda1d740878a0d152604bc2bf80bf174e09241d68803033a372a087c5310b4a043c2678a1b1822340c24486651801059e06d803f02ce04f4104c38d01761aa448b87dd0e2a086c1ec416781b604fc01f8531027a06c40b38a0d026e2a4c2bf83b1025e372c4578803033b1fdc1e2416781b604fc261812f007e04f4a1c85310b4a082418789fd1a062dd408484930fea1fe419991110fe606740b38b81018a01c424480ef16e602d444a86651a650c3e06d803f027a50e410485310762232c4578a6d100621e4525830f0eae29541f08a34898700fc06d813d287214c40d887d713be2dd43fc887b0b4a340c563848915c62adc18783e115990f1658188511aa60f845eb410f8a621f5c4ef845b1541036e01f83c501b61a3c09e40db878a036c01f810f0f6a130c2cb888d137604f435282910da22e72261c10f007e036c3da8a6f0afe2fac1e285a509c6335c9fe8e3311d61fdc39388970b9e24c43da92411b01043e1e280db007e16942988a29021e04f4250c4a107c230ca25fc2650d8512862cb888d137612846c084bf0912312a25fc5970d4a1e34399857f111a26ec2e788970fee1c4438a942d0c6e197a250c57f14750f761ee8c74821f0f1401f84e3021e166c352878d0e4e4f5462a8a29093e1282087c3c501b600fc27193d518aa127c514810f1376224439384a1897e2ed2087c03f01b628a40b88c55093e138c9ea8d811cc6169463a8777176a043c74687f50ff2211c43d8550878b171406d8f5a84cb04240868a20826b345409a817306ea0cd41518264867f17745da411b8cda1c4206dc0db007e377a06dc03f01b6171409e8795037d036e08d87bb007e16942ab87eb041214c409e89190f4e036c36590411a06116c24483c5184d046e01f833f023604f219fc03f067e15fc2d285310fd604f448c87a701b61b2c8208d0308b612245fb83c5878a22542f3445b8262128219fc9d5027a1e542ab411b8f2a2ab208ac45b259500fe0db811b0b8a1f4c08a9249007e04fc08d834f16420e7427185c5067e1f8434c8439234e14c4097872b14e6130c26f933486e70dcc2bd945315ee0a4c5d9457b984a0a4c583433f8a7e046e08a889d0801045619f85c5182600fc0db811b03560b5c08a813f23d21a9c3f583b1115e200c43c83e1176a2d5ca0393a518a904560d581b70fd600fc27185c5027e152c75b812f0e560d248208411022a0f1661987bb19210dce09b945316a9046e0db857a807f138c0db81ab06e60f141ce86ad02361ef438f937b0fc200fc21c8ec702023da45f3471f8d5a06dc29f411b86e60f14356834f164218541ce83c70ef606ac0db817509c6171408d937b0fc21a6401f84390a62469c097872b130225c473d8747134a1e9438f925914c11cae0a48d01068e3ff208dc6ad035606dc08d83ae8d5b0e7439543c5836e416c35687bb06e606ac0db85a50c5a1d2c3f583a7080202fc47280b917d2335426783c5184d1ab60db905b06e606ac0db85a50c5a1b4c3a587eb080202fc5da8711099e185c34a8e7b17ed0dce0db85c51eb603240db85c5113a1f4a0f7c75314dd05061b983c7073608bc0a091470f2223f40f786ad130e260c5dd484d9fca1b544a545a98b4e16a4662452f8ef60f1c16780e3109a2bd433f86ad13f6000c88d41158a5e04522cac5951341146e28d8c769187165c4c845578aae28a21eec4e307b923062da8dee8f6f1edc634489f8b0a415a44ac6a112251e5634787948b034f4c2c0488b8bda267a187c583061d221e9ef8e5a8fa71f4c8c442cf81660b3a0a0c359028122162d588f8869317c41a4474f826e2d3a09fc2b5027d09d615a82748043114c010426587560992247c1790e9d07be3be81ee806300c4247486fa8160012329c653048e3ca2329c65320bd219e1d68ba68e8718543a148618b4a16ac553452b8a56334242dcb9b0fd2330a428cbd109122ef208ac48902291916322929a908b406486e84e72175053e0a7942b22d6030a33ec9570cf920d601e8df28ea71d4c50d45718ae615c2417c67f00060c2240bc6d30e2106660cc847709e9200626383088afb16ac56442098afa15fc53640bf841202fc1c982b5027e08bc2e2876126f6421c63b4761880214fa146c77b078e038c1c980bb051a50c447e428d872608bc05d8235059e09748988761004502fe01f8401051a217414680bf007e1a3c15a813f0b8a)))) (q (q (ReplayFast.packedGroup 6 0x1fe72480df067e020406c81f927060b5c17f833f00fe0a3c1cc838d045e449472483bf020a086c57a81bf05ee1a446e8892d02450bde187844480ff076c03f810481b30cfc0fc80d903b601fc11040d9877e07e416b938305fe0a3c1aa8329245e0cfc72482f722ea35dc06c81431bc90bde0fc82f6867f0b5c9c182ff067e18dc8ba8666867f0b5c17f9383051e39240fc833f04a623b219fc2d704b6077417f9383051e0e641c68e4901be06fc0a086d511410416082825a864f1ebc53742ff83f20efc16b9431045e4e0c17087e712c60bfc129870b044a03ac724430f8a8649ba185cc910f5e324a17fc2d704b61c54332918085c31a8c9ca42d781d23922164c7c514d90b1e53782af8f5e29b2082c1050c1a0892147c22f272244b2145c7e712ae0a2a13ac60d0209099e55787ab1555092663087ab18b908ae3be877f0589088e09789aa83cb0f1c90b41cd86a640c20d0ce2d0486091c791419d804200ec7ad419980422e520a6c02115b105060a0814d0f721ebc67a414d98da1eac63a414199e633e43d98c72827b0084633413780422f8a090c7af19ad04463dc87af15c103266698297166902fe1dd8f6281374a9c485403f80ba051a010c03f004202fc090809b04ce088c0db813d126616fc5ef409b8242008404d871d01920e440db859b26ba0a3c3c881cd06fe4d0c084872705460cdc973409b804204dc08889490b36026a088c021026e06c41c8935d036e04440ce8903034104de01083bd036e04840cc81e5106216fc3ef93430f4a1fd43a5883712c249aa090c021017e04840a68121004202fc411822a8243008409b8141026e00840db884b26861fd4888827500420ee40d8857d135e09243d6935d068607e41aa8357064e04841424275826e00840db884b26861fd488891df036226bc3f491bc847f1ddc3ba8cf8826f00844118021036e00fc52e93430fea444409b85a7047e306c0d883430222228c492423fa38e06c4569414d829a50e404d822b807e2f7a0f2c71d0f8206620e6cc290f6230920d0c03f1835067601f8a5c833300fc0f2416f8cee15d20a0d439019104de01f8cb6822300fc569410f81d600ca010c5c500421f4c7ad810f0f6a1d84347937b113a38044988beb137629bc1ab87270b520cec9a181090fea1fe4888883317720b1c1488c2906962e7421d80c501be0684572410f821e00842e287d31eb606646de889d145212841f0853b1865043e01085c50fa63d6c0cc889d14521a3c5da93430ff221ec08489310e4e31549ec84c0804300fc2e2802118ee043c3de8cdb022204dc0b78be6826f043c01087bd0b8a31dc088937b16860ddc01f8cdb0f8230941d185bf056a0a8c19a813714ce05c42bf8347033a4d0c98983c70faa090c11f87a506a2050471341378042043c3de803f19b61f0461283350546171463b811126f62d0c1bb81ab073a2c8421c87e10e4e16ac9ce91c6821f17140108c77007e043c09b8111176a05be4a88274826f00fc010810f0f8204dc0b784390b562fdc51488fb238d05be09b85c5004231dc088859b056a00fc08787c10b7e05dc96583c9068e34040a083db02464f641328fbb02de14344ba41418d561a647054137822217140108c7726f60ad401f810f0f8216fc0d5839d069e02e421c87e10d561a642d5810111e6382c4a58523078e14a41b94111804214fa087c5c918b9008601f80210f76044408784010d1e4dec5ef8b03206e0a4409b410f867e043c6704111804200fc15a811112f610043868e0112621e549bd889d0d4a15641a98727266a0b2404a822b19922b4c59c8a5d285a39c417f87f48223008401f87bb19c240dc16b83890aba38ec40f891703ba252a010c03f0042050408882d3176904465d782751232044434788530d5a21845888c3727aa31141be8a22804300fc0e6897b18be008470089310d4a0d4c115c95f1295073615a803f18be40dc3e082d717ee0a8c1d58199039a39941c0855702e234049899343039e1f5448b8b15045a0d443ba8c72839b066401f8c5f0f822fdc81b82d70b7e1dec0ba81ab0fd616ac11584cf18aa1d2c8c58e070f4a410422386bb06a623043f085cd0202514a0ccc03f0041050619f8c5f021f40dc13a40218136008206dce21219d00860108c36807f171401f80db021e05043e9828f0e3a0ee42bf839107b206c419980bf23c213dc1114141821e036c01f8141033207340d882af017e28345498bd10afe14c409e82e1025e12345eb8dcb1302219a157c0bf04cd07360cc87bd028202fc5da41998282036c05f8be682cf0e1c3ba812f02e2127c08590cf287a1fd4888887f12d606645bd4141821e0f1c27182b502ce06c41578141055e15fc0e6810f02ce06c41e384e327a60c3c68b83c506660c2a157c1cd021e059c0d880db007e169441889df14960e4409e82e10ffa1a6452a84f313021b5c50d89a31a890736087816703620ad41e384e3039a0abc0a0c30f0722345c2cb8791228e050430a8733137a351492e82870512255c075863910520892187c10f01b600fc18789b326861fd4888935d03f22dec1ab9354855f07342bf816703620ad406d803f0a56048c1578d1706660c2c56e42af89c617142a3852b056a1d148d581091fba1cb467941cd81b600fc5334167821e036c01f85a50a62059c3de8c4b055e) (q (ReplayFast.packedGroup 6 0x2dd40be8345112905f60be8a051fd62efa0cfc313180104160d6831300d2038c17f81ed02560ccc36a874b0a3204140cf8a97180a4a5c40187f70baa24b42c88bfd13ee300a0cfc333060e20e441e87f7101206bc1d69297033e16d464041af8baa16442c68ab913ee2aca0d6c31300d2038c17f81ed02560ccc0d686d50e96146408281c713ae28e40d78a14820b13dc0828559035f16dc6bc91c6835b0bfc07181ad092e17040d78a39143a06bc2ea85910f5e28da0d6c1ad03690a3e10982ff042a0c4c03492930c92191c32182070daa1704147851c836b06d41d8428f8ab61754389828e892f125c45846d5828a03f428e85b901b1147e38786a706e5038e17f83130a3e084c071451f8b7e01a4032851f01fa0512122d269040d038e17f86e9048a0c4c03482ff0b7e0f1c1a2924722b2051407192d522c9038e3bd83c701c600742df86d5037e249c9ee80ef046e063c24746d58b7e03bc0dc8bfb0185091617f873f0b7e0c4c1de8d5d0ef601a41eb93150f4a4b5413c86d527664ee47058371248e091239fc313068d0bfe2828f5f0fda1cfc10a8213088a0bfa3f6c2150426111439f8c8f0fda08546d287ed062601940a447ed842a084c222873f103e0c4c3f6481f903e22c2411c71306e51cfe10a8213040d1cb688b861b07aa469422583f48dd306cc37440d78346035a1c8c7e90721079e35181e70e7e3f8a348c06722fd14be0908cd4859f2f9c679872d19a10a361648a28812733ec167877b078e038c57a822f050a14bc1468393012607ec6b48690892f218424b409181220dc2173c3c7137a0b9a04dc09b0fd1207e88a81048ceb47fc4734207840e207c33a88231dcd231e11492eb04411f5637990268f6f04bc0988a9a890b1f542428c068c270e346f543b991621edc1b94343868607e44c283b907b2184c1ab843b01d620a411048b18076166a1efc59100750f6e0db839c85af0f7c4f683db091a0b5c8b683b5127d1f3e1df87ce91473ccc78e81591d39225e44b815f02aa3a6244bcf1502b23a5a212c779084912fe44b83f484cb12fc1328a02912f0104889476197ce04243b04895861630ca3c3c22504520c543c348918cb6472a443c887200e422c0ab8ee6910f221c7fc81591dad221e0ad81631d7515362a688872149116e085845a90cf1aac79748618f5e04122a2c3410a89214609e81b91451212e670892d19a920ce3dc89e08df31ecc57346ed8f7232a2373d22b0dce42ac37c90a88dcf48ac37386ed214d1b9e373922a90633fec76c81592129208e40f841f1df5207e1038675085210747744675885a10ac33a442f87860502212c77b0281081e10390d5085e1094859428f85fe0a3a3fec7b314dd1fae06689f28e571cac64747df8f6629c23eec4e509ce40a23ebc12f14450c3e18791808fab12140968aba8fa728a42e78c5e8f8b044456f47c38c363b6a3decb810d7a2e72055d251253e02aa3ddcadd0f722b8a227d23f115635ba05fc0bf058902ae95b83f3222e383a049c2310156024c22791448f6b1d8c51347b19c4650923d6c5bb06be08bc1198d37242d1d8e3ca803b0ec51e560dc8a668ec32f9c0868a52866b0cd415189ac8eaf16446ff475380761b8c0d88c7685ff06cc17f474f8f72324217fc03b05fe1ee40d884968e571ecc649471fa7ca382238ec7b31739169e29685a6899f16d426746fb8b6e0ed47d5819e8b4f0cec08688888b2f165c7d2900102ba3b0a2cbc5971f7a054476f459782ae054c75941658b2e05940b181611d4d165e75c8ffd02be3e7a1c4c12f02622a7a1a5c34b098603343a741e1837a078419b855083c30ccc88c838b037a04da0bac5a7066604f419d8137071200ec2cd877502ea0e4c0ec89b71eca245c1ce8f5b020215fc6dc859702e21f0419f84490fea148c4b59111284a14ec5db814c82eb00ec7ad83330b4e04f419d813707120f140ba814d25961e9c458866103c208a491b80eb0c4505d609e85a706660cec09b83891ede04f41538175022e0e540ce831d06470a440cc431d854e1b4c0fc89f50ed625dc18e8289064647ba374c03b036231dc361d2cb0d861e9a36bc59b073a27dc29d46c38d96382c356c6110c2e1c52348c39306e236cc6fa80b30d21165e7f585968d4f1ba437d86f50e0e43ea348c3551d2119be928944a8cbf1fd488885dc8c2b16d40cf45978036165a2eec1990fd20cfa1c4c03b18ed0df61be87e90711110622091e48b9f16c4097890e8043008454345cd80422942101c021040500ee010803a8b93008474445c5804237222d5c021184516a601093728b4f00846eb45a5804219ba2cdc02119d9165e0108ca28aff00846504499804212622bec0210f8515ee0108b5c8ad300845d1455980422ffa2abc02117e515460108c208a7f0084628453b8042333a298c021196514ae0108c5a8a47008466c44f780422ad2279c0211539130e0108a8e894300845544497804230ba246c021160112260108bc488b700845ea443980422f6a200c02117610f7e0108b3e87b7008453e43c580422cf21d8c02114650ebe0108a0a873b008453143998042125a1c8c02118190e260108c46870300845c6437d80422da21b9c02119cd0d2e0108bcc867f008465d42ff8042322a17bc02119dd0b5e0108b40851f008464341058042323206cc0211911) (ReplayFast.packedGroup 6 0xe6c341801500760e6c1a783e700d61ccc6b1865d040e089c9498504802b0f7c1cd80150f2106560ed918500f901ae1ef839b0f2100561ef803b0736186c00a84d526f6414c1fc8dbf0ca9005630d872707be0e6c0ca80bb016636fc23f83f509961cf43998231068e072c10381e9041a07fc2ef806b002907fe8a782ad062207fa0f4c39b044a4cfc0368d8503d108c60de803a83ff072c103822500d6092c9b1890c83970e6c10d82f50d36390a00ac0bb0166025401d86eb066606e490981bd01d20d1c00a914f0dba177c0ff907923ee4d840e782550d4e2f9c3da837f0212266a0cac03b03661bac909839b01de06f411882570d62097457781d924de083423f869b0836086c1a383bb125a081c32080672706039400e8147032a125c0e59132892f057c0aa8ec5092e478a0e5c03b0372484c384851909ed065601d81b3032a08cc33b8ea71f3a072c7d346778e121462119cfcd1f4205647564231807603bc1ef81b3045e08c4119807d01ca019c103861b0736451c9bd905107f21ccc17a46558366004400792b901dd173655687b315c9171e4c68c5e8b431c1c377909a8b3b1c14384909689ef329c3da8be70b1213dc249459ba12e1bc48544559976a154e3d98bea8a3733440858a668a3300ec9098519025e336a28cc03b24262b7227dc15302b6055c75744f997ce13de19d8c6c89733bc40ad8ebc869f41443e183f483770d3c0dd420f841e0bb224bc7050fa9116e3a981be88b3185c8f343b98dc600ec63b803b0b360ee41de8fad0ea606dc09b814d073a0cfc48585b513621fd42a8911106861fa40cc43fd87fa0362222c109075a04b41f5ccbd28790ee637183b887af158c2558de6876304240858afc86db1a841b6866c875f3b5c7fc81511f6d0db611593a886170c2c79282431e790c2e120824720950c1e8b4866c85ff2dd40848654840f1114103425f846a097c0114207840e036216cc30920a10b5e35683f6857b06cc01d81b10a350a3e27d855309f1091615183a706760dd40cd41bba292048a0dac6970d961c42071c1b9007503660718c9301b206d461940d9837a0362071c245037630cc07182d7192106ee16c8b1d051e31e455b80d9037628d458c82bd0fea323c8888e9516e61fa463f42d785b20b5c58e42d985fe28d406c81bd18660de41478c790b122adc0b985bb0ef60b640718c8f19223a543ba8b7318fe11242da80cd0fd2200c3fb88d5105a006c398849d012a22f4a1882e1060e1aec36786cb11820b1422b87170f1212e464180310b1a24b42ba814920ca19dc8c08f58860f0a3c63c82ff146a03640de8c33156e0b646478e9516e631fc3f488030fee1cc404a88bd18020b840718c910eea16ec8b28d6f0e220d7c34b91251c162ef409a8c8485ff06e406c42d981b206f4619874f01c703642c880e3163a22342e38c8f078e0a545b940e3956e0a3c63c80d901c6323c74a81b916e628d43c78c7e81c7036407182bd851e31e43438c7e851f036414781bd18660af49bd86eb163a15243868297191d0af655b82bd163a324416bc0d905222dcc74a87b9191d0af6648828f190a03640dc81bd017628d4619858b074e1d3c64786a9287638945de428f81b20a3c0de8c32851f03642c785b9079606d40d9892d0baa324c55b8c83037214a43e08a3518020af41bc8942836b0a3c0da8b72851f03643cb872b0616484c1488b1c848b06cc06c41b581b206d40d98ab6836b03643cb872b0616484c58e83cb048a1fd40da8c791632038a0dac1b5113a1a945de8a350da24c8c6414245a22216dc0fe91c7180107f62db8458838f04c419c89aa836b1a3c44a41af87e20fdc41a8bfa835b156c8c7419f8f16253a0cac8971e3106460d9803a8273484c01d41058b9a116c1d740e3837228d2070c94f0075037e928908280d3085414780df0456185c3bf836d062601a48ae80e301c235cc38a86d881c3084c10a8105051e037c11583e30c360fac30b835b06d20bfc2228517062601a410680e3025645640a282ef003a038409c81b7068d04e64e187790186350416b40e18abe175206fc313042a084c082844503220bfc288851700d20a3c106915d01c6037c070924722b2051400e81b9037a0d1c09c80ef25aa09f413b8db3072e0b6488981950612237a0cac70f028104e647380c31a0a355423291a5222503860d980df862608541098105088a064417f85110a2e01a4147915d01c6037c1f288e70612065409c879301c207f20cac313032201a48ae915b22b2067c2ce832d032a0f5c63e92d50e2231920cfc19f18f906460bb924713cd037e17f8215042604142228517051e0c4c034915d01c6037c0d5915b028a00ec0db819101de063c6e38faf08ca06b20c8d2d504fa09dc1b881911b8e123c33981ac81bf08541098105088a0a3c189806922ba06bc07780df1c26067e13b819e835f00ec17f82150426041422285110a2e0a3c189806922ba00f40d7884102721d4c06f87930bbe0dcc99e808b0d9a15d42d083e70d721c520d7c31300d2456c0a2801d018608bc0cf41ad8e1e31920cfc1bf07ae4ffc1b8410584260854122810482fb0fd4a2d83f2820b49a4071810502fa06c424b417d85fe04142e0817d0a3a156c2ea417d820a0bfc2e081ad01c607b409583330e96067c18388390fee17542bb85910b1a))) (q (ReplayFast.packedGroup 6 0x53c0c68cf5031e00545a1418f9cae200c3fb837306ee214c66890cf0f2906360a7839706e63f9c0c6414f97ce053c67a818b031b005420b418b86e607943a584cf197d053e5f38c6d06720dcc1d68173002a06e45a18a6702120b5209dd1470bea1e32093c3b906e502be11e8829034102b63ee901b09e243d2054c2430c1209ac14d8827104a4ba436f82fa811b163c236408ba01242f427490cc810f19ec2ba406da54e0df2030cd75068d0076021861f001a01b432489e700c20834043801d0f0a03bc05683f90116092c6c380b704a2177c6ed82ad06564ffc42081bf07821062045c0ad011a003402189e7010e192403080ef003a1e14414808b036e131411c80c281170074414861f008602b4043800d07f2279c324806101de1e140368505094e449c05780230152022c0c781bf243615d2057c13b09d902b6006804313ce021c324806101de00743c2806d042202e405d80b108d611a441481cb1e56131405684af083102b6324806d024e239a046c00d0086279c93480870c3e192403080ef003a1e14218806d058a023405780b9017602b40588469105208ec2588575098a049e00f85db083102be10680430c3e0fe4057882927d63c9c8d18321024e0592057c61f00860fe4254800d0496361c128893d1bb611fc0b2408d8c92021c03080ef08c636d200ec0870086279c9348431041a1924030806d03f202bc0c5808d04f209fc00e408d8c3e010c0069269010e02bc0c583f903f20834324806100da0af4077849b04aa27ec0c6808d089a02a2046c9e70c92018407782bd07f207e4218806d029e030c2768089011a3b3c0c7418d81de0af44f3806d08ca063406180890cf23b3c1a9818f246a4694175418f803e06fa0c6c0a9031e13b428b8dc68317192403087c6803b03bc0938043003a0592093c0430c3e0034168818b03d6047c128913e815f021c324806101de0634006861f008608444f39269041a049c13f827908621924030806d02ca0b440f58251227e02bc08f418d801a187c021821113ce49a40fc812716b6063412988e70a221c82129c0870c920184077418d8c3e010c10889e724d2021c0fc812704fe09e4324806100da007600682bd01de456c0a28371003a09440c6412788621c3c353812706e5072e35384630735023601180b1028a022c1fc923502c9021e10880870502023438786a706e6187c02192690862049e90d83e6811b192494d81cb24de021c13b827d001a010c4f3861f0c920e3457a808d03d6094c897408d85520b449884087839649bc106800d0086279c93486490422187c3c28087024e0bdc23083190a1e02342e08cff0aea36a40f5408da4d20c640e5926f05ee187c1088087024e1e143248937011a0c7c0ec86b10d3a1d148a1431f801a010c4f3926f08c2143c3c2820d0c92084441484c5238a0f0c18f81410c9244d218fc97d10cd0c66324929a85ef187c1089269039649bc04381270862192494d87850c9203a40f4c62b1be611b4290844b2299049e3c284310c9201b42c78467253627443b2875f058a049c38a86dc824f1c3c91183730ea60392043c7850c92021c09d929a810f010c4f381cb0f0a0c7c093831924de0034934864900da008c043808d1bb607a441484c505ee4b4c94d838d8a22145c18442f78b1e0b8e1e28199052204f20f4c0871b4e09341c692d30b1e1d440df41278086187c00680f51cc202346ed82d1024e07aa0e5c00d0086279c93483e103d20b8c26681cb01ea398457a82f683970b8c02189e724d20f84218820d0c3e19240308211091e0a0413e827703f20b440f58af505a2003407b913f049a09441c6870f092e06540e584c917cd125e45186e71062329c22b944c891f1924036800d0086279c0f482e3099a106426f926907c2187c108878522860b1417b80e5036617043a9934910450bde324806d083203141fd808f0c9a15d42d1801f0b8215fc0a6833f05ee066422486c7076a2512171d26908620834324806102ca003430f804313ce1924934843107c20c7c0d181e900da084479684b901fa00642708277092e10641b8801f091e1f2c17185f72779132619d833717e912e64f3806d00460a9404784a72551125e4f3864900da2bd4140841901fa145c24785750ce6147a0f4c00d0086279c9348431041a1924030858d0b3213740f48af504fa09dc15e816501f606fc1b8838d071620a20f4c20d0c920184934843109ba163426d85990ab6125c0b2c16503d1125e3c2804313ce192430f81a31e5a0c7c8d181bf0e4a1dcc162861303d50c7e13e831f0f090f9e2ea801f8c9201b400f439b8e1e0dcc20c85b91b8d059627d816486ff18dc2c88da30ba2150c333870b0f1a263c2649348869f01ec03b802284af4cd420a42338b42166a00ac03b002a0e6c9bd807b01020d3a118c10b18a907fe8f187bd0d7e18720f4c1651a3605540ac8ea883b71c2427c41cb8e021bd4815815b21ed065625c816322f102ce899823302aa057c75e406b87be195c01d4019803a0064072401580760e6c00a937b00d6186c26a905303b619541fc4015802a065407781db073600ec05980bb069e0f7c8a387910d36095439982f50451065601d801503660e6c0e581db032a1a0c1ef83f924de196411441db87be0e6c05d8dbe839700ec0d9839b039602cc0ca41cb81d2) (q (ReplayFast.packedGroup 6 0xec1db40c18a5a1614085849f1a96200c43c84bc81730ed42e740b78172205c0608125288e02dc17140b9818202dc33f8003024a02e415388bb020a00841ab8117063a0b8a05cc1250172071c2e281490a8e16047fe81e102e904960928333018202dc45880b9038e22ec0db85810b8a0e7421894570a75049619981250172071c458814d110a03042c085c5037e0e5409e8e0504ba04043f0857e824b0d04060410592fe0e5401040c1916203040db80b9038e1e042e487450a8e160408284a10a7e14ac200812f021a40844548fdc820b14ec0a685230b4e04da060c8b10f0202e42e4854704e102de0e38125017217144588581016e06dc0f0839d1c5e178408240b78172071c09285c50a8e16040a481751ffa0d1c0ec8fed056a22c411e86e303e60e7405b8f21018215fc01781d1102247e412e829e83e7071c0f9412591621e0405c8547024a008445d85c904e3160426d425d8eea053419f85230fc614ea092c0b710ae04948f481b50172151c1a4926f0d5a096c1fc8e7b12463682092c739063102e645881c7017209c41ce903704ba0c8c1bd80b71ab2049433f86970d52382c2bf858709ba1e243938e0705f625ca26ec8d3222217740a64125816e35641ca812484bb097409e42718b7e071c29d814d263a197c4fb425d8bc202e605c85bf19d61ab48f541258196097205cc78102ea02e4010834709b902e62df931d038e1e042e4874502ea1f041a3854d024a3df40cc826b04e241b48578e6f01de14dc05c926e824b01f400c8125237e3efc801815101d63b820e3c1b103561ba41ce802111620e1c0ba81c70a7e155c7d1852a838f148c2a881c70a75176e31b902c8123150c26b84d527e9021e048808688d3163c969445f88d2117a025c04b255a1b122e5c02b00e9171e3c18c728b83309c5fb87b91849168662a859b99aa1ee466844838c66120a2ccc6330e32120a205c059081515ee306860f01c115766b781e51b9d156e1648a268a732a9c0968bf08a6f02049574381808e01d205eca1f0fd6275200bc0bd246a17a41c08017082914ce7e78fd503ee3f42290ceb107363aaa28fc12f0b620e0c0678d530e961fd490b911121f9145e28b8efc8a33401c80883a31d7d145e1d190be8a274a9c867411182221be43e2426784ce2ac2288c8831605143e4a98ad089f73fc445592c1116513de4558ff10f5102460488574899717cc2f482fd0275030e6a8814b0185114684e8ee30746424a1d8c33916150e062f583ed08a10dde1bc837713d90b861d889ec84973bc42e58efc83bb092c61e418b869246a43ae811a80db1984685402180420af40df4021916207741ce818b00da00842c587c1026e242c3fa9111029a50ec29887e9070101b6250840100da242a0eec13d024e066414883c50f4e132c170866101d207720c5c18b09ee0b8a191c323078913de4588f6f0eea00ec1ce81710f82053419f852303b22edc2d689170dae14ec394857e89d304042a244df87fa0f9c147442b8b122c6445f842a87230e442bd44dd8e8a041409185c91f7d136e3a2810502463f72269c71b2725133e1a992ba899b11c42398f7a83bb17a42f581dd12f21b82265c6cb0bcd1326422853709d2139480244c5a536081a25cc6ad284112ce25984b91f120df47c144b9815a0eac7bf44b39f0e3e041cd8f928933444ca0a8906892f22843658d6688cf2c549098c6c859b0ff418540f5925a06b42dc830927c9022600a8f54807331ec204400781ea00e44e4802301120b342338006891f16e48c5448b835a1b9220fc41f0839120e02a8301258910868f88420883f216443a841e88ff003c1fb446786220b32124cf0721c60e8c865419588ce09243d9819488cf339449a8c6288cb0f9c331445d8d5a44da22dc213042a081a226c5410cd5110626a820688630e1c1c289ec885b486c81e442b813a1a2c22e442994ce31b45f38cdb02122222213c3e11931108e01b817c883721bc329837d061501d620d80748843106c7b6441f88361262204c41b0811107620d920a81b3122c06c441989060362039c07301b1105e21580d887cf14cc06c43b9884e03621d5c42301b10e8e21080d88737107c06c437d883a03621b8c42d01b102b621480d8811702b404540ab872e02aa195c3a728790c7e2c3873a86334a3c38f43058102474213ac70b04e90bee2fb888a85ef0f7c47f42d58a2612ca168c61108810b0e3ab803a855b06cc3a9427d927200ea13bc3df2831069e0b881a683370eac0cd425587460b0a129c08f0d5d09461158d4e849732ac3d78ca8847308e4122cb9d0f5e2e6a11dccc50f5e330a11cc4d303971ebc2ae41a18b8e336a0cac93519b9063e30880bc831b4eec112418b88b60dca0c3c1951061053e93384a721cd025e29c80d8810731b40418b97012e0a445a1409798da053c679818d01062e5c0c78a670eea062c5f380970fee200c3f48cbe812f33cc2c58373281e02543d691248107053c679818f14ce162c6368775031a062c5f383730b761dec19c812d075a098c1e381e5197e1d2c2da91c7122250f4401880519a2040408381030fee235441d87d1281e0c147a680950542020ca18911a810731b42c5940f06e616341bd8b43030e025c3c480830e4e444c2ea8cdb0a520a3a0c7c1b906e5062e122818b172d06360a0814f98da) (ReplayFast.packedGroup 6 0x23a401042f1a05e0082175d03d00410b9e1e0802085cb364401042bda42e0082151d31700410a1674a802084cf10d4010424f8a4a008211dcde9004108267b08020840737c401041f38dd600820f3cbfb004107864f2802083bf2c9401041d9a43600820e3c5b9004106fe29e8020837b150c01041b98a8200820dbc58d004106ce2dd80208363175401041ab8ba600820cec5930041066e2c780208113022417e41998042359c33888a0832f4a043d0418b8ba200820bac425026d02d601080b50b1e02c469d9228829f18dc065414d925a00820a5c1bd004104f61e382fa826f200495b41359e8217fc30f8617209e0c2c72e8000824f0e6c1dc8ef8823306cc01041178476312a08ac1b9004104460888266820b0a1c34882848197184433340c38c164732010c021024d02de1e3884c81373fec7ff80ad1ff900ee1fe90068043008408a803b020a02dc0a5809b026a0c0c06585c50292030c33f871526de50d410f818a8187008409a81150076041405b814b0136032c0a485c503c222c40db8db9073a1b4c08c86cf022e1c2c0618529092604da061c0c301d6131208bc021026a045401d8105016e052c04d80cb029217141818715202a4dbca1a821f022d032e36591c30d4616fc365877b0e2a198433288911296382c1ae8361039a20840a791b709a1026e065813d029600ec08286d30232066408a88b100420ef40db839d1b72065c0a688cb1216026c3fa85bf222220dc3d2886302e9065e1ce8021091215a4261834b091a4ad4151414b8076041408a80cb004204f40f0880723d617140a4814b0cca50d4101854b032e087c28c414b820a02dc01d8807019604543698119027a47ac01081490b8a082438a814b049e030e0cc819b01de126c061419b810239bc88282030b3e12ca0a5c7150042045408c803b020a1b4c96a807d277623b208cc1050bc204d2082c115033a041408c81b7073a1544010814d116204b42d58cbd238e200c3fb943d1092040404a834522a5046608a88b1033a04140db839d0b160e2c1a283d906ba0b940cc83c50aa200840a6812d0b560cfc65e86db287a440c08a88b1033a06dc1ce858b070a1544010814d0f12234c8888118820b0454010814d0aa222c409b814b088a0e7201dc1151162008438887130cfe00ec0ce814d0aa216ac0828137088a0f6a082c12d036e0e74082810107d504162c5838707160d141ec835d114a0bac10e87271ece1e2404a88d301de444406282a28077032c09e87131a8a18e4388860d261a045494082c5016e008401d81e10b8a0524082830320aa0f840cbc2030a963ff2082c021261a04540a485c50e26087c33281050317080c2a5851882eb00841c884f2829706dc0ce411d8f461c4208ac14b023a05d41a18199026e06dc1ce88b112161fd419f9111022905d60ce814b826a1f0445881b7073a162c45d83430332052c010814c8297026c4658136813710e404d8530826b032c09e411d80761f247ad4115804207ca065c8b1022a0664010814d06f61dd41e5819d016e0c8c275811d0f82154419f85dd033604b42da8803026e1fdc435839d06562124080809503ce032c892411d80420534291812f022a066408e833f019a04d438a866507ce152c20883fd1f020964803413580420534a12880311aa04541e5832303320dec3ba819d016e19fc35488b70afe4fac2c381370f1204d43938f630aa10476010814d0a46509440287d1107604bc1e58199064606743a5811d0f3e0cfc26f866501024dbc33f8915116e000c2a887231e9a10740f68060823b1d2c29183cb033a00843888713122a19942a8814907ce152c7a6826d203d045601083cb037e0f2c0ce862d0da61c4c31c87110c1a1d2c7f285230042053405b811d022a21740c581371d06154208ecbbb04222e8208ac03b20aa0b9c0fc876e81af1ab49f640c3844a1e14103406581da0aca010c1b1033a10843a9837300420af40d881c70b8601941e480c302ea1b0c08a811d1eba4b2c3b78737060a0bc410180d720d63de41358198823b1d4c1b98197060a1804113820301ae03b4835909f1ef23ccc31488cc822b00843a983730d8610840e383c90b861dec0bb811d01ae045410f807701020f5c39a90510ea60dcc08a821f0e290456210875306e6071c08e80d700421b0c06180ef022a19940a54115822a081a0a5c3c90b861dec0bb8f5d25961dbc254884311ad047601084210ea60dcc361803b0186071c1e482bd00ca170c08e814b07de077c90086230bf63d7496580e904061dbc8bd85d720aa194c1e240c389b610840ec81df0ea60dcc0e381ab00421b0c06b854b0c4619940408c7d0186045428a44db80420af4032875306e617ec361854a894349e41594421836200842d482bd007606643a9837311620d1c0ce8065060a1b0c2a5820320d64f5c84a826b11560d247bc908b2596271c38580eb07463c0220ec66526de093473a4401884210721dbc7ab161e005462b43ad8c2e47b21cac49f0a5a12521a4d09f0736422a19bc61122790c7697d87430e2909c61cb827086330bec30883c7227a176c3d042fb8c222202151c3ad1a61066e151833703350b8e19c8c1084e31644409425d87ce222211ec2471d3507ce3f4814c824b31ac1474105a61a3fc46a24021836204140d58020822f152c1018516820b))))) (q (q (q (ReplayFast.packedGroup 6 0x81c027801300ce03cca1b80f481ef0f9c0d040f5808a081c0a580f481e7052c074820702320114027801307de2bd4033808f01e604cc07b9243104250dc15988670cda0f9c0ca4133895603fc1ae8365050e116c0b240f3829209640fc9437077e1844143823701e603d61f3865b034103ce05f83e701bb338c62f87af19c1023e0db80e9040e0464022804f0026019c31c808f00c60524916814704b20efc19284ab050e138411b83d4811f0464047801901d2081c08c8045009e004c033861102960f9c151913d014f317c104896d19c1023e0478119008a013c00983ef022a047c0f381b31332061c1be8886811f0464022804f0026081c1339161035a4bf2009c2070c220fd40c780131b06123420b837d1d56055475d404f840e18440748119038e029c0db824f078a129c31c80630456002c2ba808f009e037400983ef248e03cc192825281bb071c0db84a70aea023c03181430e5a39841b940a7840e071c0f391b0808b03a408a80a71de201141038ee70c22037407a91b107ee019c0208eff1d5e1bd423883ab0bf903d60a680dd808a081c06e818f023218441fa8d8307e2029c7788709004a4604764807d04c603d431b80cb0e161f9428b40f59dce3bc477f8471036e081c0d682a309c2458478184650bc503760228207014e3bc4074814b00ce3bfc37a8ee71de23bfc2388cbf04ce082408b406780ce1c2c29840678c6e066c30884d905d611b422586d8808b019c20980a71de23e6c77f86f500ce03a4750811901ba03d4229813307b23bf48bb80e5048e3bec1318045035f194414d4133838e03a40538ef11f363bfc37a80dd01ea019c68f8d1d02320c242539251256e45dc03e826309e503d668f8d1d194e03d412540dd80ce3e6c05380e908d2071c7788eff0dea347c68e91770e1e0c1c1848649094e3b4c928826d09e5029e053807301ba0dc40998dd301d2019c7cd800b24d211a48bb90f11e9641fc734829d071a43ba099c0dd06e203a405380671f36374c099925124d245dc8788f4b20fe4174120853e8267256417340dd80e603a40538f9b1e8643649349075053a435c72880e900ce002c07a8dd2814f081c29283a30266029c28f9074814f03a429283a301ba0cbc002820702663d0c013804d0c22045408c8635227a43740d7806303a63f342108d830292235c1798453243a029c40c41d38226093c91641af8a3202cc7d992430c16436a06ec2070a4a0e8c09980e91e86013408c91810422066c83a81d321ae11b40d7829d0896037495e90d883a714941d182070266084483a92512302393c728804d08c20dfc0e983090d9212ac24641d38366378c86c86f3258e0f4c10d9094835f084483a918103363d0c86b846d07b20a7422580e521b204f420141338a4a0e8c0748f43040e013429d90d7048e1b8c013853d04b6111437183a321ae091c00281d3102247e414f80270fca098c3048611029641d4110863502660bcc1a381af10a606dc0d881b3047114f629891808a771b8c7a180270e16436429d832f23e641d4222c215000a42541e9829f104e45f490c81d121b6490c222453b8e1643643718211043641d42a090948a4b081c07490b11e72149428b853b0e164304371853d0482411c108821b20e2422c039854187a64b1a29ec6e30a7e41c41089047042a422c1e9829f104e45f490c87712186490c7e1453ba16203a479c82070a76411c120853c89b318dc3388de3058a06cc0f981e709b114fe37a91f28a7b053c06590c10c7a1bd48f990708a7742c429285171c7238dc103811923024944230837f0436422c443815d00c648b47e1452581d23ce485882070cfe1c0422b8525194e14c60cd852b9be606c2292d0b10e0219fc0748f39004e184408c81af036e06c46f9918109a2411c03e82630fc9148e8e7814d111d147e31e80ca84d709ac4154145a702450c0a2451d82420c8a28acded04d6206c8fc891e89e73a84764882b1df5137e429814089bb3dcc5cb44db9e1e0f9c1278cda86330c640a044d18d5a0fd2262ccdd15be222463944c3829a104a0c9c14d098600540c944c38922081a0c9c14b084a05340db818b0986374c22084c70f221e341ac86170325130e46180ee897f0f7c0dd449b8956152224cd173270e03fa0c9c1930d6d125e9f18346891f175c1a3448d854a02ca245cf3907363d2a244c3e70e92113a234c467029a1242233d1b107e236b41f985e901a6081a227c3e707fa42c209ec1b30279113616287e70cf911160028fcd0572425221cc0e1028110d66128bf70f6630a2216d2d50545108e2e68adc8843071c0d6851c883b066c0bd9128881b1eec55643eb838e079a1d5c1c7029a079c44c401d844e0074114419f881a4a4a056c19f015a43641d590b6815b02b41cd90c0833f43c4864837d21c100860cf802084e309c401043db8a3e00821ecc46900410f5e2ae80208793452c01040918122008207ac0f500410f1e2118020878b447401043c1891600821dec46700410e7624b802087231134010438b885a00821c2c6e500410dfe247802086e71264010401f803e0082046c08d00410d2e1bf8020868b241c0104343a516008219fc8a1004106b60d68020835f06bc010417d82fa0082195c4bf00410c8e4258020861f0c3c0104303889e00820f2c1e500410bf66b7802085f7) (q (ReplayFast.packedGroup 6 0x23c075809b0736189c8768f910c06014c053909d02a64064076814b02323d2401f802d010a1c141e980f10c9e25bc8fe40a7a4c643b4301821320fa1c1492f409b80ce03ac0c5806509ae023c26381bf036e498c7258e4d2176434c7c285750e06180c04d900f02a6424c10990730c52497a04dc03701d63e1493180ed0296046409a814907ea078423087150871023e7e5839b1fad019e03281271dde0dc485d4065a19a019478483a321c901960328e811cfe00cc87a80371bee062c09b406580ca4332009c71507ae004a032c03321ea439493190ff00021c040d580eb0f1a1c547cc803b8f0611cc66040338a520022010c3b907363ab2009c14b0c3610e2004c013006e008402791050012460423383f51bee06dc076841b04b61c540d881b308ba1a9c5a1400988a6004c0109105009e03ac0f381b300120864109803b00ca02b401940658076004c004821303ce06cc07680eb0296046401083e700ce029c6f24033802603ac0108033009e441425980ed01fe0194120881c80cb181430590f28077004c075802101da079c00482190066084c0d9804f220a12cc0a5803b0dc6082403283e7022e113c1fe848b20e209ac85e406583ce00ec00980ed0412047a01dc01300ee00dc004821301da079c6f992b7009e008488280eb0966052c08c803b029202f4032825f0476019a01dc0130012084c0f38333036603ac0a58119004200ec11d87cf025603dc010801300e205ac3f791110342022ca128422811731d46a58aac8077004c01b8009042603b40f38df3256e185c0d98021220a013c0664009802603b40f38df303660084882804f0076002410081f9226a458c0474009809e079c04d803b0366004c0768021220a03ac259814b001224ac099823b0dc608240098021220a013c06e811707ce0ff40459071217a0f4c81d4133809e079c04d803b002600dc0768df3256e185c0d98021220a0336066864b0d3202fa04dc1e70366004c0758021220a013c04d8133015b4b9431f80ad0e260a240ff41338136079c00980ed1be600dc95b81190ac606cc01d80eb00424bf444791fb0bde0d0c06692790f3903360a5804f0e26050204dc04f03ce004c0d9803b0042441432381f90ed244d4961808f83fe02b201dc1e70366013c0098021220a03ac259814b023200ec3b68013004244140a4804f015a03343898065023a08cc65a403b8042004c08c814903ce158c0d980ed1be601dc01b92b70c2e013c88280eb0966052c3b6803b04be023c27687e71a0201942ce8cda8077013c0f380210366004c07681190292052c882823b041204cc04d811d01ba0f9c01d4133823209a40f3811f8366052c01080dc823b0b8c62540cd88ea11e4858908902b64012033c28900260084882804f015a12cc65b847500ce3dc45424067819a11d423c8067216103fe2458f42817b0524276834681170d2484a406580260084882804f07ce022c264806507121694803406581161c1c264404f802602f431b88f1009e066c175916305a244e4032404f83361c2c02781b0817b004c10b80eb0512008405080ff0026085c47880bd01d6052c010828928aa047a05ec01301d6004c10b802101420a2405e80ff87ce12247b98b80817b004c10b8289066e008405080bd1ee63dc426d80d9196d02f60108b9080cf0f9c5c8404f81da37ca010c013038e00840a68013006e045403383f7022617a40274067894e03e2027d2f3070900860f383c68027004c077803d009e00841fb94090bd2081c1f58410809f11a446b82068043053400980ef014a0084103926911561554353870f19b6004c1f384dc8043053400980ef014a00f408a81190296235ca1a80bb03ce06cc02780210196053c0a0863d01c20f249219319023e03fc1f380bd1ee61c72010d435002603bc01e88d703ce06cc05d80a502961b8c08e85f70be2019c1388021248603fc08fcc5f17220a4459c40ff802603bc01e88d701764c64a1a80a5022a04640a580ff017b0f9c62583fd1f0242fc8238fc3017a090c0848af681ff004c077803d11ae02ec98c8453286a02941f380ff07fa278a07fd0bf07a603fc10a908a80cf004c07780a5023a17c42fb87690296045c06e83e707fa3b9c85f90c504720f9c63983dd0f06430c921831d1f860d040ae908a809f0534a1a801301de00f446b81e70366118c30880a5022a04640a5804f0c6e053c22686e30da2019c08b80dd002603bc01e88d70176114c052814b07ce0ff485f80ff1052086c39b908b21860f4c2e340ff9f02411c054907081eb04640a58aac81e7052c06e408f856205243b680ff24864e02033c0bb03f609e413f81f901620524276839f26fd013e388851f051101160bc84ab11cd004e009846907d6374a009c2070c22011407481190296013c009806707ee01046c1807d011e0824142809707ce313c66687af1995023e022809707ce02cc65680d9198d019e08c8045009e004c0a581b701e6019c00a86a901e9019e079867f00060464033801902960454022804f0026023c1f781b702661df425493eb0612047c0d984e10e660f9c11c8c5e82670114027814b040e03cc0998611058a0f9c32d86b503e60682099c0f302960464022804f002606dc34a869901eb0f9c175819481e70464022804f002603a40db852a80cf023c08c80e9008a) (ReplayFast.packedGroup 6 0xa445c4423398be29746168cc8841306cc1ce9055164648943b782fc83ff0c241fc41fb84d2217c56941db836606c4133936f05ca0a1408c81da83bf216c57141db875a461c6aa820a83af046403e41c187622c520d1c33b1879063e2f684b105620cfc9f7417d867628320b2cc7304ca110c3c44161a84a33920adc5f7077620841aa8e1082ab1e2c226415387fa312a09ed409026b092409a83b907363bda09aceed06e242e2099cae3019b1ebc5724065819a0192093c389183204b4568411fa5c6038207fc0ff032901960328eba819b033480483712009019e38486ff00cd045e75a8fd307463f2207fc12f022103de3c186070dfe15f4397921511c503c60e381b90361035638a87131bfa1ab4321822b06121ae2063c0c701aa42241b8908c81ab0ee41d1909681a739141d183ae80cb3b041cd8ebc804301940108fc507463f3a010c06500420dc47e040cd87460ee480940c79db23b5c1cd8edc815b1ed414b89ec814f22ac38940a3802a31ca04ec92f19b9023e130834280cf1c1486f402d805a06e429480670296046408a86ff09f210a456e402b80561a3440785ca80cf10f438a402d837a00b408a8122805b06f40338745087e4dbc08a809d0b2e0ccc016808f0ec205443849014813b04640a5936f00ce06e40a4842f037204640a4818b0356052c9b78067087e031c0de809d0282359c3d2875d05aa0c949a482f5044d02760a5936f00ce4edc04dc2bd0281023e7e88fe10e120b3a033c01503be0f7c0dc81bd0a5212fc8a380e126de0d5c3938067068e20a408a808f04ca1d8414b82e0811f04547e88fb10e122f9c66887b511d62cdc62e824105223c6c5c780e90875019e9b780e1037a12fc08c801503be10fc0dc85971b064c941148437002e3ef40ed8fd0805b00040dc8ef50e1206f40a58cd1022a1ed408c8529021630747598387097e131200bc001087a005c033802d0c223bf47668ef500021c2408c815502c23b0c76f82151daa18d402c841f08e63a940748ea30482026c131807d04b205341fc4017802e00040338efd08a63bd401681611dbe085476a863500b210042398ea501d214c2033c02d002e057c0a8815d009a00a400090a1203a046410a90810c6a01d43ec86df23b6215420482f325ad00b6775801702be42fa00bc43d0003000400b802d005e49448d8940908a600f402080670746412c79e8fc702320c2c0778709011d019e00b802f281201047e8803d1e8a494400291b108a600b43378119022a21bc07789ed123a01f4131829b05321b8c3d9813d02160322017c1b7005a000400b80c7009e4ac426a84c7037e00bc7208fc701c204640c5814b0aea057484781512016360c0a492b311ae07847b1844b11220502017c017009e06fc26384d5256200b406383a31cb243a47e88119031601540778f45005e001410d815d213100be7e88151243240540ae880d054a052484c86df05e6361442a9076805b00047758ef506fa145c0c58001002e3bac77a837d0a2e4ac47598d27018e01547518119022a00b4033918111ae46c4766825b09aa06fc1208f0d1b062c9c4f6860b05823b0c02b802e80cf031c00080171a4e3bac77a837d0a2e015408a811901de3a8c38492b11d66019c92894091d9a01f4120826301360a04785871108e217f204dced525f22dc2033c0c70002005c6938eeb1dea0df428b80550232052c75192b11d66184426a81bf01c20c6403383fd01ba0e740a48ec302a63b7c10d848f1d9a090453d812d1611019e00080170c223bac77a837d0a2e031c69380550296135407083190e2206fc22980ef02321c2408b8399073a21cc0a492d523b63b0c76a87b70815015601e88d720865022017c1c10206027404c87cd102a075a00bc001002e3bac77a839b1e09005e00b83710746431a00bd0df077242d2000c017005e028c04d807324d242140638009057e48fc812800100aa20648be8067038e13fc0df815111ce49447ef8f4f20c2035401385ff0bd2075420a82b51349019e00482bf204a019c26b81511fbd005e01780a3018e12440e3801702fa004400784151b5e17a41f891a50655028e73b86110809026e0178f0500e7184431d807301a60fd2039c19b0c2250d48bb81c7001e0fdc0df81b0805f01cc004809b037e24ec04d81bf24a23b34302850b1d86142400084ff038e138c69380c711ce3a8c934802f1daa015440c917d03aa0ad42cc8f0d250a095a04dc8d11daa3bd46e98ea5057e48fc4558ec300023c2c180827308ea304427d8b8080e70dc4004807300ce135c7e88151057e4052039c37109c614242858001202a05449348fd120ee490c241871921d1005e00b91ba80cf104c20885e908fd01962908eac802710fc01b82d1002500fe31b870b056500ce01990c5007e4ac47e590bb00ca3bbc039815102ba403c22882150e1241cc85d80651dde062c7268e4b00ce3e140d1809b11ae502409b81bf09aa131c4218001029224f47a0829d056618dc868409ba5623f2c01e80431b063d0482781bf048246c4229808f80fa247497a4067818a1efc0628e4d1c96235ca0484c7108603ba032c18b25623f2c3088e4d1c96498c01b88f121a603ac2298675026e1c247c28f4100020214123802d0f06028a01fc00900ce00dc01f8013a56e004c8f3403f80ce498c03281bf09ae))) (q (ReplayFast.packedGroup 6 0x8ac33f80030aea20bc04380a5018f459c077400b82de002c02787108017021c000816f0012184432d822b03160454063904301760d640058e01012e0ff41b58361029603a44498177012e034c511819d1621031e0b780090316131c308865b0456107408a80870002135c26a80ef0296046404b871101c20ff405780c70436033496f8b3901ba0a140698a23033b2a9c6398b670b161b6a069cb39052203741428b90819b03344b48c5e819b2f7c52e8ce102121e0c7df40c7812e0ff40438917167202f6000886f0746090c11e40af850224da043c16f0012062c03d8077098e135426b81f1010e184432d88f1043e0874115884305da245c16c809707fa02f459c810f05da02bc15c82bb1b5642b205ec14b175e2bfc4b480ae810f05bc004807703e2135c263807b0316021c38a80a520a20b64352846106d21dec00682371b3a06740a580dd04b2054a043c0eb073605bc00484c70316025c2398d7d01ae01564178714805f0634066806102de13ac043802f01da09b41b185f709ae063a017c0cd00c205bc04381b3031a201c1ce81fb02920c0c03292b109aa0334030816f079606cc0c68087100e0e743bd870d012e0c0c0a48b51018e02f427580d30e2a00bc2ca81b502e20152069c66d04d620ba063c0c72562131c26a80d3105e00020dac3cb0436123c0da87831b562a020dacad5059a2a0a069c3af01a60ff4770878315a905c61b383590ae6467c074806f042208541778d011c3238741d18d12810f033403083cb031a05c4128870b1156021c12a83471a0206d212ac0cd04a205c433886ad067d021e03081710cfe000c27581ab02de214c04386ad0411021e03081b30ef60e4c45b82ab04d64fac3cf808684a305c403084eb02de06cc17e8d6722ca4a043b7835306be3844577905482e301840b78711009e1c52066cae5019a05c4571418d801201840a58aad15ca1ebc571811513be05c608c8777027205c45408acd029a214c549833b0212063429481bd03222afc2c4829105fe2a2403881a50aaa48e4010418d90a62a4c0a68139150200241f08abf04aa0a445508a89010219949b781f902da36840c64171823205c43bb85850216442c3fa87f910f609440358ad3012e25ac99484490e4e24c455f42518232442c3fc887b021614a40c5825115260b0c39384c084a3442c3fa88dd0b0a04e454083df07521ddc19d8493066a0a444d6812b15422a2415083bf03f2025c19885b30e961e6c35d82890e221c4c4c4860d0d4a1a4c8b3865b06d6094202fd3e918ea017c556429f9df23bc42728ee4853b33443da8c2d18d90a661c38c6e84bb066c07841a988aa14e20d1c43113de31ca0adc14b0281002e0bc80b1001505560d18c3d193e0dd4a1285a7025e200c40281dd193a1fdc3f98015164e045414b8291147e329c5bc810903521b4434f825d030214a4172816d0102199404a856502aa081c63e864502b509fe38487051de507760a581dd04fe018414e829885373cd428086730356193214cc1dd036609fc14c806102de013c30891651ace0bf4388835306be4a0457786b8853309fc0ee829903660184004871502320a7c14d82a38d5a0e7214fc1dd04fe018414ec14d11310a6e18184851bee019214cc0610e2a078408c8149248e05341f941e183660e740f08619246d0a1e3848705202509fe65386ed187909e60d9814084e703841e484d284070d541ae820284e30cdc0a782fc84db01840d9877b01da0d3c1b1826b083906d606b80c6834b0644027865b034a265438841a586b206443bc818b037a06dc1a5865b0e221e2c1358575265a004426841919c021a941ac871106961c5204bc09701c7052c6254097812e0464563409781c633141428b81074a01841e581911962025c0d28c11023a04b4616826c834b1f040f081a5196d064608a814d196e509440287f310061fdc2d8812f01c633140d981b7036214a41428b81074a292c0d48bd109d6214c661943d1092040404a819119322c6459681b523423dac2eb419181c63314275828517020d8c39b82910bae2cb2071c3a90f5e330c0c88ac704e232c40a6885301c632dc5e88a4b067650ec084825d0b12109a138c7af198606445638139165a0454525910b0fea444472b8c1103fa0c6a136c115149509ae25684a90a9109a657180cd15590986257849a833b06748b8416f8a920022027c637009e1844115818b037a06dc47888d70972131c007800b02de03ba12fc33b1169096645a8109058d013e332804e802f1bfc38480171fa1095e44d8ca684a7313458b8a2d18e21a1c620424d886635aa125cc7310923a3a124c4490b6a11ec4cb8870814b35540de80a4846f0d6c17c82ee846706e40168d83049a4eea030c66500c1076e23a8f7480db11c423c8f7680c301840a5806d03c20d1c124406d8e261b3c6fe936f0cfe000c0d9811500c2052c142879f00da066c35086a90d4a19b4128839f0e4615c2036c1db02324dbc0d982e5050a10fc30b8d5504160fe2030c11902964dbc0d982e50cca0204389806d049208cc03092d5046d08ce040806d04920ccc1194249810219949b781b305ca15ac11bcd5518f901b60d9839d068201b2119c1b3022a076c0dc852902960b9414281fb046608dc58a8c55047728a41ed8aac846f0ddc11b89ab13da0a444fe42379662) (q (ReplayFast.packedGroup 6 0x7c401b808b8a1a022a055c131081102461378c24811705340094037801200dc0b78119098e052c0c5803b05b21c52042c4d5071d01fe23a809680b74f045bd40359df23af41808ed080630ccc0a580ab036e053408c8031006a06cc0d881bd04e200ec468822700ee130a01ac0310156045408c814d0296108c0a08853002a13e40d0803500b60cec2a9405b87ce16c40978115023231d4514808b176a0ed4402943b0fa2153c0a984f4806b156419d83e100bd00c60558119029a0ccc0a580db00620024294803500fe021406e805b03f60f74092808a810b13ac3bd80ab0666052c03f8d01023205340a484ed056a036c004818b00620bec04280910d96013c385889104da000438b873703f640341e980f6812300240c5916506ba0d4c04f40858e2a0244263882e80ff02ac19980db0012062c15182f3006a02ac19980db001214a40a68031022a04640a580dd047e01fc042825f079e0f3419d81330d8205cc2d8812f284a200c40288090fee1f4414784f50e96153c25184a50ed64fac02981cb168e29bca16822d012a0d441b181c50c4223143aa4085847e0bcc6398c75155a28a4045858b0b5e05cc09783b5070e2014404943d28761f440808103176a0cf41478545107e1d2c3a68b15038a1dac1a8822d00a501fe055814d006a0ccc0a580dd01b6045408c81dd00fe014c0428c7318ea2ab4514805f0b0e16bc1d9812f119650f42748bb4810b02ac01a833301b60024048825e80bf2ab4097805e80ff07740a5807f012e112420c83d318e62c542158a28806b0ccc05580db00121b8c08a8119029a12d40a5813910a602146808191017e04741a180e102360d5c1ac80350696262208ec0db0012214c09c81a526a1046e199834306a6047205fc33301b600240c8814d0296021442981390dc6045408c84b5040207e408d87130e2215ec34980bf0642047608e833b0a220a445a9411d98ea0ef45568c3d14522db40d38bb48237013c89a40db837a046a055c0db015605bc199801d8102199400e83050a6e4dbc38986431bfa0184187846b1b3231f206dc0ab01b6052c0a085a1022a0a3406f8119019e103206fcc5f125e3382067c7b1025e16c463987d3070e0e84067874b0579036e055814b002a036c1cb82c30e4e045408c811d05e207040968c5501be317a096cb510672306c50d83db18290476199814b08460684096819d079e04743b18cf50182334208ec7b30ffa04d466b40db8156052c27c80db18aa317c06f8c75055a108c060885081bf005458a8115023208ea06dc14b09f200544b4833b0f662f5c5818beb022a04640be83db152502ae199814b022a02ac06d811d002a0f7c08c8423025a03c40ce833b036a037c5f541b581b60ccc0a581150156047400a83df0232108c096819d067603c43d98be701bf0e5c15380de833b31d45148c55162a06741c190cf018a4cea096c1c1086a0ce40968c75145231541659296833b31d45148c5518da2c546a987f522224a5c09591fb05262db208ec0db0156056a06dc0db023204740dc82d70d5a49448f3803d01de0ccc993807c823b071c0f38009066649bc29b40db8666036c0dc811b8102199400ec01d040d036e199814b1a0202ac06d405b97a60ce402d40db8012071c44c82d70d5a49448f381190d1e491ca02822122761d0493489cc815702ac03084eb1132036c356811a81570ccc3e0814b1a0202ac2e0811d055a09ba055c3df040603c4055411d8f82052c08a85c10672064c08e40dba59607943e0814b1a020454169809703260f3c5a8833916be286c06d8c14832728a45fb8c55155a24a4639411b8eb6382c365811a826b23bc44f408580c207cc2a4885307fe3402029c24516d900ee212854909ae1354263818b007604d408a800302ee000486f80671fa242d487480eb01da180c3da86271f163d144e08103020e193c029808523f905de0db85750c2e0c243398df702ed04d601d818b0a9206dc21284c7000615d409a80010c2e20bc339817783261aca09ac03b0006062c08a84250a92135c26a84c7006e03ac07682d901c2019c20687b5026a3e5c7a78fdf218e0214084847317ce1d640bb9084826b0e6c7e38c6d010604241e98c2517ce0d04847403b831615240db842509ae1354263867f01c2050401d81f70dee04d401b81b50736391c2ba807701da067479f41b58a92135433f80e1007607dc09a80eb0dee135c2998f8f022a03b43da8f47021214545f3817720f500ee2a484d50cfe038401d90e30f06019c679403b8a9213540c5842509ae131c37e803b0a92135433f80e109de04d201dc1b7006e01dc07580ed03e215d437e867f01c205040ce8f3b1ea200ec789419d8cfe115c1238ca707da1654225833f029212645a141778426083a094c7d713a900c600480870016062c0ce8031136a04a41cd8d1902ee0012094c9b51a4205dc7654031833a0fec005808702de002426b8021088204d425a81cf04520894094839b036a0c547848719006106d600487130e2a4b5405280ee82530fec005808702de002426b8021088204d4094917d114e06743718ef30c4e357a0cec3fb0016021c0b7800909ae00840c583a3077239547298177045208940a8806502323d7a0bbc0092302010c09b871481a73fcc0a88fb4801705bc004800b036e062c26386110cb6) (ReplayFast.packedGroup 6 0x2c000854907e24a3c1f98dad0bda17a4077800f03c61f0496a898322b9002e008800d001600040048119022a052c01f8013007606fc9288021105e019c011803d11ce16f409e836706b2460c07082ef059d008e33780ef00ba2cac0628a7f165e2c4c4f685b522164a9c69a4021801206fc000803f04d60ba41308065240e00840a8827f0a35004e004803f0232003400080110e261ab438a867f014a20bc00180ef04d604dc3f3807c801b0004008856d0ef61de41b7800d1b2a052c0a0803f01aa0892008c18b0011002e0048011098e20bc0df84d50016052c6e9803f01c203bc4738361247e026a008c0010012152492885090026355a005c0010012002c2a484ff00a9002e0008009037e029a000c02500221844004865b0456131c0c581b7000219fc052882f000600fc063857480030094008814b0c22002432d822b037e002c26a84c7031606dc95885290046045400a8d0f008a000402d80ef2862096c0e68119018a374c2ba918104360844a2a8447009e1aec04b812b00c605240a380fb019a0ca42d6874b0065016e05d9420808b23c410e891680470094008814b004600240df800b007e1c44000804501d21a4402e821b0062091c798404f807e00c41d74045804a004400481bf0e22013c01f800109aa038408c814b0c22196c11584c703164ac407788e7008a02c41b0805b073a13dc0a4817080b700240088025009e062c308865b045600fc07780450162131c473836106d6224c0088025029600240df800b09aa01cc72382390b8d008e30880250012004432d822b037e002c26a84c7031606dc9588529007e046438886bb009e0fbc20e805b073a1b2c59681c102920c0c44883af031e08541a3802300de4fac0b880c50e9615d459c84470b5a120443687d103f60a3a02dc011004a0024388804f07de1354070818b022a00fc308865b0456131c02d839f00ee1f9c03d827b15ea0a0c9bf407b81de239c23180b506c20dac44940778022009400481bf0e22013c308805b031604544f68119007e196c115800b098e4ac403b80ef11ce01cc6cb8d7102122ba202dc02500220024388804f09aa062c01f86110cb608ac26392b100b601dc07788e706ce0d64177821b013d01de07484a080b71aec30880250012004432d822b037e002c263818b036e14a43f3809727d60aac3a589990eda027c4fa81f906b2133c0958575018a111c59c85ad0067159c1474011804a1844004854924a2504416891b12812138c0e3891701de046408a814b0356114c008800f018a00cc388846d000218ac31b8f9b015e112c04b80e5058a088405b805d13da016c2938273034603dc2da8b1500db14742898d3480b7098c00786e30a1a491c0a283410e8a1e040d785d88067002401285490e16016a012c611001219a40a780330a9246c40e3814b035601b4012831880db00242a481c7019617cc09d83188067052c00480cb0316131c212803309aa0384004818b0631017605e830a806720bc04440258cfe000c00486a5004a05bc0c583ef02e9009600486a5019618f42f98621066e09c495880a5065a1de4230819b0cfe000c3088529038e093c2838175061215e49288119056e00440078025093a03bc46380e504c6017415a806d0066292c6258495196100ce004852901b201dc019851b022d00ce2388799006501de6388a6b092a334a036c00500da07d440c917d03a2090474f8f1702a23c7a036c0d31da101761a38747011d016e0a68009031606ac388867f000646c4230865b06d900fe08d80db00f60b5c01b8217043e00fc00a811b0102053408e8191023e017201fc03702361b8c06d80810a5200c4038803f00da1c4407b821f043a085c2f282d111e2053422980f3010e043c02d90690152423a036c0eb023600dc3858031043e3fbc04b8077211201b484d4077899a076c848405d806e046c06d80310142021c075821f042e42448448f7520d203b4317847501ce3cc201fc037023606cc01f860d0e1601748b2835306be087403b81c9041101de01b803f0c1a020408d870b05fa19fc001829a807f046c06d80d702361c4436580370c6e020408c80ed05a24ac40a6803f031e09b202ec037023603ac7f780db0062183438586951e6a021c10f9091211201fc7ba40378102498c06d8081006e01ec03b8119022a4acc291812d01161de402e412d80ee086408d87150296078424b82bc811700c403880810a5204ac0b587f10fee1fbc888814b022a03dc37d8c7514de33e4a12910b12da053409040778102036c8af811b0062022c02e80871c3500de08d871501b600dc3528df6806f01dc08d87150102116408d87150cfe000c0a580db029a021c01b877b1b76049607b812f01b901de03b811b0e26036c281411b81b60204294803100e204940a5811b04e2050400a812d022a04c2096c14b01b6020408d82710282046421181250a5200c40a68853022a10a208dc14b00ee04b408c811a825b052c09280810a5200c40388115025a0054098c13119a104b6294855b19a204b460e413182620ddc60e8a668263289c46c8b12825b0de414c41258296020406d812500ce01dc08c84590237036c040814d02350496018821f029e1c24379909a8237130c01d40f78296046413440db887e02060408008817f09e40d840ab8156487202ed15f00ba)))) (q (q (ReplayFast.packedGroup 6 0xfec001846f105a39b438087b48033004400681150232277414b89ed002a20ca00bc011022a04644ec80130022045400c801713d900660b98011022a005405d808d149a29142239425093e16c483140178026004400083e307ca003408a838b002e1ecc5244017822a0a5c53540138022052c08a8a1f022a052c008811913aa05cc0068a2700020f840cd85b50042444443f87e9238e27cc5098017144604a424f852d002622bc5bd84f510f60d3423b884e802f08d400083e307ca005c0a180ed01d2067c00c4021822a052c008800d144e00041f0819b10ee004c12e8a22803308ac00c4013822a052c24f852d002612ec132872704ee31cc3d582eb1459005e0cd92d308da050c0f487672661004600885308027127c29684bc8023004c2c2810b0022052c08c8001012a02ec0c187f52222099c010801714ea2c5c6a5825d1621008600680110026042c1338585012a060c3fa91110002052c08c8aab18e2352c12e8c5c802f0034008801304ce02ec076800107c2066c0a5802118e6000403383c9037610cc414801680430e0c0a5811900021e0401887ab01e2007663180ff1355004e133814b002200041f0800d18a631641db801100020f840a5801304ba313a00cc1c7000203b4231845f040a103a009c38300020f8408c8acd0022052c62c83b5115e200c3fb800d033604540d88df3012a092c0c083c904c9004600083e1001a066c0a5811506f203c40d881b31be6025405d801100260064a12880301921fdc3d9814103020f243b040199282331a009c00101e206c40d9814b072a0682008c119159a0e54287400f84ba0002006c7150cca0002003c43d00cd001604881270539000e0018005007e0032002c0050002001c06d8206800f000406d80050006001c7788611001e02cc75e804109ce07641e081b10366004422d8ed080233af402b800103da0044179876d0069004631a8038801f00140088007000600140348ed100b218d400082f3062e0a7c01c40058006001401f8ebd0062003c76c8001037a06e42948119022a052c1a081231d5a2484132812f07a22b340868c1d13a5003e75e8001037204640fd40058002000c00280db001b00c476c4005800210f40028001037204640a4803f06260892002c0010372000c002811902920c44186834104650016000817b02f201e468c40038026001403880070006081c00c82f3003a01a418b800f24ee003483a862520f900761799011043649dc312800d20320c547f9401980e2000c103861100260014003801120220f04059821b008249dc0ec8625036240640d9876c802304640008149248e053412e8d6a8007000421e8002801b013400880008007004c1998005003204640388001037a06e429481150296062c14e82870dfe019c6c181490006185c6aa819901de050415287790019006600081b9000a001c3718715023200646c180431c2a404a00cc071000206f46aa80ef018a046433f80030296018437181b90a52004c1998005000e01349fc80dd01ee2dec40287f302d200a403a9257115a006457c9012803300040dc8149061a0c4c1888341046617ea009c031000a01c40008ffb0296045400981bd07d2081c84a866502be3ee491e8001037a06dc0d8885304f1004e7fd8115029600040099095087a167400e829c8027057c7dc8115022500160958071000a061c0098001087a0c3c1144013800204ac0388005030e06f47228157022a048c0c581190372387c70e8013087a0f94903859d01f20aa409388e713ea00640774013803a0002008d2ad10a9002e0a58124800b01c40029277004e00a4005800f8436081a005c001037a045445c8f171aaa10f401683c90e2a0b7429940058002001c02680750fb201c40ac800f000a081c10a9074800b0004003804d00ea1f64007815123b6004c3ed917d00e206f400280ef022a0044005812280233ed40088fd6802713c43188408802300040dc820d062a08543c3842d0ed9003e8ed86df0c6a02aa002c151000e013400080750fb21b7c00780e91eae2c347da8011041a0012008c001037a001c026802b1aaa3f42007c001037a013403a87db22fa0344005c001056a0b7c16d80051a8e0754305843d21c5001e000803f1dca002c0748f7f008e003c7e08007200a055c0ac9089216206f406882b505be0b6c85c800524ee030c2e54007801e3f0401f8ee5001603a47bf8047022a38d4718800113924a240de83e1040e42c40b1908900d2001c16d906f2856001493b804b002a00ac85b82752169003e00580e91efe046401f8ee50002057c0ae8151005242c4844900503724acc0a48313217641bc319805124060e02005c03f01de002c0189089000206f47728f37004e045421e90b3001e01240a880751f821f6c091917d056a0b6c6a38004801f002c000843d21661c14018818b037a06e4294814b022a046471a8e31200a0a741528d830d5a1c54006c0fd03fd002e08a8119007e3b94858816302b2057c84490051f82018c8ac831703a500263d78c2680030004006800b001202140a58425001e10e2000c001006e002c8c080010972134438980ef24020a040eb400d80160034142803f0972134408c820a801f002c0008011001219fc9f28003098e05da006c00b23020024000800d037e046c11288d10296046401d400d8012) (q (ReplayFast.packedGroup 6 0x52c08a8119002e00c400281b900d605340788c7303ba157c2b080970892002c0098feb00221fd4717911111ba04ac3f489d10e9631d40c98053076a29dc2039121001e11d42154013829600140a68231002d004600580070006000400281b900d6077404b8449001a16d400b814b18e60e1c3ba80f10aee053401f81731fd61fd43ff884711b600440c48789001e19fc0c2824d0e290046002814d029612dc62a400f82962c52005c0170296000c0008005037201ac639838701e215dc0a6811516ae17e40b24005829600146398c5f002a00040018061000e052c08a811900bd001601f8031002e00040018061001a05cc003814b0f02162c1c381dd01ba002c2d889ab000a0ed46a5943d12de3154401880b0202040c08381bd0fee23540d6809710920d142248db7012a026439384a301de1e2406286890d02115c0bf856e800b00040018061029631d2001c003022a052c5148003022a00143fe80050006045400780110591003e0018115000206e40f982c8800b008c001c14b000a31b40038005029630f40028019001e038c003800d025e138c0a581150a6a1124243800307f614142b780c50026094c5b7822f0512041435d83a10491004e243800307f600341da86bd0491003e00c84e3000a052c0d9801d002231cc00780210026310a010c387001a04bc01889aa801f00140a5801909c600740088c730b1600342d8800f00421a1c0128b0f0a5a059a00ec14b000a31b200cc005001a052c0008019004e00746248c5d0b6a06e40f98c730052314c48887c117e900a60078018804f006400280070296000461b81b903e6077200ec019000a052c00e8687162a0096243800307f6112400685350b6a06cc0a5801518e6004c01f80251fd61fd43fd886910ca11f4691831e804b052c08a810b16ca024c132401d800a038a00cc005029631b4003814b00020074078814d0aee0f7c639801903ba0e1c86787fb10ca052c3d586851372313200ec007029630dc6228c630d0e1eac0518b108033052c3d58c58800b00143dc8001003206e4271800d029600740f987c10646170488587f5222237646614021800e077200cc019003b00143d9814b0282005414b8b4680330014006814b022a06cc0088013004a166a008c1b3000e046400083df002a07cc0de84cb0022052400c83c905ee19c40cb4019807e052c08a8123068e1c247224011800207cc0d983c304fa00b430b8198800b00341d38007194e1624008800517ce50ec66d4011801a052c00887c101063092008c00101e20f7c0ad4005806200441bc800d0296001466f812f1356137c66940058296045408c81b3002600640f983970a520bc4002401385ca0002008c797001a001c0a5800102820f7c00a80f10342070c12b400d801a03d40088119000206340dc802e801b00340a5811908190036006811915ba03d4008811900020e44017400d800e04640a5801315461b8c008800d0819004e37181190f76005414b8a808023045408c89de801f00040de81b705d5003600a813e800f00440a58119155a003c00980110296001c6398021001a00743cb87ab032a02e4629401d8042003c00980110296001c6398387023200c4013801d001e001c0098011029604540678c5e804f00440a58c54804300440a5800100c231d400780110296001c6398115076a1f4c0068c54800f000412e80110296317c008814b02322ab4003800d0022052c62a812f03e600540098011029603042968b17070600c4a2b4007801a004c008814b0232001c62a8c5f155a030463a4007800e1a64355801102960464010833f029206a40008287086e1c240014013822a052c51480118022000408a80070d4a018400982c68023004c0088023822a052c3da40138022004c00386a5001a000412e811915ba334488587f52222509466d4021800e1a9400686ab0296045408c8001036607cc29481b903320012009c01303360004078803106f2052c06e800b13560f842974013833600040788011036601840f381bd003100460cd814b022a046400086e30022004c0108023081a03c4012c0cf01bd008e00986e3022a0b22010c013022a0084009801100021b8c0cd814b0232442c3fa91110f721ecc08880f102c100863dc87de8027066c00a8013000203c414b8b38802700540088031052e14b408a811913da34ac540401180220054006829716610046371819b0296000400881bd017d0046371859a801b0f840004007800200440de800d037200b41e48013000e006414b87b900420004008802d079206f427e8b32804300340088001037206f401683c90026001c00c83790296046486787f522220084a12840c80431ee4670401986f2046456e8cd1219e1fd488894250139001e006814b18da004400380008027052c08a8a29001a004408a8001005a0f241644011802204540a5800107c2004c510800d14a6066c14b89ed002a295c3d582eb14b1004e008800d022a04640098583002e00644ee89e1052e00544f640198022004c2c1800f002e003408a801914be29a42d38297141e27b405d9035052a27fa00cc011002e00340a58115002a02b200bc14b10a1004e000825d0026004400083e307ca003408a801714b60e2c4b24017802e004c00c85b502e60044006814b022a509424f852d025e200c40287d109ea) (ReplayFast.packedGroup 3 0x471c671892503fa306a005c14d0013003400283a70002000c03081150016002452a8a6d002a0e444f68a5d11ca169c148874b03de233c5064009800a002c0068119001e16dc0088cd522161fd488891c703be07f40044011801a003c2db8005000200541c880110fea4444a1291c71672306c14881fd17210046002800722162cc458c8c9c801f00141bc800b006200040018061001a33e466b83910446338a005c00d000a0e9c000800300c2052c08a878106f60c9c3d781212216173c06e87f5037203c488880971bb21fa430a85b518520914095806d077e05b44e880c50ebe1ab414540058002000c030800d000e))) (q (ReplayFast.packedGroup 2 0x2c640808259068a004c5a287af168d004e00481b7000206f40d8803f0012000c00086651aea007c2204011801e1fd400484b5001a00141d3801510a600440098589163250ec2884013801a001c0a58155178d004600787f5000e327c58c8b38801f00240db8001037a06c42d18005000601840069111284a) (q (ReplayFast.packedGroup 1 0x5442989ed141a0a4443e89fd14361b440b681f90cca1a7c2fd8da103d5001e0058001001206f4002800300c2001c08a81ad001e1fd400881dd0036) (ReplayFast.packedGroup 0 0x31000200240de80050006018400681150016001c5378a5d055e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40092 : (runProg 6 (evenMask 217) (s40092,get4 s40092 0) p40092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7348,(R u1 Z3 1)⟩,⟨(R u84 Z971 84),Z5114,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1783,(R (R Z5669 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2523 49),(R Z6418 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3718,Z7613,(R u84 (R u72 Z186 72) 84)⟩,⟨Z1193,(R (R Z5219 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2003,(R Z5767 u103 103),Z2003,Z2003⟩,⟨Z2742,Z6668,Z2742,Z2742⟩⟩,⟨⟨Z459,Z4183,Z7844,Z459⟩,⟨Z1380,Z5438,Z1380,Z1380⟩,⟨Z2218,Z5958,Z2218,Z2218⟩,⟨(R u24 Z2856 24),Z6866,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z692 u16 16),Z4567,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,Z7138,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z7380,(R u65 Z31 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5141,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1825,(R (R Z5699 u60 60) u124 124),Z1825,Z1825⟩,⟨Z2575,Z6508,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z3767,Z7713,(R Z269 u8 8)⟩,⟨Z1254,(R (R Z5255 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u45 Z2090 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2772,Z6724,Z2772,Z2772⟩⟩,⟨⟨(R Z507 u76 76),Z4347,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,Z5474,Z1404,Z1404⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6925,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5592,Z1553,Z1553⟩,⟨Z2381,Z6210,Z2381,Z2381⟩,⟨(R Z3258 u128 128),(R Z7180 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3585,Z7516,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1107 24),Z5163,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1860 98),Z5724,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3847,Z7778,Z293⟩,⟨Z1327,(R Z5286 u103 103),Z1327,Z1327⟩,⟨(R Z2160 u34 34),(R Z5833 u103 103),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2797,Z6773,Z2797,Z2797⟩⟩,⟨⟨Z557,Z4415,Z557,Z557⟩,⟨(R u84 Z1441 84),Z5502,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2273,Z6048,Z2273,Z2273⟩,⟨(R Z2993 u124 124),Z7007,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4709 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5618,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6265,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z7257 u104 104),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7552,(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z5182,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1956 98),Z5741,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u84 Z2667 84),(R Z6620 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z340,Z3885,(R Z7804 u104 104),Z340⟩,⟨Z1350,Z5309,Z1350,Z1350⟩,⟨Z2185,(R (R Z5860 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2839 u103 103),Z6836,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4502 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1491 93),Z5531,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,Z7086,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z924 84),Z5071,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 Z1749 98),Z5642,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2495 49),(R Z6370 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3359,Z7284,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3465,Z7364,(R u1 Z7 1)⟩,⟨Z981,Z5121,Z981,Z981⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7697 u104 104),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z5232 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2035,(R (R Z5780 u60 60) u124 124),Z2035,Z2035⟩,⟨Z2751,Z6681,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z471 12),(R Z4223 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1385,Z5448,Z1385,Z1385⟩,⟨Z2223,Z5968,Z2223,Z2223⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6872,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z696,(R (R Z4579 u60 60) u124 124),Z696,Z696⟩,⟨Z1526,(R (R Z5569 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u45 Z2338 45),Z6171,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3183,(R Z7146 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,Z7386,(R u1 Z37 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5145 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1835,(R (R Z5706 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z6518,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3795,Z7719,(R u72 Z275 72)⟩,⟨(R u93 Z1286 93),Z5263,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,Z6753,Z2776,Z2776⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4359 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1408,(R Z5483 u103 103),Z1408,Z1408⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z2953,Z6952,Z2953,Z2953⟩⟩,⟨⟨Z776,Z4651,Z776,Z776⟩,⟨(R u29 Z1557 29),Z5597,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6220,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z7202,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,Z7533,(R u1 Z90 1)⟩,⟨Z1114,(R Z5168 u103 103),Z1114,Z1114⟩,⟨(R u45 Z1873 45),(R Z5728 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z316,Z3855,Z7783,Z316⟩,⟨Z1333,(R Z5291 u103 103),Z1333,Z1333⟩,⟨Z2165,(R (R Z5840 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2810,Z6799,Z2810,Z2810⟩⟩,⟨⟨(R Z561 u76 76),Z4426,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z5509,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6066,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),(R Z7014 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4722 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5623,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u64 Z2443 64),Z6270,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7579,(R u65 Z128 65)⟩,⟨(R u24 Z1153 24),Z5188,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u98 Z1968 98),Z5745,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2681,Z6632,Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4123,(R Z7809 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨Z2199,Z5864,Z2199,Z2199⟩,⟨(R u24 Z2844 24),Z6850,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4527,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3046 u124 124),Z7090,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z928,Z5096,Z928,Z928⟩,⟨(R u98 Z1753 98),(R (R Z5650 u60 60) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2506 113),Z6377,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7311,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7370 u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),Z5126,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z5684 u60 60) u103 103) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6436,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,Z7701,(R u65 Z239 65)⟩,⟨(R u24 Z1203 24),Z5243,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2042,(R (R Z5786 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2760,Z6694,Z2760,Z2760⟩⟩,⟨⟨Z491,Z4247,Z491,Z491⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6887,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4607,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1530 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6184,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R Z7150 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7492,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z5150,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1846 98),Z5713,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2589 49),(R Z6570 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3809,(R Z7769 u104 104),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),Z5267,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2780,Z6758,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),Z4370,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,(R (R Z5491 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u12 Z2249 12),Z6022,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2970 u60 60),Z6983,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4667,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6238,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3272 64),Z7210,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R Z7539 u104 104),(R u1 Z100 1)⟩,⟨Z1138,Z5173,Z1138,Z1138⟩,⟨(R (R Z1920 u97 97) u103 103),Z5733,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2651 u20 20),(R Z6604 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z322 u8 8),Z3868,Z7792,(R Z322 u8 8)⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨Z2174,(R (R Z5847 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2820,(R Z6810 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4458 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),Z5517,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6078,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3017,Z7024,Z3017,Z3017⟩⟩,⟨⟨(R Z904 u20 20),Z4731,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u80 Z2468 80),Z6280,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3333,(R Z7267 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7598,Z141⟩,⟨(R u24 Z1158 24),Z5192,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,Z5749,Z1983,Z1983⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4149,Z7819,Z406⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨(R u64 Z2848 64),(R Z6856 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4542 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5543 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6134,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),(R Z7099 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z957 u20 20),Z5103,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5657,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,Z7323,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7375 u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z5133,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5694,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z6498,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3760,(R Z7707 u104 104),Z256⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5249,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R Z2055 u8 8),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2768,Z6715,Z2768,Z2768⟩⟩,⟨⟨Z503,Z4319,Z503,Z503⟩,⟨Z1400,Z5464,Z1400,Z1400⟩,⟨Z2234,(R Z5998 u104 104),Z2234,Z2234⟩,⟨(R u49 Z2895 49),Z6910,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z741,Z4619,Z741,Z741⟩,⟨(R u93 Z1534 93),Z5582,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6200,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3216 64),Z7161,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7498,(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z5156,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,Z5720,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6576,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3818,(R Z7773 u104 104),(R u72 Z288 72)⟩,⟨Z1321,Z5275,Z1321,Z1321⟩,⟨Z2146,(R Z5827 u103 103),Z2146,Z2146⟩,⟨Z2785,Z6768,Z2785,Z2785⟩⟩,⟨⟨Z551,Z4395,Z551,Z551⟩,⟨(R u12 Z1419 12),(R (R Z5496 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2257 12),Z6034,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2989,Z7002,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4687,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1581 93),Z5607,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6258,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3279 64),(R Z7240 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R Z7543 u104 104),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),Z5177,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u34 34),Z5737,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2660,(R Z6612 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z329 72),Z3878,(R Z7799 u104 104),(R u72 Z329 72)⟩,⟨Z1346,(R (R Z5304 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2178,(R (R Z5854 u60 60) u124 124),Z2178,Z2178⟩,⟨(R Z2834 u103 103),(R Z6831 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z574 12),Z4467,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1487 93),(R Z5524 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3025,Z7054,Z3025,Z3025⟩⟩,⟨⟨(R u84 Z920 84),(R Z5065 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5637,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2491 49),Z6358,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3708,(R Z7608 u104 104),(R u72 Z174 72)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z1996,(R (R Z5758 u60 60) u124 124),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6658,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4167,Z7825,(R u65 Z441 65)⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨Z2213,(R (R Z5872 u60 60) u124 124),Z2213,Z2213⟩,⟨Z2852,(R Z6861 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4558 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6142,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7121,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z5110,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5661,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,Z7344,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7350,(R u1 Z4 1)⟩,⟨(R u84 Z972 84),Z5116,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1786,Z5670,Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R Z6420 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3719,Z7614,Z194⟩,⟨Z1194,Z5220,Z1194,Z1194⟩,⟨Z2031,(R (R Z5771 u60 60) u124 124),Z2031,Z2031⟩,⟨Z2746,Z6676,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z460 12),Z4187,Z7846,(R u12 Z460 12)⟩,⟨Z1381,(R (R Z5440 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R u64 Z2857 64),Z6867,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4574,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5564 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z6156,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3169 64),Z7139,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3540,Z7381,(R (R u65 Z34 65) u97 97)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5142,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3773,Z7714,(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),Z5259,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z5809,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2773,Z6726,Z2773,Z2773⟩⟩,⟨⟨(R Z508 u76 76),Z4354,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1405,Z5476,Z1405,Z1405⟩,⟨Z2239,Z6008,Z2239,Z2239⟩,⟨(R u113 Z2934 113),Z6948,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨(R Z3259 u128 128),Z7181,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3586,Z7517,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1108 24),Z5164,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1864,(R Z5725 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z298,Z3849,Z7779,Z298⟩,⟨Z1328,(R Z5287 u103 103),Z1328,Z1328⟩,⟨(R Z2161 u34 34),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2803,Z6774,Z2803,Z2803⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨(R u84 Z1444 84),(R (R Z5503 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2279,Z6050,Z2279,Z2279⟩,⟨(R Z2994 u124 124),(R Z7009 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4710 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5619,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6266,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7258,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,Z7554,(R u65 Z125 65)⟩,⟨Z1148,(R (R Z5184 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u98 Z1957 98),Z5742,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u84 Z2670 84),(R Z6622 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z343,Z3888,(R Z7805 u104 104),Z343⟩,⟨Z1351,(R (R Z5310 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2189,(R (R Z5861 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2840,Z6837,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4503 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),(R Z5534 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6096,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,(R Z7087 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z925 84),Z5089,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u98 Z1750 98),(R (R Z5644 u60 60) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2497 49),(R Z6371 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,Z7285,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7365,(R u1 Z8 1)⟩,⟨Z988,Z5122,Z988,Z988⟩,⟨Z1791,(R (R Z5677 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7698,(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5236,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2036,Z5781,Z2036,Z2036⟩,⟨Z2754,Z6682,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z472 12),Z4227,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1388,(R (R Z5451 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨Z2867,Z6874,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z708 80),Z4583,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1527 93),Z5571,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6172,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,(R Z7147 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,Z7388,(R u1 Z38 1)⟩,⟨Z1042,Z5146,Z1042,Z1042⟩,⟨Z1836,Z5707,Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z6520,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3797,Z7723,(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5264,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z6755,Z2777,Z2777⟩⟩,⟨⟨Z512,Z4363,Z512,Z512⟩,⟨Z1409,(R Z5484 u103 103),Z1409,Z1409⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z2964,Z6953,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4659,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5600 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6222,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3266 64),Z7206,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7534,(R u1 Z91 1)⟩,⟨Z1127,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z6594,Z2626,Z2626⟩⟩,⟨⟨Z319,Z3857,Z7784,Z319⟩,⟨Z1335,Z5294,Z1335,Z1335⟩,⟨(R u98 Z2170 98),Z5841,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2815,Z6800,Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),Z4442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),Z5510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6068,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,Z7016,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4723 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R Z5625 u103 103),Z1606,Z1606⟩,⟨(R u64 Z2449 64),Z6272,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3320,Z7263,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,Z7581,(R u65 Z129 65)⟩,⟨(R u24 Z1154 24),Z5189,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u98 Z1969 98),Z5746,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2682 49),Z6634,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4130,(R Z7810 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨(R u64 Z2845 64),Z6851,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4531,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u124 124),Z7091,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z934,Z5097,Z934,Z934⟩,⟨(R u98 Z1754 98),(R (R Z5651 u60 60) u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,(R Z7312 u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z1023 84),Z5127,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5686 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3756,Z7703,Z244⟩,⟨(R u24 Z1205 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2044,(R (R Z5787 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2762,Z6696,Z2762,Z2762⟩⟩,⟨⟨Z492,Z4251,Z492,Z492⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6895,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z715,(R (R Z4610 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1531 93),Z5576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6191,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3208 u128 128),Z7152,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z7493 u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z5152,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1847 98),(R (R Z5714 u60 60) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2590 49),(R Z6571 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3811,(R Z7770 u104 104),(R u72 Z285 72)⟩,⟨Z1304,Z5270,Z1304,Z1304⟩,⟨(R Z2133 u97 97),(R Z5823 u103 103),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2781,Z6759,Z2781,Z2781⟩⟩,⟨⟨Z524,Z4374,Z524,Z524⟩,⟨Z1413,Z5492,Z1413,Z1413⟩,⟨(R u12 Z2251 12),Z6024,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2978,Z6985,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4671,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1568 29),Z5604,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),Z6242,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3273 64),Z7216,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z7540 u104 104),(R u1 Z101 1)⟩,⟨Z1139,Z5174,Z1139,Z1139⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6606 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z323 u8 8),Z3873,Z7794,(R Z323 u8 8)⟩,⟨Z1342,(R (R Z5300 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2175,Z5849,Z2175,Z2175⟩,⟨Z2822,Z6811,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4459 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6080,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨(R Z906 u20 20),Z5060,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5632,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u80 Z2474 80),Z6284,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3335,(R Z7268 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3689,Z7603,(R u12 Z150 12)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨Z1984,(R (R Z5750 u60 60) u124 124),Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z6648,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4151,Z7820,(R u1 Z408 1)⟩,⟨Z1360,Z5427,Z1360,Z1360⟩,⟨Z2210,(R (R Z5869 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z6857 u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4543 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R (R Z5548 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6136,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3051,Z7100,Z3051,Z3051⟩⟩,⟨⟨(R Z958 u20 20),Z5104,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5658,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R Z7324 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7377,(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),(R (R Z5135 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,(R (R Z5695 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6500,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z265,Z3761,(R Z7708 u104 104),Z265⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5250 u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R Z2056 u8 8),Z5797,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2769,Z6717,Z2769,Z2769⟩⟩,⟨⟨Z504,Z4330,Z504,Z504⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨Z2235,(R Z6000 u104 104),Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6912,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4623 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z6202 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7165,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7513,(R u65 Z67 65)⟩,⟨Z1091,Z5158,Z1091,Z1091⟩,⟨Z1854,Z5721,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3823,(R Z7774 u104 104),(R u72 Z289 72)⟩,⟨Z1322,Z5279,Z1322,Z1322⟩,⟨(R Z2157 u34 34),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨Z554,Z4399,Z554,Z554⟩,⟨(R u12 Z1425 12),Z5497,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2260 12),Z6038,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2990,Z7003,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z819 80),Z4691,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1582 93),Z5610,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z6260,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3280 64),Z7241,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7544 u104 104),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5179,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u34 34),Z5738,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u84 Z2661 84),(R Z6614 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u72 Z331 72),Z3879,(R Z7800 u104 104),(R u72 Z331 72)⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨(R u98 Z2179 98),(R (R Z5857 u60 60) u124 124),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2836 u103 103),Z6832,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4470,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1488 93),Z5526,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,Z7057,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z921 84),Z5068,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5638,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z3710,(R Z7609 u104 104),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1190,Z5216,Z1190,Z1190⟩,⟨Z1998,(R Z5762 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2726 113),Z6660,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4175,Z7833,(R u65 Z446 65)⟩,⟨Z1370,(R Z5435 u103 103),Z1370,Z1370⟩,⟨Z2214,Z5875,Z2214,Z2214⟩,⟨(R u24 Z2853 24),Z6863,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4559 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5560 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7124,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z5111,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1765,(R Z5664 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,(R Z7345 u104 104),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z7362 u104 104),(R u1 Z5 1)⟩,⟨Z979,Z5117,Z979,Z979⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨(R u49 Z2526 49),Z6422,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,Z7618,(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5229,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,(R (R Z5776 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2748,Z6678,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z462 12),Z4199,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1383,Z5442,Z1383,Z1383⟩,⟨Z2221,Z5962,Z2221,Z2221⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6869,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4575,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5567,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),Z6162,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3170 64),Z7143,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z7383,Z35⟩,⟨(R (R u84 Z1038 84) u88 88),Z5143,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1827,(R (R Z5702 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3793,Z7715,(R Z271 u8 8)⟩,⟨Z1278,(R Z5260 u103 103),Z1278,Z1278⟩,⟨(R u45 Z2096 45),Z5810,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2774,Z6743,Z2774,Z2774⟩⟩,⟨⟨(R Z509 u76 76),Z4355,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,Z5477,Z1406,Z1406⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z756 80),(R Z4643 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1555 29),Z5594,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3260 u128 128),Z7183,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7531 u104 104),Z88⟩,⟨(R u24 Z1109 24),(R Z5166 u103 103),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1869 u104 104),(R Z5726 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3852,Z7780,Z300⟩,⟨Z1329,(R Z5288 u103 103),Z1329,Z1329⟩,⟨(R Z2162 u34 34),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2805,Z6775,Z2805,Z2805⟩⟩,⟨⟨(R Z559 u76 76),Z4419,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1450 84),(R (R Z5506 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2290 u76 76),Z6052,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2995 u124 124),(R Z7011 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4711 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6267,Z2435,Z2435⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7555,(R u65 Z126 65)⟩,⟨(R u24 Z1149 24),Z5186,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨(R u84 Z2673 84),(R Z6624 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3889,(R Z7806 u104 104),(R Z352 u103 103)⟩,⟨Z1353,(R (R Z5311 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2197,Z5862,Z2197,Z2197⟩,⟨Z2841,(R Z6848 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4507,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5535,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,Z7088,Z3044,Z3044⟩⟩,⟨⟨Z926,Z5092,Z926,Z926⟩,⟨(R u98 Z1751 98),Z5646,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2499 49),(R Z6372 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7367,(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R (R Z5124 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,(R Z5682 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z7699,(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z5239 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,Z5782,Z2038,Z2038⟩,⟨Z2757,Z6683,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4242 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨Z2225,Z5976,Z2225,Z2225⟩,⟨(R (R Z2888 u88 88) u128 128),Z6875,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4587,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6178,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3205 u128 128),(R Z7148 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z7390,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z5147,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5709 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z6524,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3799,Z7725,(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5817 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,(R Z6756 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z518 12),Z4366,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1410,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1410,Z1410⟩,⟨(R u12 Z2246 12),Z6018,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,Z6956,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4662 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z6224,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3267 64),(R Z7207 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7536,(R u1 Z92 1)⟩,⟨Z1128,(R Z5170 u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z5731 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6596,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3861,Z7785,Z320⟩,⟨Z1336,(R (R Z5295 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u98 Z2171 98),Z5842,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2817,Z6801,Z2817,Z2817⟩⟩,⟨⟨(R Z563 u76 76),Z4447,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5513 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6070 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3011,Z7017,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4726 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1613 64),(R Z5627 u103 103),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 Z2452 64),Z6274,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3325,(R Z7265 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z7585,(R u65 Z130 65)⟩,⟨(R u24 Z1155 24),(R (R Z5190 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1974 u104 104),(R (R Z5747 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2687 49),Z6635,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4138,(R Z7815 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1357,Z5422,Z1357,Z1357⟩,⟨Z2206,(R (R Z5866 u60 60) u124 124),Z2206,Z2206⟩,⟨Z2846,Z6853,Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4534,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3048 u124 124),Z7092,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z936,(R (R Z5099 u60 60) u124 124),Z936,Z936⟩,⟨(R u98 Z1755 98),Z5652,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2508 113),Z6379,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z7313,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7372 u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z1024 84),Z5128,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5690 u60 60) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2553 113),Z6442,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3758,(R Z7705 u104 104),Z247⟩,⟨(R u24 Z1210 24),Z5247,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2053 u8 8),(R Z5790 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2763,Z6704,Z2763,Z2763⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨Z1395,(R (R Z5461 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2232,Z5994,Z2232,Z2232⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6901,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4611 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1532 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6192,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z7154,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z7494,(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1848 98),(R Z5717 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2591 49),(R Z6572 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3813,(R Z7771 u104 104),(R u72 Z286 72)⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2136,(R Z5824 u103 103),Z2136,Z2136⟩,⟨Z2782,Z6760,Z2782,Z2782⟩⟩,⟨⟨Z531,Z4383,Z531,Z531⟩,⟨Z1414,Z5493,Z1414,Z1414⟩,⟨Z2253,Z6030,Z2253,Z2253⟩,⟨Z2979,Z6987,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4682 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1569 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z6244,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3274 64),(R Z7219 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R Z7541 u104 104),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5175 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1928,(R (R Z5735 u60 60) u124 124),Z1928,Z1928⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6608 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z325 u8 8),Z3874,(R Z7797 u104 104),(R Z325 u8 8)⟩,⟨Z1343,Z5301,Z1343,Z1343⟩,⟨(R u98 Z2176 98),(R (R Z5850 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2828,Z6813,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z569 12),Z4463,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6082,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z7039,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z5062,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1638 80),Z5633,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6288,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3337,(R Z7269 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3691,(R Z7605 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1174,Z5211,Z1174,Z1174⟩,⟨Z1987,(R (R Z5751 u60 60) u124 124),Z1987,Z1987⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4162,Z7821,(R u65 Z434 65)⟩,⟨Z1362,(R (R Z5428 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2211,(R (R Z5870 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u24 Z2850 24),(R Z6858 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4547,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5551 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R Z6138 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7119,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z5105,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5659,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2514 113),Z6390,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,Z7378,(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),Z5138,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1823,Z5696,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z6502 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3763,(R Z7710 u104 104),Z267⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5253,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2083,(R (R Z5799 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2770,Z6720,Z2770,Z2770⟩⟩,⟨⟨Z505,Z4334,Z505,Z505⟩,⟨Z1402,(R (R Z5470 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6921,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4627 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R Z6204 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3254,Z7175,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3578,(R Z7514 u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨(R u98 Z1858 98),(R (R Z5722 u60 60) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z3830,Z7776,Z290⟩,⟨Z1323,Z5280,Z1323,Z1323⟩,⟨(R Z2158 u34 34),(R Z5831 u103 103),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2795,(R Z6771 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z555,(R (R Z4410 u60 60) u124 124),Z555,Z555⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5500 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2269,Z6040,Z2269,Z2269⟩,⟨Z2991,Z7004,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4698 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),(R Z6262 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3284 64),Z7243,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7546,(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,Z5739,Z1948,Z1948⟩,⟨(R u84 Z2664 84),(R Z6616 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u72 Z332 72),Z3880,(R Z7801 u104 104),(R u72 Z332 72)⟩,⟨Z1348,(R (R Z5307 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u98 Z2180 98),Z5858,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z2837 u103 103),Z6833,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4471,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6090,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,Z7082,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z922 84),Z5069,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6368,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3715,(R Z7610 u104 104),(R u72 Z180 72)⟩,⟨Z1191,Z5217,Z1191,Z1191⟩,⟨Z1999,(R Z5763 u103 103),Z1999,Z1999⟩,⟨Z2731,Z6662,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4178 u60 60) u124 124),Z7835,(R u65 Z447 65)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2215,Z5935,Z2215,Z2215⟩,⟨(R u64 Z2854 64),Z6864,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z671,Z4563,Z671,Z671⟩,⟨(R u29 Z1505 29),(R Z5561 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7125,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5112 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6414,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3456,Z7346,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,Z7363,(R u1 Z6 1)⟩,⟨Z980,(R Z5119 u103 103),Z980,Z980⟩,⟨Z1788,Z5674,Z1788,Z1788⟩,⟨(R u49 Z2527 49),Z6424,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7625,(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z5230,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2033,Z5779,Z2033,Z2033⟩,⟨Z2750,Z6680,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z470 12),Z4215,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1384,Z5443,Z1384,Z1384⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨(R u24 Z2859 24),Z6871,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4578 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5568,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6164,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3171 64),(R Z7145 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,Z7384,(R u1 Z36 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5144,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1828,(R (R Z5705 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6515,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3794,Z7718,(R Z273 u8 8)⟩,⟨(R u93 Z1281 93),Z5262,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,Z6748,Z2775,Z2775⟩⟩,⟨⟨Z510,(R (R Z4358 u60 60) u124 124),Z510,Z510⟩,⟨Z1407,(R (R Z5478 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2241,Z6012,Z2241,Z2241⟩,⟨Z2946,(R Z6951 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z757 80),(R Z4647 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1556 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),Z6218,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3261 u128 128),Z7184,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7532,(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),(R Z5167 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,(R Z5727 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6590,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3854,Z7782,Z314⟩,⟨Z1330,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨(R u98 Z2164 98),Z5839,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2807,(R Z6798 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R Z560 u76 76),Z4422,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5507 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6058,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),(R Z7013 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4718,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2441 64),Z6268,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3318,Z7260,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,Z7559,(R u65 Z127 65)⟩,⟨(R u24 Z1151 24),(R (R Z5187 u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u98 Z1967 98),(R (R Z5744 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2675 u124 124),Z6630,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z3892,(R Z7808 u104 104),(R u72 Z380 72)⟩,⟨Z1354,Z5312,Z1354,Z1354⟩,⟨Z2198,(R (R Z5863 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2843,Z6849,Z2843,Z2843⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4510,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6108,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨(R u98 Z1752 98),(R (R Z5647 u60 60) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2505 49),Z6374,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3380,Z7309,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7368,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),Z5125,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1800,(R Z5683 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,Z7700,(R u65 Z233 65)⟩,⟨Z1200,Z5242,Z1200,Z1200⟩,⟨Z2041,(R (R Z5783 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2758,Z6692,Z2758,Z2758⟩⟩,⟨⟨Z478,(R (R Z4243 u60 60) u124 124),Z478,Z478⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨Z2229,Z5978,Z2229,Z2229⟩,⟨(R (R Z2889 u88 88) u104 104),Z6876,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z712 80),Z4599,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1529 93),Z5573,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6182,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),(R Z7149 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7490,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5149 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3800,Z7727,Z281⟩,⟨(R u93 Z1293 93),Z5266,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5819 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,Z6757,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z519 12),Z4367,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1411,Z5490,Z1411,Z1411⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨(R Z2968 u60 60),Z6960,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4663 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1566 29),Z5602,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6228,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3268 64),Z7209,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3601,Z7537,(R u1 Z99 1)⟩,⟨Z1131,Z5172,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5732,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6602 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3866,Z7789,(R Z321 u8 8)⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨(R u98 Z2173 98),(R (R Z5844 u60 60) u124 124),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2818,Z6809,Z2818,Z2818⟩⟩,⟨⟨Z564,(R (R Z4457 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6074,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3015,Z7022,Z3015,Z3015⟩⟩,⟨⟨Z883,(R (R Z4727 u60 60) u124 124),Z883,Z883⟩,⟨(R u64 Z1619 64),(R Z5628 u103 103),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2457 u16 16),Z6278,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,(R Z7266 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7597 u104 104),Z139⟩,⟨(R u24 Z1156 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1978,Z5748,Z1978,Z1978⟩,⟨Z2705,Z6638,Z2705,Z2705⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4147,Z7818,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1358,(R Z5423 u103 103),Z1358,Z1358⟩,⟨Z2207,(R (R Z5867 u60 60) u124 124),Z2207,Z2207⟩,⟨(R u24 Z2847 24),Z6854,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z618,(R (R Z4541 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1498 93),Z5541,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6128,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3049 u124 124),Z7093,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z953,Z5100,Z953,Z953⟩,⟨(R u98 Z1756 98),(R Z5655 u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,Z7314,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7373 u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z1025 84),Z5132,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1815 u97 97),Z5693,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6444,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z255,Z3759,(R Z7706 u104 104),Z255⟩,⟨(R u24 Z1216 24),Z5248,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2054 u8 8),(R Z5791 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2764,Z6714,Z2764,Z2764⟩⟩,⟨⟨Z502,Z4318,Z502,Z502⟩,⟨Z1396,Z5463,Z1396,Z1396⟩,⟨Z2233,Z5996,Z2233,Z2233⟩,⟨Z2893,(R Z6909 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4615,Z724,Z724⟩,⟨(R u93 Z1533 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6198,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3572,Z7495,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1083 93),Z5155,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5719,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z6574,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3817,(R Z7772 u104 104),(R u72 Z287 72)⟩,⟨Z1315,(R (R Z5274 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2139,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2139,Z2139⟩,⟨Z2783,Z6766,Z2783,Z2783⟩⟩,⟨⟨Z550,(R Z4390 u103 103),Z550,Z550⟩,⟨(R u12 Z1416 12),Z5495,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2255 12),Z6032,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2982,(R Z7001 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4683 u60 60) u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1580 93),Z5606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6252,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3278 64),Z7239,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R Z7542 u104 104),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z5176,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z5736,Z1940,Z1940⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6610 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z3875,(R Z7798 u104 104),(R u72 Z328 72)⟩,⟨Z1345,Z5302,Z1345,Z1345⟩,⟨(R u98 Z2177 98),(R (R Z5851 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2831,Z6830,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),Z4466,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1486 93),Z5522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),(R Z7045 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z908,Z5063,Z908,Z908⟩,⟨(R u80 Z1644 80),(R (R Z5635 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R Z7270 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3707,(R Z7607 u104 104),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4163,Z7823,(R u65 Z440 65)⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨(R u64 Z2851 64),(R Z6860 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4551,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5553,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R Z6140 u104 104),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7120 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z960 u20 20),(R Z5107 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5660 u60 60) u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z7330,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,Z7379,(R u65 Z29 65)⟩,⟨(R u84 Z1035 84),(R Z5140 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1824,Z5697,Z1824,Z1824⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6504 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3765,Z7712,(R Z268 u8 8)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5254,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u45 Z2084 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,(R Z6723 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z506 u76 76),(R Z4338 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1403,(R Z5473 u103 103),Z1403,Z1403⟩,⟨Z2237,Z6004,Z2237,Z2237⟩,⟨(R u113 Z2928 113),(R Z6924 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4635 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1552,(R Z5590 u103 103),Z1552,Z1552⟩,⟨(R u109 Z2365 109),Z6207,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3255,Z7177,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,Z7515,(R u65 Z69 65)⟩,⟨(R u24 Z1096 24),(R (R Z5162 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1859 98),Z5723,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z3843,Z7777,Z291⟩,⟨Z1326,(R (R Z5282 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2159,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2159,Z2159⟩,⟨Z2796,Z6772,Z2796,Z2796⟩⟩,⟨⟨Z556,(R (R Z4411 u60 60) u124 124),Z556,Z556⟩,⟨Z1440,Z5501,Z1440,Z1440⟩,⟨Z2270,Z6046,Z2270,Z2270⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4699 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1590 93),Z5615,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),(R Z6264 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7245,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7547,(R u65 Z117 65)⟩,⟨Z1146,Z5181,Z1146,Z1146⟩,⟨(R Z1949 u34 34),(R (R Z5740 u60 60) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2666,(R Z6618 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z334 72),Z3881,(R Z7803 u104 104),(R u72 Z334 72)⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨(R u98 Z2182 98),Z5859,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z2838 u103 103),Z6834,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4491,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z7084,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5070 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5640 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6369 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3716,Z7612,(R u84 Z183 84)⟩,⟨Z1192,Z5218,Z1192,Z1192⟩,⟨Z2001,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2001,Z2001⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z4179 u60 60) u124 124),Z7840,Z455⟩,⟨Z1377,Z5437,Z1377,Z1377⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6865,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z688,Z4565,Z688,Z688⟩,⟨(R u29 Z1506 29),(R Z5562 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z6150,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7137 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z970 84),Z5113,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1782,Z5667,Z1782,Z1782⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3458,Z7347,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40092 ok40092)
