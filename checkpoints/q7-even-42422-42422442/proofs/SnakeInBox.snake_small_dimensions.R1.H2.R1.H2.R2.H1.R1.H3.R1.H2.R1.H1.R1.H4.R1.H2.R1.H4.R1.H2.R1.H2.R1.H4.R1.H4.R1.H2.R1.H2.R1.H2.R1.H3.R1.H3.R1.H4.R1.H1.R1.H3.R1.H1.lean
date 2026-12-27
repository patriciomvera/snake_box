import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342711) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 7379517368183718068248) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 16844980251) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 8707502788712033533960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11208417415) (lf 963877533110681628) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 1080976071224557596) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443416773) (lf 1130494775464869902) (lf 16443416773) (lf 16443416773)) (node (lf 17249001705) (lf 7305649321597894688782) (lf 17249001705) (lf 17249001705))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 1144031961552699422) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 1044925283906158628) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9445615753738217619478) (lf 3514795) (lf 3514795))) (node (node (lf 237595) (lf 1144031961552699459) (lf 237595) (lf 237595)) (node (lf 8657575993) (lf 1080969475228434476) (lf 8657575993) (lf 8657575993)) (node (lf 6778560549) (lf 1153059505665212472) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1153011673150914596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 7896125281440327368728) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1130511267736879112) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 8707601867903835865096) (lf 17114718383) (lf 17114718383))) (node (node (lf 900803497552822404) (lf 98960543219742) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638464533) (lf 17046683678) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 738675560972320788) (lf 16577650887) (lf 16577650887)) (node (lf 2089211) (lf 6493992585651732906004) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 864790088998453300) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 16107552814) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 91269867634726) (lf 8523603999) (lf 8523603999)) (node (lf 3326223) (lf 9076843001849941131286) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572064459407374) (lf 7822122132363240767512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 9371954891426951331886) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1153029267149291588) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 882806687403638840) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 878301993096364056) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 963856087935860764) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 1153059502443986952) (lf 16040681671) (lf 16040681671)) (node (lf 1153054011597586608) (lf 9445624753240890982408) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11611119757) (lf 123158389325854) (lf 11611119757) (lf 11611119757)) (node (lf 9002857884217955877012) (lf 1008901980485435422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745049) (lf 1130533258775068692) (lf 1745049) (lf 1745049)) (node (lf 9445881521099734106334) (lf 1062930883168305172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546404981246148614) (lf 918841539252813888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074925) (lf 16107618358) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 882802294390292528) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 8560081973902582349860) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 131951596126232) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 7527136373262611120182) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 138004279394384) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 89620666892316) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 6715398554930970476572) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 891797947766325260) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390070) (lf 6125057699778824273932) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1171591) (lf 13087801408) (lf 1171591) (lf 1171591)) (node (lf 7010591510958326464662) (lf 963875879145439262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 17248952545) (lf 747680006884605974) (lf 17248952545) (lf 17248952545))) (node (node (lf 1677893641) (lf 963882476215304259) (lf 1677893641) (lf 1677893641)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 1153018272033013808) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 8781532974780047196196) (lf 3244337) (lf 3244337))) (node (node (lf 1026919682161262724) (lf 7527046284777389129752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 1153059508886437992) (lf 16040960235) (lf 16040960235)) (node (lf 3309933) (lf 9076861042636729712710) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 9371765728147973521432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 698139315229851656) (lf 1679563) (lf 1679563)) (node (lf 1648386740300103782) (lf 7305577260705321746440) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1188963496369373188) (lf 131954482839580) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466419) (lf 9371909845535072895004) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 891797947900542990) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798329) (lf 9076536752677232869390) (lf 16577798329) (lf 16577798329))) (node (node (lf 29139004497941) (lf 878307491996762156) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 1098968479434702884) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 8781541974282720559126) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 1144037459110920259) (lf 1269899) (lf 1269899)) (node (lf 869299194305118384) (lf 1080976072298299436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 107757508788251) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 9076843009546522525732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 107212584501272) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1080980469002698776) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 85221278613512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107185) (lf 8560117987306438590472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 80396297311661228071944203) (lf 105564055535646) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 864785690750451742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 792718756500865044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852630077) (lf 8560027921910960783380) (lf 7852630077) (lf 7852630077))) (node (node (lf 7822230218758660702340) (lf 918841538447507508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 109963242962996) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 9076897045045469675542) (lf 3277079) (lf 3277079))) (node (node (lf 4362330137) (lf 9371648634557661675544) (lf 4362330137) (lf 4362330137)) (node (lf 55531042086981) (lf 7379562419573154644020) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 1044943975603830854) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 9076680890955053170744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 61027123601455) (lf 94568469331996) (lf 61027123601455) (lf 61027123601455)) (node (lf 130856783528134) (lf 698140415009931276) (lf 130856783528134) (lf 130856783528134)) (node (lf 9224480056519836713138) (lf 1152996279988125704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093893) (lf 16107724830) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 900818886352863262) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008923978503880856) (lf 1153059503249293332) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9408965512754617893054) (lf 9445831925420820168724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963853893275631750) (lf 963877535526600768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 117660629778496) (lf 499757) (lf 499757)) (node (lf 843811) (lf 96767425773616) (lf 843811) (lf 843811)) (node (lf 3162407) (lf 9076590807967389319204) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 9371864823832450269238) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 138004682096720) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3514795) (lf 1098986069003206724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 7379508363183486566428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 1044920335097200652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 7305649320498383061004) (lf 16577880247) (lf 16577880247))) (node (node (lf 11879440521) (lf 13691805772) (lf 11879440521) (lf 11879440521)) (node (lf 9076653869361651826838) (lf 918844280247222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 1157564758318907584) (lf 7231952421693516349462) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 84122774184073) (lf 131955087138892) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 16107864148) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 891813891691561016) (lf 1990851) (lf 1990851)) (node (lf 3178809) (lf 891802891542118436) (lf 3178809) (lf 3178809))) (node (node (lf 10847144912193109418018) (lf 6715398552731947221016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 9371909865326282195008) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1130537662727225452) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 1071986461069115472) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 7896071238244798824472) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 747682759421771784) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 9002677715489687502856) (lf 16175194343) (lf 16175194343))) (node (node (lf 1188989885655097350) (lf 548894) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 16308936883) (lf 12080021534) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007273) (lf 1062927584633421838) (lf 2007273) (lf 2007273))) (node (node (lf 83417800140907063963435012) (lf 963864884029186092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 123156845821996) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 1153059504323035172) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1044917583902015510) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 85772107743256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119024) (lf 7084360467899201519662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 1062940778772955174) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 774702703288090648) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1144046256949018648) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1062934733338279944) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419347177) (lf 8560172030501967134728) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 42333143932939) (lf 109955995164702) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973625493) (lf 131952938418206) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 1130511268542185492) (lf 14430150809) (lf 14430150809)) (node (lf 1711431637323710524) (lf 882786896194338836) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 47830433718291) (lf 131953476263988) (lf 47830433718291) (lf 47830433718291)) (node (lf 2056371) (lf 123157382692916) (lf 2056371) (lf 2056371)) (node (lf 6510338129) (lf 1098969578946330662) (lf 6510338129) (lf 6510338129)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 6509797401) (lf 810731499300306968) (lf 6509797401) (lf 6509797401)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375)) (node (lf 3408215) (lf 1044936275599687736) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 963877532842246168) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 109961632350236) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 1130494775330652172) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443416757) (lf 9076861008551869251592) (lf 16443416757) (lf 16443416757))) (node (node (lf 1171471) (lf 11543085091) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 900819985864507422) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 792718756635082774) (lf 778315) (lf 778315)) (node (lf 70927023611969) (lf 7231862349700968775702) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 963870385950048390) (lf 131954483134528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 112163608428616) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1062946279485440048) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 828752496758816804) (lf 3309863) (lf 3309863))) (node (node (lf 10773132750418740527108) (lf 112160387203096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 8265042170506912530496) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 1062977065811017832) (lf 16175145191) (lf 16175145191)) (node (lf 3178857) (lf 9076861041537218084932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4765048839) (lf 819740898585133084) (lf 4765048839) (lf 4765048839)) (node (lf 167129056133164) (lf 7527136358968959959068) (lf 167129056133164) (lf 167129056133164)) (node (lf 12544308438262509879364) (lf 1071941932861472780) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781975) (lf 9076536751577721241612) (lf 16577781975) (lf 16577781975))) (node (node (lf 96766553849992) (lf 15033172035) (lf 96766553849992) (lf 96766553849992)) (node (lf 31339772813337) (lf 963882476215304222) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 792723704772952100) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 8707691947592964833302) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 1008922871206674499) (lf 10268893321) (lf 10268893321)) (node (lf 12953575599) (lf 139653010145376) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 9002902910864219226148) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298439) (lf 7084360455804573614104) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 1080980472492359756) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 1153059509154873452) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277173) (lf 8781713156148537688168) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 8265042148516679974936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710789) (lf 828747552714588168) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 8559964864919107715080) (lf 17114718443) (lf 17114718443))) (node (node (lf 110511187370119) (lf 107213926793246) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 14227767326) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1071941932995690510) (lf 14430134471) (lf 14430134471)) (node (lf 17248886969) (lf 7231799298206673846292) (lf 17248886969) (lf 17248886969))) (node (node (lf 99516339658901) (lf 131954482970668) (lf 99516339658901) (lf 99516339658901)) (node (lf 499739) (lf 109962840309806) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 882796796832153638) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 1107967979624726550) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 6715317487938654404632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 9445615768031868780592) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 810731500307120152) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 819740897712521244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1098963530357309448) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011731837160) (lf 891787498379329544) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 116561319460894) (lf 10537246859) (lf 10537246859)) (node (lf 6936804533563976614036) (lf 864786790262095902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843413) (lf 137998642053140) (lf 1843413) (lf 1843413)) (node (lf 69826975227967) (lf 9076680871163843870740) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 30238650327059) (lf 954863182198366262) (lf 30238650327059) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 109963377180726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 1153012772662198299) (lf 17248821469) (lf 17248821469)) (node (lf 3244321) (lf 6789194542823244169252) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471254331416) (lf 918817891967811608) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8412634141899923931268) (lf 1080976072835170356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1130538759688732742) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 9076861034940148318264) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 131954482806808) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 123155772080156) (lf 97318524477583) (lf 97318524477583)) (node (lf 184723389907016) (lf 1130504670935449612) (lf 184723389907016) (lf 184723389907016)) (node (lf 65428660084791) (lf 6051207673089068548108) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1215997189164187654) (lf 12080930868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669463) (lf 1144014369366392862) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 17249067201) (lf 8781388851895389683734) (lf 17249067201) (lf 17249067201))) (node (node (lf 31337759301653) (lf 918844288233209928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 16107765832) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1098975076504469552) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 9445561718239270469668) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 16107372568) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1099005862830047336) (lf 16175145161) (lf 16175145161)) (node (lf 3309929) (lf 1062958370958999622) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 878307490923020316) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 1080969474154692636) (lf 12953460911) (lf 12953460911)) (node (lf 12544308438262509764628) (lf 1130538755796418572) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249001717) (lf 6125057700878335901710) (lf 17249001717) (lf 17249001717))) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (node (lf 11511056563710617616408) (lf 963886874261880862) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 8707745990788493377558) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 1008923970718318659) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 7822230229749414133804) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1071957876786708536) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1062939679261327396) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 7896017195049270280216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1080987070233313366) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152652) (lf 1130538762775740532) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3228023) (lf 9076897092324469669996) (lf 3228023) (lf 3228023)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 7527091320773662916632) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 698134917183275016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994217999302828) (lf 6051198663690790535176) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13355901063) (lf 1008892084880957468) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 8265096193911231774748) (lf 16174686381) (lf 16174686381)) (node (lf 14295802005) (lf 792718756098211854) (lf 14295802005) (lf 14295802005)) (node (lf 2105591) (lf 738668409583337486) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 131956428505118) (lf 101717107974297) (lf 101717107974297)) (node (lf 761933) (lf 1130531060825522212) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 131956429054048) (lf 253979) (lf 253979)) (node (lf 8657575985) (lf 9371810775139363586092) (lf 8657575985) (lf 8657575985)) (node (lf 15906709733) (lf 891820483057057819) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 8707908128071660404772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 702645109250031640) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1080976070956122136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625468997) (lf 891787497707888648) (lf 59929625468997) (lf 59929625468997)) (node (lf 9372026984762366017710) (lf 8707610875103090622472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1138699) (lf 107214463729694) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 783720896249823262) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430036119) (lf 1130493676355878932) (lf 14430036119) (lf 14430036119)) (node (lf 2056435) (lf 7231862348601457147924) (lf 2056435) (lf 2056435))) (node (node (lf 6641530511650192507012) (lf 878307492533633076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 139649654702126) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 137999850012710) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 9445777883324803252246) (lf 3195157) (lf 3195157))) (node (node (lf 2080612377) (lf 7895909108658213191704) (lf 2080612377) (lf 2080612377)) (node (lf 1728707) (lf 1144046258425413678) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1153059506470518852) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 8560172056890246201400) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 864774695835664408) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060971) (lf 1008892084880654364) (lf 61026184060971) (lf 61026184060971)) (node (lf 13624729743) (lf 698136016963354636) (lf 13624729743) (lf 13624729743)) (node (lf 7986913395) (lf 1044909887320621064) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758603405) (lf 16106414110) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424645268) (lf 131953072652318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843401) (lf 1071941933398343700) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106302) (lf 1098959680724140052) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84023517546408279848181766) (lf 954868679756505152) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074909) (lf 109964048269376) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 1130511270421233712) (lf 827459) (lf 827459)) (node (lf 3260709) (lf 8707655926492527198244) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 1143997876691779608) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 7822284278442500816950) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 129752774836304) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 9445624786226239815748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 85766403506204) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 7084333436405832597532) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1130512367516958732) (lf 14430150867) (lf 14430150867)) (node (lf 13798700558169410289718) (lf 6493992581253686394892) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1433743) (lf 13423108168) (lf 1433743) (lf 1433743)) (node (lf 9076653869361651925158) (lf 1008911876090232862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1130531059885998102) (lf 1827019) (lf 1827019)) (node (lf 17248952513) (lf 8560036930209727168534) (lf 17248952513) (lf 17248952513))) (node (node (lf 3825410069) (lf 1008918473160097859) (lf 3825410069) (lf 3825410069)) (node (lf 4228309039) (lf 16107798604) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1153059505128341552) (lf 1990891) (lf 1990891)) (node (lf 3309873) (lf 9002893903664964468772) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113556504708) (lf 7895981166252251250712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 1080980471687053376) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 1071986464089030764) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162479) (lf 1062977062656868432) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1130484879457419272) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 666607517010395144) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9740205143286557491204) (lf 1144000075715338268) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691421747) (lf 1080987066340999196) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1130512367651176462) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023609) (lf 9445471634152094990350) (lf 2023609) (lf 2023609))) (node (node (lf 46731190542357) (lf 900814488306475052) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 105564659515436) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 9002902903167637831702) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 139654084190334) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 1080980470344876076) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443613413) (lf 107762542051396) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 9445777891021384646692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9371900836136794882072) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 137997836746760) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363561) (lf 8707691939896383438856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722763) (lf 105557613084702) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 918828887084204062) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101255893) (lf 1130500273425743892) (lf 15101255893) (lf 15101255893)) (node (lf 1711438234930479164) (lf 9445471637450629873684) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 7822230220957683957892) (lf 954862082686738484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1130533259983028262) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231))) (node (node (lf 6509813785) (lf 10200793112) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115943860034904130) (lf 7822284277342989189172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 9445615772429915291704) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 954846689523949592) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 95667980976156) (lf 61026184060943) (lf 61026184060943)) (node (lf 122059348295822) (lf 1130485979237498892) (lf 122059348295822) (lf 122059348295822)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 139648916504606) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 918833285130780702) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 738675561106538518) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 6125057705276382412822) (lf 2105473) (lf 2105473))) (node (node (lf 963870386017198226) (lf 1008911876090257472) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499741) (lf 123158187999296) (lf 499741) (lf 499741)) (node (lf 942187) (lf 138000521101360) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 9445525689442251440164) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 9371900852629469298742) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760200) (lf 138005084799056) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162467) (lf 1107993268392165444) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 878296495806578716) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1080962877084827676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 738667310071709708) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879424137) (lf 14228414548) (lf 11879424137) (lf 11879424137)) (node (lf 9076653868811560468630) (lf 963880277192015902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130538756467507222) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 7305739397988488773654) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 1144026466477916236) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 123159664394326) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130512370469748792) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 8560181053094384680996) (lf 3211577) (lf 3211577))) (node (node (lf 10847144907794593103878) (lf 7084333434206809341976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1080987068756918336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1108015258624950299) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 1099008059235991632) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 7231799291609604079624) (lf 17114734831) (lf 17114734831))) (node (node (lf 1188989885655097348) (lf 1597470) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12282388627) (lf 12885426206) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 1130531059349127182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443580601) (lf 8707908115977032499214) (lf 16443580601) (lf 16443580601))) (node (node (lf 86321931657363) (lf 1008900880973979692) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 16107536428) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 792724804284579878) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 1062931982679932950) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 6346382606463792283672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620096901296) (lf 1080962878292787246) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443547813) (lf 1062957274601717828) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 1153012772662542374) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 878296495538143256) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 10469228572) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 8707745983091911983112) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 42334217805837) (lf 112155286855710) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 1144008871808172062) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843415) (lf 891797948303196180) (lf 1843415) (lf 1843415)) (node (lf 2089087) (lf 8560172037099036901396) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 900819991971561526) (lf 30238650343447) (lf 30238650343447)) (node (lf 1400987) (lf 16107601972) (lf 1400987) (lf 1400987)) (node (lf 8657838161) (lf 1130537658029604902) (lf 8657838161) (lf 8657838161)) (node (lf 3359007) (lf 747687703466000420) (lf 3359007) (lf 3359007))) (node (node (lf 6510092317) (lf 819738698689265688) (lf 6510092317) (lf 6510092317)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 1062950674377605176) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 1008889885857701912) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 112160655638556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 792718755963994124) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1103514964915290292) (lf 6051171644292049518604) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 25840603750411) (lf 11544059948) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091751) (lf 918834384642424862) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 1130504671606538262) (lf 680011) (lf 680011)) (node (lf 8657838145) (lf 7305649325995941199894) (lf 8657838145) (lf 8657838145))) (node (node (lf 1253401) (lf 1144019866924638272) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130533260654116912) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247))) (node (node (lf 10773348923200854310916) (lf 116558433779736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 1080973874617188416) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404873) (lf 1130533264412213352) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211625) (lf 9445795923012080205892) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9597689991) (lf 878301993364799516) (lf 9597689991) (lf 9597689991)) (node (lf 167130062790702) (lf 7822284264148849655836) (lf 167130062790702) (lf 167130062790702)) (node (lf 12544200348022960848916) (lf 1130534357749841932) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 9076861010750892507148) (lf 16577781943) (lf 16577781943))) (node (node (lf 11812323468) (lf 15033983072) (lf 11812323468) (lf 11812323468)) (node (lf 35737953558553) (lf 1008918473160097822) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 828752501791981604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 131955623747668) (lf 12416393367) (lf 12416393367)) (node (lf 17114341567) (lf 17047617662) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130531062167699512) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 9076689887159191650340) (lf 3473723) (lf 3473723))) (node (node (lf 819750800901554310) (lf 7379508360984463310872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 1080981572004003916) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1108016360619688046) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309941) (lf 9003074085033454960744) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 1080973871932833816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 1130504670667014152) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 8707538817509052563464) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778629) (lf 95668450738206) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579237) (lf 14362001438) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 1130534357884059662) (lf 14430134423) (lf 14430134423)) (node (lf 2105529) (lf 675621313334919188) (lf 2105529) (lf 2105529))) (node (node (lf 117108525703317) (lf 1144008871808360492) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455200006170) (lf 112161863598126) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 1130511269750145062) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 1153003976569520150) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 7084252369413516525592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 1080969475362652206) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1098986071620747332) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 1153018270220681264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 878300893584719896) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 864776894657314844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 1130537656016338952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1085498367919587504) (lf 8560181037701221892104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11610988683) (lf 117653516083230) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759972) (lf 900815587817930782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 1044920335634071572) (lf 15101239449) (lf 15101239449)) (node (lf 14093889002893308837950) (lf 891794095449096212) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 47832446984211) (lf 131953610481718) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548349) (lf 112162400469046) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 1153059504457252902) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277089) (lf 7231916400593078714404) (lf 3277089) (lf 3277089))) (node (node (lf 1297089473536049176) (lf 954846689523646488) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8412670170696942895236) (lf 9371900851529957670964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1153030366660919366) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 891820483728162884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 1143997876691820568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221927) (lf 16107405340) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580940) (lf 882790748511567884) (lf 184724396580940) (lf 184724396580940)) (node (lf 69826975162455) (lf 7231799293808627335180) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1215997190170861574) (lf 12215148598) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 100617327796375) (lf 900825483422728222) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 141304358904033) (lf 9002749780780306956310) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1677910025) (lf 131954818703432) (lf 1677910025) (lf 1677910025)) (node (lf 4362592311) (lf 139651399532616) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1107982275759226928) (lf 1925351) (lf 1925351)) (node (lf 3506477) (lf 7305793448880598712356) (lf 3506477) (lf 3506477))) (node (node (lf 810742502000967812) (lf 139648178307096) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1080976073640476736) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 1130537662458789992) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342697) (lf 1098987168514834502) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134610055) (lf 918841536836894748) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 7527172387765978988572) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916741) (lf 1153059502712422412) (lf 14295916741) (lf 14295916741)) (node (lf 16577896681) (lf 6493992582353198022670) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423445291032) (lf 1008922871206674462) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 794717) (lf 1130512369127571492) (lf 794717) (lf 794717)) (node (lf 3326211) (lf 8781532967083465801750) (lf 3326211) (lf 3326211))) (node (node (lf 12416393353) (lf 131955757965398) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1130534360702631992) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 1071946878650286116) (lf 3375425) (lf 3375425))) (node (node (lf 8486322024707295297670) (lf 1080962876816392216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 9371954913417183887446) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 1153059509691744372) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3252619) (lf 9445840980998586548332) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 7822239225953552613400) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1130480481410842632) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 13356032135) (lf 1008913529384468508) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 1080980469271134236) (lf 16174817457) (lf 16174817457)) (node (lf 16443416725) (lf 882790748645785614) (lf 16443416725) (lf 16443416725)) (node (lf 17249001657) (lf 8560027918612425900046) (lf 17249001657) (lf 17249001657))) (node (node (lf 1220629) (lf 819749694678155308) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1144037459110920222) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 1062939682415673380) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529))) (node (node (lf 1286299) (lf 131956428505155) (lf 1286299) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 7527172396562072010796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 8781695104366632828964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 878287699444989976) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 9371864807339775852568) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 891797947497889800) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 7231952413996934955016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1006739467) (lf 100066497314846) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864341) (lf 810742494416699422) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650839) (lf 747682760227078164) (lf 16577650839) (lf 16577650839)) (node (lf 2056427) (lf 7305649324896429572116) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 900818892459933748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 100067638165556) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 9076861016248450646038) (lf 3162391) (lf 3162391))) (node (node (lf 4362330141) (lf 8264843990133075312664) (lf 4362330141) (lf 4362330141)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 108862053679174) (lf 7449927751) (lf 7449927751)) (node (lf 3342673) (lf 8707746009480191049784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 131951864561692) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966907023) (lf 698139315498287116) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 1062924286098538504) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 16107462686) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 1144009971319816222) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 1130534358286712852) (lf 1843353) (lf 1843353)) (node (lf 9445881521099733975230) (lf 8707908119275567382548) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782161559) (lf 954870336271843392) (lf 118209782161559) (lf 118209782161559)) (node (lf 499765) (lf 112163071557696) (lf 499765) (lf 499765)) (node (lf 827427) (lf 891809493645049904) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 8781442902787499622436) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 94568200896536) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1080969475899523126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 138004547862608) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 1044942872669454404) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 107212852936732) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 1080959578549895196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 85221547048972) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 6789140486433576091660) (lf 17114783987) (lf 17114783987))) (node (node (lf 9597722761) (lf 13423370312) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651925142) (lf 131954280759326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1062934734277804054) (lf 2056415) (lf 2056415)) (node (lf 17248821441) (lf 9445480645749396258838) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759285257) (lf 131955086876748) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 139651667968076) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 882806692436803640) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 9076680879959936892964) (lf 3424565) (lf 3424565))) (node (node (lf 56628540203047) (lf 1080958478769815576) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613)) (node (lf 3244399) (lf 1108013059601662032) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 7527136356769936703512) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 698140414741495816) (lf 13758980235) (lf 13758980235)) (node (lf 16175194347) (lf 8559955857719852957704) (lf 16175194347) (lf 16175194347))) (node (node (lf 1188989884648439812) (lf 1144021518205829148) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 11543085086) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 85221681266702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 882783597659455502) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801155093) (lf 918828892922937388) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 109962706092076) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 1130538757407031332) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 9076689879462610255894) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 139654084452478) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151800) (lf 1080981569856520236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 138001863278660) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 9076861023945032040484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1080981568514342936) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 7305793433487435923464) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7453250302387237781643) (lf 107215269134366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 954857684640038942) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150857) (lf 1130504671472320532) (lf 14430150857) (lf 14430150857)) (node (lf 1711438234930348092) (lf 8707691946493453205524) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 7822230220957885309060) (lf 963869282075697204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 116560312827956) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 1071947981182058534) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773))) (node (node (lf 6510092319) (lf 774702701744472088) (lf 6510092319) (lf 6510092319)) (node (lf 97926090784102505085681668) (lf 1080969475765305396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 1062958374113345606) (lf 6912794663) (lf 6912794663)) (node (lf 3539285) (lf 891813886658396216) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 954870333587488792) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 98966515908636) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855441318030) (lf 738675560435449868) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852433461) (lf 8781713103371979554824) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 139646432993310) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 131953475354654) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 747682760361295894) (lf 761931) (lf 761931)) (node (lf 8658083937) (lf 6493992586751244533782) (lf 8658083937) (lf 8658083937))) (node (node (lf 7896026202252887867526) (lf 1008913531800387648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 16107700288) (lf 12953559221) (lf 12953559221)) (node (lf 942115) (lf 1044931880975925296) (lf 942115) (lf 942115)) (node (lf 3227943) (lf 7231952429390097743908) (lf 3227943) (lf 3227943))) (node (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 1080981570527608886) (lf 13490512007) (lf 13490512007)) (node (lf 197919140266056) (lf 138005219033168) (lf 197919140266056) (lf 197919140266056)) (node (lf 3195235) (lf 1153029265336959044) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617434119) (lf 810737553593761820) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 7084369465202851627036) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 8560027917512914272268) (lf 17114783959) (lf 17114783959))) (node (node (lf 96766553849992) (lf 14228676692) (lf 96766553849992) (lf 96766553849992)) (node (lf 1515577) (lf 131954817695774) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1153059503383511062) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 828744800177422358) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 1144026463994478659) (lf 10268893333) (lf 10268893333)) (node (lf 8523341855) (lf 16107880534) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 101165472284728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 8707755005684329529380) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912192639614982) (lf 1080959578281459736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1080976074177347656) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 1108015261108060268) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3178869) (lf 1108015258624950352) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 1080969473886257176) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 792718755695558664) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 7305586267904576503816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268778631) (lf 94568939094046) (lf 10268778631) (lf 10268778631)) (node (lf 16308953267) (lf 13422362654) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 1062934733740933134) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007225) (lf 9076861011850404134926) (lf 2007225) (lf 2007225))) (node (node (lf 99516339626131) (lf 131952939393068) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992472) (lf 100067235512366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008927826794610844) (lf 1130500274633703462) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244301) (lf 1071939182068891670) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 6420169582758764707864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130533261996294212) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 8707908129171172032550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 783715955561054232) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 783712100156686364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1071941932593037320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419347121) (lf 9002893888271801679880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9887797112474035109892) (lf 112163272884254) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996881045) (lf 810743593928343582) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761481) (lf 1130512368053829652) (lf 1761481) (lf 1761481)) (node (lf 70927023792239) (lf 8707745989688981749780) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 47830836387863) (lf 918834390481076278) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056363) (lf 139650057355316) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695248) (lf 1107976778201088038) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079))) (node (node (lf 6510092313) (lf 864774695634059288) (lf 6510092313) (lf 6510092313)) (node (lf 8412670172896167502018) (lf 1080973873811882036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1098987171132375110) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 1098979471933440056) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1008913529116033048) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 116558702215196) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 1130500272888872972) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 9961448981879698046982) (lf 13087637548) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107859607) (lf 1008906378532012062) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 882790749182656534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249067249) (lf 738672807629848598) (lf 17249067249) (lf 17249067249))) (node (node (lf 1677910037) (lf 1144021520621748288) (lf 1677910037) (lf 1677910037)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1071953478740197424) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 8707691955289546227748) (lf 3375405) (lf 3375405))) (node (node (lf 10773348927598900822020) (lf 117657945423896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 7822338327135587500096) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 1071984265065775208) (lf 15638257865) (lf 15638257865)) (node (lf 3228009) (lf 9445840959008353992772) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10134560903) (lf 864780749122306076) (lf 10134560903) (lf 10134560903)) (node (lf 167130062790700) (lf 7896071240443822080028) (lf 167130062790700) (lf 167130062790700)) (node (lf 12544308438262509879316) (lf 1098963530625744908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577650871) (lf 6051198666989325418510) (lf 16577650871) (lf 16577650871))) (node (node (lf 11812323464) (lf 1966243) (lf 11812323464) (lf 11812323464)) (node (lf 35737953542169) (lf 131955086163998) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 882787995705966614) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 131955623100483) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1062950677531951160) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 9445624768634053771300) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981531652258) (lf 7527082313574408159256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 1144046260438679628) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823917) (lf 1130538762373087342) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162487) (lf 9076861061328427384936) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 9371846792941266337816) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 882780298318929928) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 6493992579054663139336) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004101) (lf 107214061027358) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 15033171998) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038151) (lf 1153059502846640142) (lf 14967038151) (lf 14967038151)) (node (lf 1908921) (lf 8559964871516177481748) (lf 1908921) (lf 1908921))) (node (node (lf 117110136316053) (lf 131953073610798) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 891803996086911014) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 8707908120375079010326) (lf 3244303) (lf 3244303))) (node (node (lf 2080563215) (lf 7379400274593406222360) (lf 2080563215) (lf 2080563215)) (node (lf 1614019) (lf 9371810776238875213870) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3490125) (lf 9076861030542101807152) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 900805692213149724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1107970729612066824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011731837104) (lf 8707754990291166740488) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537246853) (lf 117660831105054) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759956) (lf 918829986595848222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745097) (lf 1130531059751780372) (lf 1745097) (lf 1745097)) (node (lf 14093889002892771967038) (lf 8560181044298291658772) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 47832447049751) (lf 900827140743299136) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 828759098861748272) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 7305703376888051138596) (lf 3178789) (lf 3178789))) (node (node (lf 1297089473536032792) (lf 963853888912605208) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8412670172895966150788) (lf 1080987067951611956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 1153059506604736582) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 8560181070686570725444) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 1144003925751349272) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 184724396580936) (lf 1130511268005314572) (lf 184724396580936) (lf 184724396580936)) (node (lf 69826975031351) (lf 7305586270103599759372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 135802505322663) (lf 918839882200645662) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 85222218137622) (lf 2056413) (lf 2056413)) (node (lf 141304358904001) (lf 9076536757075279380502) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3825410071) (lf 954875276826345539) (lf 3825410071) (lf 3825410071)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1130538758212337712) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 882795692287361060) (lf 3457327) (lf 3457327))) (node (node (lf 1026919682631049378) (lf 6715389545532692463640) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1108013062084804712) (lf 1925227) (lf 1925227)) (node (lf 3195245) (lf 1153030364848586822) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208351879) (lf 954848888547205148) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 7822338307344378200092) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 738675560569667598) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 6789140487533087719438) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937331224) (lf 131955623100446) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241820749) (lf 90170356006948) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9002893895968383074326) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 131955757334595) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543153) (lf 7822284272944942678060) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1130537659237564472) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1098968476817162276) (lf 3408193) (lf 3408193))) (node (node (lf 3154485291) (lf 9371756720948718764056) (lf 3154485291) (lf 3154485291)) (node (lf 13490495625) (lf 1144046261109768278) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 1153059509825962102) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277175))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 1080963976328036376) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 698136016694919176) (lf 5167996939) (lf 5167996939)) (node (lf 69826438324271) (lf 7231790284410349322248) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1122313) (lf 131951864864796) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880044) (lf 1080981568782778396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134705007206597) (lf 1130511268139532302) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023657) (lf 9002749776382260445198) (lf 2023657) (lf 2023657))) (node (node (lf 46732801122323) (lf 864785690951942188) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115288719513) (lf 139654083887134) (lf 106115288719513) (lf 106115288719513)) (node (lf 761885) (lf 1071946881670430756) (lf 761885) (lf 761885)) (node (lf 3227913) (lf 8707754997987748134934) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 131956429316192) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 1080973873275011116) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 9003056033251550101540) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 83567380250648) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 7896161310237346398232) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1130512367248523272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363565) (lf 828737103596027912) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2885804043) (lf 100060054863902) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 819749693805658142) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658002029) (lf 738671708118220820) (lf 8658002029) (lf 8658002029))) (node (node (lf 7822230220957885309074) (lf 918833285130903604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 105565196386356) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1130531060959739942) (lf 17114603743) (lf 17114603743)) (node (lf 3211543) (lf 9445795897723312766998) (lf 3211543) (lf 3211543))) (node (node (lf 6509813789) (lf 1080949682676662296) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 1080963978207084596) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 138001997496390) (lf 7449927719) (lf 7449927719)) (node (lf 3375445) (lf 9002893914660080746552) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 918817891968114712) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1144000075715035164) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040648847) (lf 1130484879725854732) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 1098953083654373384) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 16106676254) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 864790088797028382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1646745) (lf 1130537656821645332) (lf 1646745) (lf 1646745)) (node (lf 9445881521099197104318) (lf 9076861015148939018260) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 819738705199775878) (lf 963875879145463872) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130512369932877872) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 9002803831672416895012) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 9371810780636921724982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 197919140266084) (lf 130852286480464) (lf 197919140266084) (lf 197919140266084)) (node (lf 3490145) (lf 1062957271447371844) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 7084360458003596869660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 7231862344203410636812) (lf 16577880279) (lf 16577880279))) (node (node (lf 11879440525) (lf 13690830883) (lf 11879440525) (lf 11879440525)) (node (lf 9076626847213796245654) (lf 1144019866924613662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 1130533258909286422) (lf 1826971) (lf 1826971)) (node (lf 141303419248833) (lf 9445525681745670045718) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3825410057) (lf 131955086164035) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 123159530176596) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 9445615761434799013924) (lf 3424567) (lf 3424567))) (node (node (lf 10846928735012479320070) (lf 6641611576436974796824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1080981571198697536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1099008061853302892) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 1153049056546455632) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925323) (lf 738675560167014408) (lf 1925323) (lf 1925323)) (node (lf 140203907735783) (lf 8707529810309797806088) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9740205143286557491204) (lf 1335326) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 11677319198) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 137998239399950) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 891790796914212878) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 112161729380396) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1153011673150554139) (lf 14832804045) (lf 14832804045)) (node (lf 3522827) (lf 9445624760937472376854) (lf 3522827) (lf 3522827))) (node (node (lf 85837127663780156267462668) (lf 702645106767003672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151792) (lf 1144046258291195948) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 9445525690541763067942) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 9371909843336049639448) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1130531058946473992) (lf 130306960629957) (lf 130306960629957)) (node (lf 141303419363505) (lf 882780299124572168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 109955994902558) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 963864884028997662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761493) (lf 882790749048438804) (lf 1761493) (lf 1761493)) (node (lf 1711438234393477180) (lf 7305793440084505690132) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1237015) (lf 1008905279020490804) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 117659824472116) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7231871364596804927524) (lf 3490077) (lf 3490077))) (node (node (lf 4362313753) (lf 783709901133430808) (lf 4362313753) (lf 4362313753)) (node (lf 97926681079912863791333380) (lf 9371810779537410097204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463)) (node (lf 3359063) (lf 8560181064089500958776) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 963853888912908312) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 105563585773596) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783528078) (lf 747682759690207244) (lf 130856783528078) (lf 130856783528078)) (node (lf 13724904574675183108148) (lf 9003074032256896827400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046286980775231620) (lf 139651063988254) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 864791188308672542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 1130494776001740822) (lf 761883) (lf 761883)) (node (lf 8658083905) (lf 6789140491931134230550) (lf 8658083905) (lf 8658083905))) (node (node (lf 963870386017198214) (lf 131954280783936) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559213) (lf 139650862661696) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130531061630828592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 7305739405685070168100) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1080987068085829686) (lf 127008023060679) (lf 127008023060679)) (node (lf 197919140249672) (lf 140754333728848) (lf 197919140249672) (lf 197919140249672)) (node (lf 3260771) (lf 8707908145663846449220) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4764917767) (lf 819744752848519196) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622125) (lf 7379562406379015110684) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 1130533258238197772) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 8707601870102859120652) (lf 17114783927) (lf 17114783927))) (node (node (lf 9530605704) (lf 15033720928) (lf 9530605704) (lf 9530605704)) (node (lf 35737953558581) (lf 954875276826345502) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 747687708499165220) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 8560117995003019984918) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 963886874261880899) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 16107962464) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 138001057972280) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8781541981979301953572) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 6715425574329711493144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 9371864833728054919240) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873101) (lf 1130538762238869612) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195253) (lf 1153051255569743952) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 9371810764144247308312) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921869) (lf 1130500272620437512) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 675614716265152520) (lf 16175194287) (lf 16175194287))) (node (node (lf 13490004103) (lf 94562496643102) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 13690830878) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1130533258372415502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105577) (lf 6051207677487115059220) (lf 2105577) (lf 2105577))) (node (node (lf 86321931657349) (lf 131952938606636) (lf 86321931657349) (lf 86321931657349)) (node (lf 499755) (lf 105564793733166) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 1098960780235767830) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651873428) (lf 6641530511643681980440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 1071964473856475204) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375437) (lf 9076861025044543668262) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 810737553325326360) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 810733698323562524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419314353) (lf 9445615746041636225032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9887797121270128132100) (lf 116553870237726) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 819750793317302302) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761433) (lf 85222083919892) (lf 1761433) (lf 1761433)) (node (lf 69826975227999) (lf 9002893894868871446548) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47832447000599) (lf 918834384642531382) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056347) (lf 105565330604086) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 1130538757541249062) (lf 17248821471) (lf 17248821471)) (node (lf 3211553) (lf 9445480653445977653284) (lf 3211553) (lf 3211553))) (node (node (lf 1297071879068287000) (lf 900803493189894168) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 7822338331541218279556) (lf 7822338320538517733428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 1130537660177088582) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 9003056044246666379320) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 131951596429336) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155303) (lf 117658213859356) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513262256791060552) (lf 828747552983023628) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975260759) (lf 6051198665889813790732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1215988393071165446) (lf 11678277678) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802102669479) (lf 131953609588766) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1130511268676403222) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 8560027923010472411158) (lf 17249067233) (lf 17249067233))) (node (node (lf 13745439023113) (lf 918844286085726280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130534360165761072) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 8781478931584518651940) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 123155503644696) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 1130534363923857512) (lf 16175145189) (lf 16175145189)) (node (lf 3260777) (lf 1044943972181082182) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11208302727) (lf 864776894858919964) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 8265006121918684200988) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 1130537656284774412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372058511608756486326) (lf 6051207674188580175886) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11812307080) (lf 1966275) (lf 11812307080) (lf 11812307080)) (node (lf 1405158271937331252) (lf 1144026463994478622) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 8560172038198548529174) (lf 3285391) (lf 3285391))) (node (node (lf 10268876937) (lf 1144030862041055299) (lf 10268876937) (lf 10268876937)) (node (lf 17114325175) (lf 1080959579623637036) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1130533261190987832) (lf 7047258149) (lf 7047258149)) (node (lf 3522875) (lf 1044925280483409956) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 7822230218754297856024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 1080987070099095636) (lf 13490512009) (lf 13490512009)) (node (lf 132507057627309) (lf 1153059509289091182) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211639) (lf 9076870070726705397868) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 7822338305145354944536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 882790748243132424) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 738665111048454152) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490135177) (lf 98966985670686) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 1966110) (lf 64324987412517) (lf 64324987412517)) (node (lf 14967038103) (lf 698140415546802196) (lf 14967038103) (lf 14967038103)) (node (lf 1153056760913526968) (lf 8707538824106122330132) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516339626117) (lf 819754092724666420) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130512369261789222) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 8781695096670051434518) (lf 3260687) (lf 3260687))) (node (node (lf 4228112399) (lf 7526974227183351070744) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 1080976072432517166) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 7305793459875714990136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 819738699561877528) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 918820090991067164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 1130538755527983112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731804336) (lf 9002902895471056437256) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11610988677) (lf 123151745310750) (lf 11610988677) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 963865983540641822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295834777) (lf 1062934734143586324) (lf 14295834777) (lf 14295834777)) (node (lf 14093884494345342271550) (lf 1044916484390387732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 84022336846697872777953286) (lf 918839882200670272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532541) (lf 123157516910646) (lf 532541) (lf 532541)) (node (lf 876645) (lf 1130504673351368752) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 792723699739787300) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 1008889885857398808) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 127553751547984) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 8707755023276515573828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 1143997876692082712) (lf 1006706695) (lf 1006706695)) (node (lf 131404458746023) (lf 1080958479038251036) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791060552) (lf 891789696731144204) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798732086116386390102) (lf 675616915288408076) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1171595) (lf 12886237248) (lf 1171595) (lf 1171595)) (node (lf 135801968320663) (lf 954868679756480542) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 137998776270870) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 7231871356900223533078) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31337759301641) (lf 954875284275494988) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 117661435084876) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1153018270220419099) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 8560172045895129923620) (lf 3178801) (lf 3178801))) (node (node (lf 1026915284114751620) (lf 7084324427007554584600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1130538761970434152) (lf 7449976939) (lf 7449976939)) (node (lf 3244397) (lf 8707908146763358076998) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 963856087936163868) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 8265060165114212745244) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 747682759824424974) (lf 14832804037) (lf 14832804037)) (node (lf 16577896633) (lf 7231862345302922264590) (lf 16577896633) (lf 16577896633))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937314840) (lf 131955757334558) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761941) (lf 137999715794980) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 9076680872263355498518) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 131955758227542) (lf 1269787) (lf 1269787)) (node (lf 70922862534705) (lf 7896071249239915102252) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 1130538758749208632) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1107975676206120996) (lf 3547567) (lf 3547567))) (node (node (lf 3020251147) (lf 7084369463003828371480) (lf 3020251147) (lf 3020251147)) (node (lf 128106595131529) (lf 1144046261780856928) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218401956012) (lf 5460866824533992112136) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309943))))))
set_option maxRecDepth 524288 in
private def p31258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac16681eca2cb07248b282c50f6945968b291678d3a3d428b2c5b3073e0fd41eb84a31daa01842508f7f091e057c0a191650cc6168c7bd8447033a3a0a8b2c6430d223df28abc05722ad458e7bf91618b52429a8afc1c10b5a07b28aec5b520d945660188039006a45628adc091011a055c018803922b33a9c7ae8483073a161c8abc3fb077543160e0815f058e43140485155848a07aa8a9c70d22a31de43ca90d0a29f013c841514d84b64192895d12b0ea5452e16382a5210a44228a4c017004a16448a3c481077544160e0815d058e04fc88281eca28b1f043a851438dda1e0224fc5710b95126e24f849b09e545062e590910fa144fe12381eaa27b42cc1395097873e0fcc84b513b8c8a16442b65139801e035a89bc39500de0f742489123a242448c0a0513580ee054c05051338b22120484c500b873a402a898c06102820014047512f8b3a190c331848f09223da41cf80850b820f5c1ec83ef224e0fdc7ae87d91c3e1f0403080390e1644b60ad808ea2530b34884442f99fe33f4894909907760ed470f803100ae10240308ea709e6055c21780891ef21c342b8912b8ef21f6c2e351298ade16442c68f7d1ef2171c32187d1100a1fd433186a705963e0434d8f50a24f0f641f785cb0aea3d72892c037006639aa891c2c30f2144862d484910789447e87b80650fb2023c88ec7c10e15446e0b8911980ea0282174c5bd00f20f5a173c2e7064e0ba288bc067014a0052843c1bf210d44260e09108a22b070416481ed21561732889c74d22231fec38e455d8ad21574887c4a307ad443600c8017028d442e00b8148a213168403681eca20f0504882c74f05871f9c39442bf85860c7c15f47b5810a1ed2881c5250a75197e2a7865f0f9a201c3fb51018a5a184c360503d86f240f20a7c6d30d9e2dc20a5c14f0042052a835c66f20d543fe2ce85730c8617143e888050fea198287ec1c700a2076a87dc4090895180e07e81228bff180c2a985fea1f320443acc7eb0eb143de2cf85caa1eb16540f150f388fa13ca878c0fd029143be2a885530c4543b63bc87daa1d7172c37687d083a706fc01e821703a543a607e8128a1cf14a42794803839207ee2df81fa8eef135c26d84488ecf0c6c3bf8776859f0b3c40e88030ecd439685c87d0833306140cc50e3886617e2870c8070fdd437e0e58203005d437686790a50121429e03290a6a1b70b240f650d981c203d286bc065006e429a86ac7030ddb1bb43c590cea1a7008c2b650d18b5a433e1cb83c2a19b139c22550cb872e01c41e250c9839216ec2b650c78382056c1668089218b07b4861d0070e054306080849b08d142fe292844aa17b16ec03b81f6a177028403980f2a1731bb43c583c2a16f023439fc73f216b201c38250b38faa42c63fd8760a15f1724856c1eb2157401c3e8475f900a1d7a854d0910f3d429e1cb83c3011a42963c588050e05428e1f683e1184d42866be82a1198d427e039844aa13b11c484dc80f0f57200c3d55099873a0ff484bc04d0775191e2b686a30c8e13ca84ac35d0709424e19f86aa875f0e541d75091900a1e2a847c4df09e210da537c2c91671286e5e98aed0352286a51ec1bf03a526765378a3d03522672846c07d211702142255089872a15d41f383aea10f0a842bb804103a9421617d8749100a1da2841c0fd024942061a485eb0d5d2ffe27b853487272fac3678bfe825b103c352852d0c321b1c19485e2824f049c00c812c87230e4c18e8390a0ff015c1db46f1802a1bc4377507d902e1f0a80fc277203d1b261bc86c8a0f7161c1da50798b12176a83bc59b0b9941d62bb81d2a0e70174838c1c903ed41b60e4906ca0df07242e081f6a0db0b540fc506b86ee1b0a834c4a107ad419e2da81f8a0cb07242da81f68def1da43b686ed0dee1fd43eb904d8cc615042e5400d801a0004826506380ae04a2830c057091604a282fc7470ed5417640287d0a0b703f40a646c98d421b2282cc7d720af1f9c3b641f3839207ca82ac39d038e01640174c9b8a1e13ca391c8070e451fce3e887e3900a1f8a37cc6f90fe5326664d8c9909e5414e2ca8059077141463e087868e8f201c39f46fd8dfa1d1a056c1890159413e12b8255067141362ba85cb204a0ec2825c50b2093102421b50478b7e07e2822c1c903f5410e07e8146a0830d5c0cbc511032d40fe2898198a05f0614817503d8d4214b431086c6a07707242e081faa0730d441c750378f0a1c563fd8714a06b0c4c4ed502d830a40b23efc7fb0fbd40ce2858436a063201c3c147b58b8207e23d7c8190f5d1d5e40687568f671f243da46ff8dfe1eca817c513205b0d440cc502b8f0e1f043a240cd8a260332361c6a10d8540a600680010aea0ebc813c5cb204b1e0c40387d28ecb1d94401880ea0471c044095021902e202280fc34f07114076186872e8e5b2034396501ba0260e1280cc3a1074613ca80bc461092d4056146820106a60ce2809c80b0ef9404623484f2a01f0d5408c9000a01b06640ca83550251141e28386aca01716441dd50098e7a401e40287488f971bb43e5854e8ebb1fac3ae500581fa00ba405c80d10151cce40c8732a007207c39ac7c90e69205e40c88168e5f0d341c440cd830a03341ab81988e031c043974197830a046c0cb5001830a065a7ffc5e3066613ca7fec40f0891) (ReplayFast.packedGroup 6 0x1dbc395919680233dec7be8f7f0c863ddc1ca857d0a9e00442c18f78879b3ddc3b5808508fa466c8a68f3f06fe0f322a7cf7d0afa0e547bf86431f023ddc3b585b3073e33fc7bd86c10b461ad4504885b0cbe17742b682950c9100462d185df0cc61fdc40088070ef21f34395854f002205021e6c089079a0bf23b5cf770ed6459a3f4c62d0bb51dae3b587e91c3e01dc79980751daa0b1c7b485ad00ba0e5c7bb86870d223dfc7be84910c86198c8f287fc8fd31dac02e8017004a3da404c83d91eee0f7c7ae869d0d0e1a442c3876f07763d447bf8f7d1d4e0afc26084af02ca0a943ee89f91e6612440408ed48fcb09142d681c1072e1fb43f287e90ff61de43c7874d0e420f1c0f7813d01b51fb62ef860a8fbb059415291ea8f9f201c3ee476b9eee1a747a88f6901320f647bb86870d2e1a447bf8f7d0b52190c8ac8e1f0ed63cfc8ed8ea7054a47b47ae91e90fda20143fa87cf0b6a16bc7998f7b059246723e7c6911efa0a947b486871efe16a41cb91ef1e6601c416481c10d0e3dfc3488f7d0c8615f48f487f10fda1f9c40287cf0e9e1fd42a781ef233a19842ee82411ef61acc3168622a3df464c228d14d089b113427184508ed73ddc3488f7d0d2e3e043438f7f06fe47bc79985b50ed547be1bf86430b5201c416480930ea61d243bc880510021da433182f705fa123c24882a502a63b548788ea68ed73ddc3438f7f0d223df4321809907b207240fc91db058a3a9c152876b23d23d748f6c04d0b0e426426080a0a3d315f4237864e8ed73ddc3488f7d01320f648ed8ea7054a1a1c7bf86430b521fb43f78805100e1fd43b5866305f2123c24881531daa45e60508019029145667be8f811efe3d4404c8f7700ca0f7c8ac8f5d0b0e1dbc7538165054a47a479f91eb1e6616d48bc51eb85924214049517981320f647bb917920c947a60b2837f05fe1db48f3c7e70e1202228f2c7e70f220f1a8f1c0d90e33201438c51e18ff61f928efc2130af210942f6510780ca055c07d91068ebf1d7c138449ba2be0b140a584090935441e1668491220e457a8d4c1c1235147763a488050ed245ba8edc17723751dbe2c3876ea31701c48c551d98db6475e293853aa3ab067406d51d3801e04fa8e8c52d2031455e07181f68edf120c8ab46f990321dbc18d43cd879a1db2340c729079b1f9c38440999eee1be404c869d010a3ccc0e080791c3e020c76a805d1ea2057c16391d1010601e40428f331c3e3d4402e807f1d063b540af90c50b563dfc33d8f7d0d023e0416391d31e7e169c7bd862d0b6609048ea866f079a2ce28eac6230bc21a9c7bc51d3838209148e8c0912186079a3ffc2cd0ffd473e1b986dd071d472e8c290991eb902667bb86f90d3a02628aac1c122a92ec68d6918681333da48e5807500ee02647998f511daa0b1c2008a018d0e280204cc0751daa02645d851cb9ed2387c7a8805d239602047999159239b059c8a951cb9ea20e5c02e8ed50d0e1a447bf8f7d0b52124416591210c861ffa8e4c5830bc218942fe51c78a7a433a891c4910596448a89cd139027d47167538f511efa0afc15291b988de2cb28adc2c722bd4546038915122bd1be68ad8e1f1eee1be434e91952371470e0e487b4a3733d442d983f91daa470405080491d4e05648dc51c1873e12dc1eb51bf8b56024c321866322fe1d4a8dac16901412806173815d14011be68ad8e1f1eee1a7437c50678392419a37cc4011ed246d40b88f51072e1a1c3488f7f1efa190c37c80a0a2a345443a946f9806201340248f5d1d4e15f4152846f07621be432751b5880246d28dec34f046946d676a8f51236a054c0ac8ea72377012405051b5a36a028402491b98d2246de7538f511efa0afc15289f2a36b3b547b48bb19ea21a1c34884b702ee3dfc7be82bf1d4e12441528bb0a3670e741dd51b182c63a9a8c5d15f01260b148c58f7ea35f433c8d6c0d9235744443c751a78a2206528b1cb39234e2d0a3c1c783100e01c48b151a983d609cc3afc75f0e91469e1b782e1063e0e228d2c19d15291c964028724a3470b1c0f651a188660ef28c6c39d00a646323ffc7930ffe198a8c2c483090a46147ae5153a2a6023a8cfc409089d467634b86870d223e047bf8f7d0d6a190c33040938382024a23ec47d224945a616482c722d23dfa8cdc15f232a3b522f6c5df0bd9466635a8608a32f3a9c07d8140a32b16cc1cf919488fb16cc1cf8cff19fa00c401c80351eba3a9c2c383f107720eec218842d07ae11f4873519587ea443a8c9c25920c946462af8561005d45161cb82cd2242457c8a28792a31f0e7c2c1805307e2463621983b8a31712940a65069873e16c41fa9068a3133dec8c3c5a5219d46162be8f7ca14b429404851838cca15b28c0c3f10bb545fe3bc8800a2fb201c3e6854e8fff1f043ff4787839207e237cc6f90f0d45ee40287f4a2f309f42ed5177a16a022a8bac1611d4d458e3c690d0a2b73ddc8ad9162a2e70e047c050db8382018c049c5ab21b502460488001012545c616b81f8a0b70e5401c83b082d705ac82d51639eee3da48ac868722c545be1be82fca2af0e748ab516d8b5a429a8b5c2471e7d45a62538ed4a2cb111c07a50b5a16a1e0a8adc5b3073e0fd41eb84a309423b547bf806122b61c3438587030ef21f0440288010ea21c948b28f330382)) (q (ReplayFast.packedGroup 6 0x1d244028703033a022400291048fbb05ac1ec8e1f00220fac7ae83e51ed23d441ce8ea702ca216c251808307ae15742a885bd0b823dfc79991eb0fba0a647be84810ca5216e7a88e1f1d4e05940b5801107ca3da476a80fb10b6123c2508f7f0b3a0b2c0a087290e561f9c3bc87d71002198c2a085c690b705ac1ec80111c3e0f947b48f511d4e05941f58f5d1daa466c1ce83d70b7a17047bf82e7059605f44e547a98f8a1c2e40687a885b31f643e0870b012107ee24490f282d7387c008912502d6123c25084a31efe3b548ac81fb0ef21c34395815b226107ee2ce904c82d7449470f81fb232e07ec8928e1f0022468c76a885b05b23dfc2ce816b22cd10be0e0825103d505ae041801102d60b1416a8f330382478c0f642d990b644948d18ed5010607ec70f82d922ea10ba42dd12523463b5404181fb02e60e7c008870d0e16216c3bc87c11e661f6c3a881c10b4207b4162814d0032172c893856f0ae615d47be91471eb947961ca83b0a3c71d4c3bc87db2377172c2b986951ef9468e70f91a302b610ba8d1c1fb00221c2c3e0875110b63ccc89491738d163dfa42dc70d0ef21f6c0fd9125073e00440e480850b820f5c3da82d710b507ee7a881fb1c3e059c217c0911c3d07ee892839f085e3cfc70f80110e1a45cc3bc805d00c6018402f87db1e663b5474185c104b20f5c0fd885aa2e744941cf842f1e7e0044386870b0ef21f043ed875122e6020c8d18f7f0b3a024c8938f330b820f5a8d1c0110b7a1774893859b0b423dec8f18f32a34307040f651738e161f043a8870d0ef21f6c892839f00223b548ce8f33010a17048b983d710b7216c7bf519d838216848d15173a24a16f438687790fb60e7c008808507ae449c29e85cea24b3da48dd8e1f00ca46743c987c10fb245cc892808ca33b387c032919ca2e700448b990f71efa15d47ae848100a646828ddd1bb1ed1439687290f6a3c7096c0fd517582d645d28dfc25b089943562cf90d483f702040e482df03f5462612d9188a3430e74008859f21ee127c2b791a11ef146ee70f80650e1a1de43ca919d802246562cf90cea09b1f6c400904ca27f07248ca50c7a3c61c0a3f6c76d22dd10be70f80110fda0e7c217868b0d2a465c7bf8f7d0b3a15cc32185c70fa220143a487f52376431c89f83d7091e128c3318ed522b30b1416691c31e6544fe1ec83ef22b23d72863c5c10b723ccc7bd89f7838244fa217c7ed073e387c0088f5113ee123c25a849d0942128c24c84b7095e3dfc76a859d02be273c1f5842f1eb927de7a88e1f02ce1fb470f90c71d4e46741ec84bd07de3d748e2867d1efe27dc048519d9ea246748f2839f237e47a604183d6a3cb004413685c30b7a17042dc8f7f1e66018c3ee8f7d23ca27628cecf51073e131c8ce91bf806a3d441cf801104da170c76a8061237e0fac7ae919b07ae16f42e085b91efe0b9c79982cb22963df45a091e58d1e18fa8dfc39f0022023c386870b0ef21f043ed875120ee46ec7bd85b907ad431e3f68e1f218e46fc8f2805d00c243c476a51e587de3d74008857507b245642e751bf873e004467f8cfd139e0fac7ae848300ae41fc1dd84c90aaa1544808c50b07ae008420485252021431e3f6839f1c3e09b426084c702da3b5403090c701ea00c401c807f1eba0f5c2a883baa18f0e7c044870b0f821d448dd83d70b3216f42e08f7f218e3cca8ddc011010a01fc79991851d05467604183d70b3217042dc837d1e663dec03182472351466e008808522923ccc8a58f7ca32f018c8cb81c91e6527de38687790fb627da8cbc06300c23ccc76a919585aa1ed28c2c5a122a945ae2ba91698b3617223f6ce1f00223da41f280650fda1a547be91730fb21f04385916700ca0e5c3458f7f00220f9434a8f7d22e61f44402878b22423b542cf83c5091e1f643e0870b22d61d2407e918522b23d7402b8129060a45a40a68f3300f6455474147ed9c3e3d440b387eca30b019400883e5090646147ae915921ed1fb670f87ed1ed145ce2b990f6a2e316fc8b8516b82a600441f28090a2d300442ce839707ca01941e29121091e3b54040814d01fa459e753803502c2023a3f6c06500220f942cf83970fda0f0a8acc03921db1f64852c7c10e1602327bbd02521ed27de008885b8b3a449a3fbc5e10bf11fc638690ed0b911fbe876870c8fdb00441f290a480233ddc34e80108f9b05d48dd476b81064652222c44509e517761cf8083094e0f5a23ec6a71f010266074916a80233d440088f330ed63ddc2d9809907b20e7c23e807907ae45a424790691efe16ac3488f7d0c86198c3fb88070fde47b48ed8f5d1d4e0a948f4447d80223ccc7a8876b1eee387c23e80831daa0b1c0af85dd1efe018c0498749100a1da417e869722e517763438f7688fb387c0088f331ea23ddc3b585b3073e02641ec83d7091e45a423e8f7d0bba41a47bf447d9ea20044799876b1eee387c23e919b00c619ec7bf80930cbf1d2440287030111177603191be8a9f0b148e143cd86fe0bf2008c76b1eee16cc04c83d9073e02141eb8f51232a1a5c34884b7095e3b547be80111c3e47b48ed8f5d1d4e0afc152815908de27da008cf770ed602148348f7f232a3b541658f7d0c863e042d9809907b20e7c1eb84990a52123c0e4919b00c20f347bd85a30cc600444008f5d0ef2) (ReplayFast.packedGroup 6 0x3a0c05280d90e421de43ed91ca8def004400282af07863dfc2ce83f723763b5403c839f1ea2449c1658f33039217041eb848f093a1bdc79f91db0f6a07dc753825b04ae09640ac80fb089e0b94741814108220a4c393872b005e201c3bc8031009a011c37788011eba39ac33183950a9a445a37bc00507ee01e41cf85c107ae123c1e18f7f059600442ce91bb0b961bdc3e888050fea126e8978f7d000a0fdc1e18f7f05961a3c7c0837f05fa0564753804922690f0e1fb839f09420ba21ddc4d709b6112a1d8c59f0f16417487b42af8786054c7b48005002233f48b983b107b20f747ae839d009a0eec79f917f014203ac76a802102aa3a9c2419063076e0494157903e877745cc3458f7f0d363e0400280111ed20ec41ee8f5d009a0e741ec91bb22e207041e181530b3e33fc67e85c70fa21f5440287fb0e921d8489481eb1daa091474180e51cd60e0c13a82131ef216341dd83b908fe126a3ffc58d23190ec68b991bb00223da42cf8397000a439475387ff1daa45fc7ae80430d2a0ec47be47ffa2e645c43ff8f68a02b0dd480a517387863da40088f5122e60f641ee8f5d23620014026839d1ea2054c24183bb076e15642c6919723c545ce8b88f5107863da48c591b0a2e30f0c0a980111ed20014799807722e245ca8dfc04d01411dd63e48774a2e746fc8b941f980ee072485e85bb04ba097c0fc51739d4e43960088f690b3e0e5c8b990e4a3c7057476a51c5853204a28dfcf3300223da42cf91bf238a1e4c3e087d9239700448dd85c4a38b00148db8f7f0786054c0088f690b3e0e5c1e29121091e3b5416a814aa37f0f0c0b18f50a377001400885730aea3df48998f5ca36f01dc3b451a3833a26aa8c4c7790ea51e2e0e083970e921e2c0f683c5058a11f6247814c87870f0c7b48005231200441ee8f5d090642642c68f7922663df48d18f510d3611f28d1c0110b3e46241ec83dd1eba0e74241907f000a42642ac858d23463ccc0bb91971daa45cc895919ca32f012403a9196a34700148cdc17700921fb28cbc0fd210600bc0618513081a10ea0fcc1f905a20ce28c5d173000a05dc008859f0b961f444028749233a3b5403a80fd23151c763c787fb0e3a035a8c4d1730022167c8755173800a00442b78575239542b60e09077048e42b28b3c18d016942e6204843a878700140088f6921720f747ae91331efa0f0c8b38f331d4e167c8bf8ed501f645cc8acc64309220b348ac50af8382091c85750b98786459c7998f6921723b543ffc0110b3e0e5c34586951efe3df432184910ffe448285ccf691d4e0014008859f072e42e47be857322fe3d7402183b188de0ec28bfc04d07fa446a85cc69507850ec61d890b90f0145d62f08ffca2cf00141e180771ed200440bd916722e30f641ee80a1009a3d728b3c3c31ed2001403b87691efe00442cf839722e23b548b39120a2e300140bd80110b3e0e5c16a814b091e0f148b3c7930f821f648dd51478ae61712364c52b0d91449615289c887873d4475380111ed2167c00283c307ba3d748998f7d057e0a948a381711daa03ec8b38f7f224a452c7995125800a072403b85bf03ee449407491bea24b3d4479f837d224a2c9a8b3c643059612448acc1410cc645fc39551479d4e3d4400280111ed20f747ae91331efa0a9415f89c88fdb01dc05043c380223da42cf800507863b540b887ed1eba44de2ba90eaa24f024c891d0ab0b9543ce3f68f5d1ea23cfc1be89cf139a12f41c8868f2389411e0e482df208d1fb6002913307fa46da1e1cf511d4e3da400280fb22463dfc8798f3300ee0f0c7b485bf0fd9448e1cb91228fdb07240fc81f7058a09648c48e830f2206743f38729027d0f0e75380fb1ea200140088f3f21e63ccc0e49127139e0ff47ae904d1efe16fc1e181f90fce0b143f651279ea2004479f837d22623dfc2639126a263167c16584910dee0bf2893cf511e7e0df45a191258d060e42879c011228a452c7bf867d1ef941361659136878700442cf83970f220f0a808c4090891387e0e481f903ee0b44827485b8f162014381808a8ed307248b840059c3e00440b583d907d60f947ae8f69073a001402e806300c23ccc76a85c1221d001670f801102d60fac7ae839d07ca3da41ec8cff19fa00143b481790906015c83f83bb0ade15542a885911efa216c24784a109463dfc76a859d22b2190c33187fd0fce1f5c2e3485ba02213223b4c0051c3e00440b583eb1eba0e741f28f6907b21da40b984a3010644fc1eb8f330b32216c3a987790fb61a547be85730b8d216e1ce808307ae07042cc81ed0fbb0b140a547699c3e3a9c01a801102d60f947b48ed501f6055c3b4848f09423dfc8ac814123ce1ca23b4c0050022387c0b583e51ed21a2c7bf87dd010a1da23eec0111c3e05ac1f28f69000a0f641f58f5d0d163dfc1ce83d70b821da6799865f2251001670f801102d60fac7ae839d07ca3da41ec87dd0906015c1dd8551000a3b5425191e8800b387c008816b07d63d741ce87dd09060f6402b83bb0b223df483f83e51ed23d4467f8cfd02be0014247849d094212647bf859d0596190c33187f5100220143bc87690e56102417d814109e60a6407c85130255001670f8f5102be00440b583eb1eba0e743ee848307b2015c1dd855107ca3da41eb807f010a3a0c79985a1233a))) (q (q (ReplayFast.packedGroup 6 0x63474b51739daa03ca8afc58d2171402e245900aa2bb01348adc07922b9103603c8818802b013400a82938b0e456a12bc7c90899005688a800504ae01e403b8015215d095e0a99115000a03cc12b8e85215e39dc0bb817b226633f473a8e7d1d0e452c73c4257a22a00148af8ed5002909560e4804d073a42641db855120e21e1c12b825505ca0a4c017840d015945c667c8cfb09e53dc676b83e11da500560bd90bd02ee054c7b8839707c201ac76b8e6d1e6a3aa416380fb033a029401d81c1027e0b0c00a515f809a45761eb855122b713048d95157833a3b5a7b8c1531da63dac85e8f3102ee44cc752914b1ee145160ce8ecaa27706747675135858e0b2476e512f883e0eba893d1c7075d44862c1911f8c4a176a7bac2bf1d4a3d3c79e8f751ee20dfc1528b26a22f3a041ed8e7ea22b446c00c80750292026c88d51138e9a07ba887d02521a142ae85590d0a07f40fc7b583e71eb5441603480d722221d348d087750b423daa880ce6d07ce399a87ad0d10aea010c3e9903123c943ce0349184a1cb16840f550d18aea1722860c5b907ad42f67a983e11e9d42be74283e11d0141fe79e83e11e8141ee74283e71cfd41d679a83e71e5d41b62cf9063a19e4176854845ca0b301a412281eb2226036a829d11303cd411e20f9088a07f0f841ed8f5e9e7f3cfc394503b8ae6173a80fc58d077133fe2cf8cfea01b178c2b644e189c213a42254fff817200ba7c0c6e507213dfe37383908e2f02940c6803b016a06f439d87169efb14341aa81989ef70b1433b4f798a1a06527b4c0d9222607aa7aec06b1ea31ca42d682451e7f1e548c481ea9e673d047428f3506fa091403491a89dab1134753c25b1d0716ec8384e6b854a29a267fd0cf21221f442e64a138dc60e421c9c533072526fe29290fa934b284c4df81a5134933f62e083d6903316cc1eb480d81a61bc23f2c0690fc9201e2d09104900b168488a480187ca447a3fec18520191fee2d090ae8feb168489347eb87f647b23f4c6a51ffd1f9e02f91848f9316bc3f447c780c645523e0c39d22751efe03891448f7b0e5c89047bb80e2456a3bfc1bf20e907460df81d083ab06fc0ea418f8302063a1d5c39507550eb61ca83ac8343060c0d041ef838207ba0f3c1c103cd0f161cb83c483d707040f541e9838207a21e3c397078d02a63bf80a88e631dfc39847718f921dc23cec7c90f8d1de63e4879c8df71de437d47218ef21c82386c7790e191e4e3e087928f371fac3cd470f901a1c3a37ac80d0de91e6640687988ee720643b947b98fce1ff239dc7e70e751e8e3fd87a28e731fec39c4713900e1c4a375c8050dd513563dd84d48f6f1ef426a47738f6e13523b8c7bf09a91c3e3dc84d486371dcc18d46f58ee20c6a054c70f0151005637a80148de71bcc00a46eb8dd6005237dc6fb00291f6e0c291a68f6b01ac8c3455d810615723bac07122bd0ba61cf82e88edb071c87a457b839242f20e9c57b03a50e8e1d190c08e571a84880472980e2434237bc39d20fd1b1e1b8901e8d8b0e7483d46c1810241b2324c5b520f1040e0c381028bc71a8c3244209839608222eec6a10d81153e35086c48a9b1a8436341f5839207d20c9c185032506560c28194833706140cd41e3838e078a0f0c1c703c107760e381dc83bf071c0ef43b7873a0eda1dec39d0779141e35285e287af0e7c1eb4297839a0a5a234c3a308d1076e0e381da89370d2c28343b9873a0ee21dac39d07690f060409046855f16f42ee41f7810245720b7c07d2325050e042903a81330e748294011805e157c0fb4005802212d4002801107b205bc04c8f69055e01c4799806b1d06050c03a80e921e2052c75382d51ea2058c87940118936123c04c8f69000a050c00891bb07820f748bf8f5c8783167c1cb91410781126e0b78005028608fe03a917882df050c0b88004813308fc0a180990b82001403a839f221d02660a184a3047e02647a8800502de050a04cc005028646ec11f8075073e0f5c2dc8f7b05d23dfc0088f330b420704164849b1d0602648dd912b0021126e00885a100d244ac049416f80ea05bc8bc4099813207a211fc3f7000907b62d081c1224607b20a1ced50a9a3d440ae854d1ea200143958ed50022050c03780671ed23a0c2e0854f1e7e111c7bd859b047e46ec1e18f7f0b8e1f443eb88050fce1fd43b6849a8a9f01dc0e4825903ed08fe76a814300de153c7b4423984720c8411f46ef89b6113a0a1c2af0e56170400280770dee0f641cf83d7091e3b5437787751d0606740a187290fce1c7c3c5c077039207dc12080da8eeb0014157872b0b8201dc3b0c1c922ad1bbe157854f8a9e1caa2a6c0050e5601dc0e48ed5002246dc7bf859d02f61d84157839f0b821ed41fb81f7058a1f3405083d70482038c7538031009a011c2478e8301f63d7473580a5072a036438d8721100e1de437788010a9a445a3b0c0050e5601dc0e48ed500de019c7b48e830b82455a395ced50e563cca3a9c4d506361dd43df47498a7e171a395c00500da0abc1e18f7f059a004488487530ef21f6c00891bb0b42171a2a6c54d0cc50bf61bf82fd20b2173a393c0a501b11bde76a86f7000a0abc1e18f7f23760044393859d224644a2393c00502f6004415783c31efe16741fb80791e6607242e081f70142090402380e31cd6) (ReplayFast.packedGroup 6 0x29a6098840d222a2b24769445b8262095c00a911508b63b2c534815d0d3a3cb222dd115002a095c098840d15d601ac00280eb0b5a1ca43c6878f0f2a40c4888918915da29a422685af0f9218b42a9845b058a07bc12086230a5a19bc1bb854f0d320b9a576ce59014a03641288ed90f9215bc2c38ed1007e44ba575c7e51da52ba681283aa826304c488a8e771593095c564478b890646ca098d11504ae04c43c58ae9159300543f2478b802a095c3f2801501d604c412b91151da63b2c72c806b0e5202943c7911101ae273c0d181a9077629448168b428263095c00a9115000a01e40508031009a011c024878b00ce29a40ce8aeb116204c437980a502aa395a534c19d136d1f964e78b55026a2a523c5ced71da239648bc80a5083e39aa22dcb5508a304dc59c425784ae005400284510d3a095c0028015222a39dc228840d222e1dbc73a91331d0e39f415f815922491146857829320f5095e00a825700ee33f422d80770142011c22880f288b7095c03b8cfd002a00148df903e84af1e2c34e82568727013416ec5870771095e3c5845b222a00145348ecf1e5a0e4c7a7913b00ce01342c383b90826095c0798f390ffe09147aa87e51eae0b742d785330bb618ac7ac4a698f16116c00a9115159200148e391330ede3a5c76d82bf02c627223d2d05301b51e2e22d80050f4a445400a8aed217a001488a8f7114d203ac3c580a51ee2067488282cd17520f843458f8897531a2c7b94aed9ee22b260ae91a294d3001483f88af033a4162457c5a10b5a3daa3d2cf3107c23cd23c5ce6d07c239a222dc015222a001403c82e9103243041eb859908b6019c050804d008e41d488080a50f1609443d280d9059a444488947a59f120f9c7b2478b9f0a0f9c7b04721848a3da222dd1bf234d0b7606d845b0e421e92149c04d00f2028200ad11502a60054149878b02ee05ec4578e811cea39f404a80eb1cf60df457682dd1d0a16d434890710f0e0afc7438375054a2b245d483910dca0e245d98351034e29a216ecaed1cfa39ec1be8e7716aa2a545a1913116b204f47bf8e8916722d5c16e81a707120d445284aed9cfa39ec1be8e771cf20b1c8b148af82f605dc3c58293002a4454457809501d63aac76e869115da0afc7678ecd1db60df45d4869707213b768d28a7a9d57469476948af915e01dc7554aed833a11342dd90710c2e2bb2755c44d0b762d64738c61720e122be0bd80eb115e2a52737c351200129ee0358a7b1d952ba65748eca915f45144578ae980d23b4c53dcf511d9922be89d9145058e455c8a285a100d246843a887930e5206747694803858e45423c5c293222a01e4174881919fa05ec3c58e771cfa3a247428e7900da20123c5ca9505ce44ec8a2913516710e4e7a783db1e990a4e0029115052600540bb817b1006471c88b819d00ce40fc0a9844d0b5e22bc03b914d20e21e1c3c586170c420b1438f82c3098a1a5c09f839101f60e4c75548af800a0a4c88a801502ee05ec401903f222e471c033815301d61a44343903f0d2e0e447ba83db1d463d947978f6301f616a48ac480380f2206467e83d720f6469c2cc91b107ce3d4c0758f32852700540239115000a200c73b88af052642ba457c15300f2206467e8e851cf205dc0bd91331cea39f48a58e86900f072401748039006005402382929007200c88a80051ee20674002817b217a0054075907f06fa2a4c5098a9e90070054023915a802b054c88a8005002a05dc0bd9185115e200c7298e7f1cea107c0c683bb032a412453d4803a22a00540bb817b000a054c8c288af100639c40028177100e1134574841d01e639bc2c187c89ce3001488a801502ee054c0bd9185115e201c20f8ae9800a05dc5748edc900f3b740338e671d463d6c05280fb007606741cb86f29007001488a801502ee054c0bd9185115e3b74033871d22ba39b47348e571cca167c07d819d219e4134403878f0f2239c47309111058601dc06d813f04820b14401515d800a005488a815302ee05ec8c288af1dba1c7420f8ae89cd739ac8234ae9877641240ce8ae88e3b019c7338f5f1eb602942cf819d0e3a433a76ece591da63b448bc80a5007e107c03580b50e221c548488785224d22be03c82e9103233f417388af1cee39f48c58e78915f0b9c76e8067236222bc5758ad1027646ec8ae8e6ca3770e54052803f0de522be89d918b22891bce06b88af0de546c68d88f2ea30b461483d840d222d46168dd91c700ce46141ed8e671d46029401d818d033a035c38d871f0e261cec05a8455037146160338f5b1cd2461401f841f014a067405a87110e32035a8e3ced307b63b428ddc079103233f48809075014a070403491a723620e541f3803f1d52455c07d80d70de7444437951b180d23a8c7af8f4d01f6067440351a79dae0f9c7685143807e411c2cf9142a32f396476b8ed31da2167c035803f2286411a8c9c25b0af546363d18784a2bb3994738915d1cc1462e1638b389dbb3b5c7678ed11dba3b2c2ba80690fe945762ba87f49cd740dc05a4015809a00547358e5302ee05ec8998e751cfa3a1c15f818d054a29a43ed81950a260eda735c015222a45747354edb9d2e3b3c1528eda9cd705dc0bd9133077606548d282bf1d2e3b3c76d91791cd5461e3e885cf8b9e14f42e651859cd2063475251799cb2)) (q (ReplayFast.packedGroup 6 0x1dc7308ec701d639cc12a8fd107ce0f6c0988ff51fc21c44832876b0e3209043c6ce531e49095601d83d902c63e5c03b80e9009a1fac8bf80a11fea05ec1f082551fc212c467e403b82c63e5c8c98ff700ee03a474a803b1fc201ac3da878d0f1e40c488887a301d639cc0528fed01b2090483290711fea154412b84591fa2104c02683fd07711bce2ca81de807729a40748e9502c63e5c7308ec70076029403b83f719fa128c792806701f6067445886f28e2f08ac0ef41638e2e058c1fe83f708023f447f08fed1fea1ca45d9878c82c71c5c7308ec701d63fb473981631f7205ec4e781551e4a45fc7e884391cd7107c5a841639cc23b1c0b1871701d23a544e78171234a3c9238bcfed07b239847638e6b1fea1a5c7fd8e611d8e03a474a80eb1ce614cc34e8fb902c60e0438b8413083e0e4c7e84e6b87b20f841f38fe11fa201e4026913322fe02847fc8f2502a605ec8a58fb89cc301240bb8e611fc201e4734c3f70141398602480e91d2a01ac0758fed1ce639a47358f97232639843da8ff69cd73fb473480e91d2a03ac739806b009239843944e6987c20f6c7fa8e678ede3f42730c0a50f1a1e3c818911101ae0674792911b22fe10047e882571fe9396608c83550a26400272bc5770b9533fe2238ff6976740c412b8a6981d639ca500c04523ca075423591c48f4316845d9443f87b20fb440c8ff4887310e426d843e8f3f16b403882471e7d1d862e08760878315d47bb825685fb135c224426184c216ec822413f84c23a0a069d10f04ad005607d8159027d003e00a80d3001e39ac74083c11cee01bc1ec840107fa3a1473f859f0aea0bf473e91b71d1245043de42fd801e00540698e6b1d020f0473b844d02ba100474283fd1cfe15d403b83d90b76464c3c38e7b058a0df417e91311d161a0c74443c1801e39ac74080d300ee00541ec83c11d1216a420083fd1d0a39fc2ba879f0b76464c83887871cf6090416a8e7d06fa44f42e2479f9cd611323c8c30707111cee110875906351c7e22c87a10f3e40c484891268af701ac3da824b2359156e14682b885f316fc8384191a04a173a06dc7d30b89003e00a840101a6036c8db800f00d6001403b801507b20be40c885bb0af61e1c12082d520da3e2476b8e5323561ef20c8c06b20da064217cc01507fa036c007806b000a0f64299869b1f1629ec7b342c389ce13c422541f98496182a06dc0150802036a0ddc5830fed036e007806b000a034c03b801507b207e47a980db05863d041be81910b7641c412081bb07823e242d4906283773b5c8ab815d1ca606ec39d871e83233e1482e87b481b7003c0358005002a0f642998f8b05863d0406d90cf0b521a0c7c440db86fa00142998f8b002a01ac06980770f1e1e448889057013e06442dd90710f0e09041628e5301b63b5c0d590f105f23aa4152868f1f0d0b0e00783bf0586034a0fcc00f00d600541ec859f219e42443e890d103f10b0e03b8ed483f30ff41ec806b03f108ce24583bc83f333fc7af4191877e1132051c55b0bf1003e00a82c314d228047358cfb19f200142ba80d300ee0f6472b91b71ee616742e287d30fa240c438c872504ae39a4023844d0b7615ec0fc878704820b1416a8ed300ce067406a80a30006003c844813f082610740aa8f6d1d4a08cc0c880ce9caf01dc1ec8f4f0b9e0df43ea90b104e609041258e831edd394e03391d4940300545008a6987ee10047b54a01802a0b0c1ec800507ee3cf40758e69115f095c20f86fa8fcb10543b940d381a639e400a83f71d020f642008e8507fa280473f445795da4342069c457002a034c3f284011e691f9603583d90b3e433c84887d107fa434479740d3802a100400a83d908ae3d7400a83d908ae034c1fe8f3b14023d023e0c7c10e511c862bc80a5007e084c05b9037075d1c6e1228069014a00fc20f80d90e3640c41d7853d0e41115e00a8457002a1004069801507b20fdc79e8ba91ed51e0e20e90888e3b14cc22e46fba31a116222bc3f71e610b0e1fb8e5883df1ca485484568263010c052841f22cd034e00a8401002a001473580d31cf23a1474083fd1cfe0f6407587831ca5034e735801507b200141fe80d31e6a3cc4797806b0b3e433c3c6903104ae03ac73040d387b239d409883d9115e0e5c394878d0f2a1e3c88890910fa2034c03481ef22ae035c05280eb1cd907be1ec80eb0e5242443e888af232e434438e40d382f6462403481c100ea03ac37d80d301ae02948688e6681a740c403481c10292052c87880f9058a07bc06986f10586399c0218e568587095c01d8ea2826304c4394879105861e3c88880690fca3d4c76b915702ba0b1c89c47e58e521e548c48069115e29a407587e494d301a4534919d1da104c60b881309ceb22bc1ec8f6b1eb629a62ba85cb0fa640c412b80eb14d11bee03a80eb1cda02940a490f101f23aa401d86fa9cd70fdc00a4e6580da467272cc3fd1eb52ece85590f2975343cc80391868f071e0c12b4aed8fa22bae848872894f7167c89b4a699cd239847338a018e5215d43e0d0910fa243da22dc5e10f8104c63ee9150802b04c403b80150142011c22d47e59ea639948a18f4c88b733f48b94257807e411a098d11508b604c412b80150d3a39e473b8e7d058e280222dca69002a445412b845b0fca29ea564c57d23c9) (ReplayFast.packedGroup 6 0x3fb2205cff90d263ee2112c2251fa2216c06c8e73083e10e41418b62844b089442d858901b239cc7fb803b1ca2102c76d8f3187e23f84797c5a504513b6e14185da8817089406c8e73007639442cc85b31fc208a601990a6844b216c11282290b12071c01d8e5107b21a7476d8fd1073a01643b7809903c246cc24082bd0522102c2b685b30e3f1c7c7f0440b8816141a5d8c5b30bb5216e2c4803b1ca2036473980331fee077c00b80591fa2216c7cb8edb17613cb614682e490b716240ef805500b2216c76bc69d1f71216e7fb85a71d8e3f4406c8e731da600ec72881651dae1c0c80387c11e4a3b6c42d8edd8ed63f8276dc03b1ca23b661f48fec9daf00ec728803301113b5682f82fa9da700ec728806300be3e5c0b78e949da300ec0b38e5081b33fb434e8fb901b23e5c755803b1ca205bc74a805f1fee3b447e88039011a1c0c84887b51fc202141fa881919fe12dc4e74ed180763944029858707f61dbc8d98ec7098205944e74eab807639441ec83e907c63f447f080530b0e46cc0428eaa81b33ee47fb803b1ca2018c2d380e71d2a09440f5874d0ea2444488e80d900063a9404483e902ca3b3e7e88ecb8ede3b1a755c4af10313aa62c38fd09d4b169c0318ea384a23a5e04690c303d53a1e2d290a69d03107c22c4e69807639440ab8e1f8ed63c925d8c03b1ca205bc8328e950482017c0528bb11fc233fc863808a99ff00ec728876b02b63c924f0c08104a922c601d8e5102be055c7dc82b11d8d22be1f883b890b71694032803310b6433a3e6c03b1ca21c7e1f18fec8e2300ec0ad8e5086eb0bdc11581df21fa15442a982ab1c3e413c00f81f504120b4c19c42f7855a22c201dc71100763f8403c804705ee3ee40bd8e6880771c4402382f71f7205ec01d859f0b5a3fd47cb84010fd900ee388804705ee3ee40bd803b1f3a0dd47fa840101ca028488d8e9500ee3c940ce90591f2d0dd601d8f9d1d020dd403b80731f2e3a5487990070fa21c6c7f643758e22011c17b8fb902f602841fe8fed06ea3f4238dc3e10b911c467f6803b05ee3ee40bd8711009a0ff485d471180763e7473988af1e4a3f441ca803f083e1c7c4f08e95014a019c388807900ee3f847cb83db0e351c464578f251ce60bdc7dc817b00763e743e680a11d8e012c07d8f8d037e083c3758711016d278617b8fb902f622bc792803b00e61f340508ec7009605544f08f8c8e3f0f641fb8fe100de1c7a457ce7322fe3f4467f83d908023fb44578ff49d0b1bec12b4e838f46116267fce7322fe3f4401d8f9d2236012c7c68239041e3fb43d2c41f08722c3a3a7d027075d1d0e5758f9686eb0f9c0698e7321a21f448488e8285ef00ec7ce83751f2e1d0c7fa82f70b5a169c7f08ff70ed6111c7928e9500da0b1c122819d0f490bde3a782f68fbb00f41078a3c8e9f15bc3a78f8d0afe160467f474f8e863fd401d8f9d06ea3e5c0258e8903c23c9414c82c70f821d3c34b8e8685ef1d0c7fa803b1f3a0dd47cb87dd1e4a0b1c3e0874b0e9e1d1c82b8e851f1a012c2c481e10d2e0a6417b8ffa9d0b1d0c7fa8e971fa244cc3b78ff91d8e0a947424e978e863fd402281d505461a447fc47dd8e863fd401d8f9d06ea3e5c0b8876b1fc201c43ee8e9522aa1d2c3a3917f1fa23a247c68e8b008a3b1c0ea804901fa0a641518129090a3fe2745c04305420752744c4010096446a742c04103a91f763a18ff50ed63f848bf8fd10802039473984391fda107c1ed8b508f8301b416391a08e8700ec7ce83751f2e16843a18fe11d02171c3e8900721e61f0474a806d088e3c947fb81710946091c3ee81e89d0315d42b98cff9fa244cc7fc47c18b4243cc0f58e95048e33fa3a1c74307c23fb23a1c7431fa244cc7fc857306ea1f047cb474386ea3e5c03885a10aea0f7487543758e863fd41ba83f707fa3f847e885751d0939e63d584d486eb1d0c7fa8e8100ee476c7638e89165239e41ba80a10aa2170426090991fc20f747e84e89854a0a847fc8f8d0096164c0f0437580ee1e1c838837500763e743a18ff51d020bb473c911b05ca0c7c1be8389164d39e6026804b1fa23a247c6474380ee00ec7ce8def1bda100473c85b523b61fac7c686910f0e3b1c7e88581008a3fe416282a703aa1a5c3a18e879ff6415c17bc37f05ed3a067438e810d223fd2740ce8722663f4414c807705da15d47448f8d00963a047f083dd21ee1f5c82b8e8b1d0a0282745c03b1f3a054c1be82fe9d1315d402281d50e8e1f4c2e783e71fd93a1e03b82ed1ff23a1c7c682bf0afe3a2273ac04507ba39d40ea4e89a3b60fdc2008fe11d0a3fd2743cff9053201dc176803b1f3a37bc6f6804b1cf23fd42b98e811fc2167c74280a102a613041be82ff20ae1f5c2e583dd1fa2165484c4e858b3e0f641fe90f71fda3f443e883c1212239cc741c0e51d2a01ac8674e81809601dc1fb85c12386446c838828d06ea0b9273fc2411cfb09c473dd0b30b9d39e6025807704a939de2c481de81b71d1c06d4e758e8e1f4c87b4e6d8fb2173a730d13f1f71118e23190e69ca7019c38c872523a603524f0cfd1039e3e7473982390872083c20f89e097671e2437e81d494d32bb42e448b1845e076a12ac5b50b121e1c83881e1202a077a0b1c59503c104c61a78389065208ea01dcfed02c63e5c0748e950076)))) (q (q (q (ReplayFast.packedGroup 6 0x8a473842d3a23a39b2114c03b1ca2017c04280811fc23c941f2859f02be4372113c03b1ca203642dd805f1bde37b47dc822703ea470c3c3825f04ba3f84010801705a23e34114833905560a5c2aa81e0844f3ee406c8617044d08a601d8e5100be0b447c682f7045239ca168c59f07ca101a113c2d105a603642dd803b1ca2017c838801f002e02147f083e50b3e089c7c68407806e0dd62bb8406844f37bc6f68375045239cc17b82268453167c01d8e5107ca08a21bac1db03be0ab42a98209067107e606c825b0b763a542448ff5229a18b4042808103ea3f8479282c50a7e0dd438287030e1240c43a3909120ae07e47f0803b1ca23a5402f90cf0a7a0fec34e86911fa23ee47fc803923ca057c32682fa83f303642dd825b03ea18b401d8e510c92176c7c6856f0aa6161401b8a3d03aa188c7fc820b0a5a0ddc151828703f2153a29fc03b1ca20f641ef8ea90bb5122674a803b1ca2122408083758076394402f82d91ce60dd47c6803701190dd606c825b0b7600ec7288def1bda08ac028907103be0dd404085951f723c947e8815f093b00e404744898076394474a805f00763944381909101b2096c2dd9071010a3f841f2919481b715dc2cd80db0fb90b66019805f01190366244849d1e4a0b640548e731fee03647fa859b0076394429f805d00c601947cb8fe11fda034c7e8854389460fbc67e453f85b200ec72880a91ce600cc046449d85b200ec72880a91ce600cc030912d09130b647fb80d91fea166c88e87d90b99121e15981e088bb01648d94459a19e3f82218c0330b36101e3f8808c870f00ec0808e5085b300ec72880d902023fd2124c49d093213ca054c0d91fea00ec72880a902030fb47f640a98076394408080d91fea02a47c685771fee166c16c85c88467104c1d741f9870e3ee2080c0d91fea02a47c685771fee166c0fc87f1020107e61198fe10076394403080631e4a3e5c0b38e608203387c01d808d1ca102a670f803b1ca202a474a805f011a02a474a8ff701b23fd42cd8703223a12243f187d91f3a172429f81f881f300ec0b08e50815301441198fe1073e071c03f80ab005e03443b68ec71c3e02bc7fb80d91fea166c01d8e511bde37b40738fed1f3a0584048911d0fb243442e48fd10ade15cc7fc80a900c23c9408084450862121c1de40a99fee03647fa859b007639447638161012244743ec85c90a8a150c29f87070f461c0c3f1870501f237ac378860b08b2117430482490486101c29885330d7602a4410476d80a2071c70f82331fc20e7c7fb80d91fea166c01d8e510eda3a54055807f005e03f47928061011a44743ec90d10b923f442b9878d1ff11db60288e1f0eda39a47ce476d8076394402f8ff701b23fd42cd824b011a1c1c88e90b10fb209c486885c904163f442b9876d056e3fe2734c03b1ca2017c70f808d0913014488e87d90911399e12890e4844f089c19c4e1f9fda03647fa80310076394401b8f8d00723f4401a8ec70f1a3fe42b982331fc23fdc2cd85c90faa1e8c22c84130f8f0fbc04c478d8b2a122c15b83bd018a078a119cff701b23fd42cd803b1ca2019486790a70f1e00c401b8039006a1e8c7c68fd11d8e16547f6840b08b215cc20982331ff112267fb80d91fea166c11581df0ade172a23fc4830ded102e2cd90ea81b3102c7f087cd01b110b60b0808881b33fdc2058fe101b23e74216879f1f2d10b62168fd11fee102c7f085a5007639443c68def1bda01f423f90d71f1911fe02c8254887f015c805442d9fee102c7f085a50076394401c90a6881700ec728840b00c2387a205c0d91f3a3fdc3c68fed00fe16cc01d8e511bde37b42168ec7006a39a404487030e0e401c39290b113ee3e5c20583d9087e0fa42478fd10ed612642c38f25088a03ec0a0847f058a46cc822805300b209047398f8d041e09c2205cff701b23e7401d8e51085a3b1c01a8e6901121c0c80389f71f2e1c1c3d187050e8e1e347f6807f1bde37b42448fd11d0239cc2058f8d00a20952205c03b1ca200d42c081d51d160a9c20544898e0e1e8c38287471fda01fc6f78ded0b0e0fc440c844308b2104c3628099115e118c7c68053090e39cc7fc857f0fb910b63c68fed00fe00ec7288def1bda399c3e38031006e00e40198f8d1fa239cc2c483f12366026440c8489085a118a733c03b1ca20fa473347c78076394404687030e0e401c85887c699ff09547c647c79fee03647ce89f71f2e1e3403f85b30f8e41c2222c443088927de2d389f68f8f03647ce824104e60df41c18fb90d323fea3c6c0d91f3a3fdc01d8e511d2a092c7678fb919fe401c38c87c71f2e07dc3c64cff9d9e3ee479a803b1ca2017c381808d01121f3467f8fe09e6b00ec7288031006e00d47c68ec71e67162476dc2b103c13b3e01d8e511db600e401a8ece8f8f169c3e34f3185463cca76dc0d91f3a3fdc125803b1ca2017c769870721620df41394ed380763944046808902be05947928ec70ed61dbc7f083df1fa13a8e2c083ae844b169c0198ea281b3036476d8f311ce600ec72882251f1a00cc769876f1d8e1a747dc82a102ca022434887051ff21d1c799c57f03a93cc67f68e73007639447e8843907d239aa76dc2251f1a3fb41ec803b1ca2036473980331da63fdc04687052062216c7988fd090b716048974225844a) (ReplayFast.packedGroup 6 0xac40b08ec681f3054c3888f2504ba03e4763425d827e00ec72880d9016a04047cb806300aa03f40f0856f076104fe01d8e51016a01ec792815b016a01ec03f8fe10076394409f8ff507ca07e406c81011f2e097401d8e5107ca018c15882db9d8e0ad601a915284bb00ec72880b500fe3f8409f8ff5002e07842b7824f8b2a3f4401c880083f3036405a81011f2e3c944018fb8827f036405a81011f2e01fc7f0807b1e4a005c2c481e1053222c434e8fb90f760b1c842410180fa04fa06bc5a10b9502d606b803b1ca23a5402f80b51fa200e4046911d0fb207e408090d11fe9040634e810083f304040fc8f970b421a747fa41019f7200ec7288e9503f23e5c0808167049e097479282c7033a26ca12ec0d70076394405a8fd1007207e47cb825d22da3f8212ec101049e097407e808309460532127c03b1ca2035c74a805f016a3f4401c808d0e06401c0fc8f97058a0b9c8d08775079904067dc80d70076394474a805f016a3f4401c808d0e06401c0fc8f9702023c9417387bb058e46747f08ff5033a0fd4568410182da097206bc03b1ca202d476c8fd0816b09740fc8f970076394474a805f1bd602d43b78ff501ae3e3401b8101049b15dc01b85a100be1c143818747200e1dfc0ea87e721ca46841458341049a093c0f7c6f90eaa087a06bc1f91f2e097402b876f1fea1684241803b1ca23a5402f859504e612248d984131fc20f647f687290f1e1e5485381ef22221c3400180d70356024205ac2db1fea097402b82b520163fe42b9803b1ca23a54052803300be120c8d983b70b2a104c7c680b50e0a0406080808c816b00ec72880330e261d1c05a8f3103aa062c7dc829902f2049a15ac1f91f2e00ec72882db1fea168474a83d905b21c0c803805f234244743ec845d056a3ee222ec1f91f2e168412e8057058e3c942e580fd0ade15dc2b98f8d1ff20adc24581e304e6033409542b583f23e5c01d8e511d2a0b6c7fa85a105b244743ec82b485b71dbc12ec1f91f2e00ec7288e9500be3b1c01a82db1f72059404480151e4a09742d683cd8b423f843b58ff484bb3a5401d8e5100be07e47cb8ec7006a0b6c7dc816501120054792870321220f347fa825d1fa23fb41f487291db9116602881de84bb07e47cb803b1ca20b6c7dc8ec7006a3a5402f816501121c0c80391551f3a0f347fa858701b218b42d7803b1ca200d402f816501121c0c848825d0bb50f3601d8e511d2a3b1c16d8fb900be00d40b280891fda0fb416943878df2202435540158e061c94803870503821f0416380fb0a8e079c406801483a30a840e842ff8b5e176a17bc58723010b6e763869d1fea07e47cb85a10076394401a8e9500be0e1c046911d0fb243447e882b58b9615bc2bb85731f1a3fe402c848684bf165422e422f8afe0a9c044873f03a9089e02a8f3283f308bc7fa8ed7056a08bc7fa803b1ca23a540fc8f9d00be089c7c680371da61c1438387470e723cc47fc82f71e4a057c12f829905423b1c24282db024d0bde01d8e5102ce089c7c68e9503f23e741178ff504be0a8476380810076394401b805f1da61c143a38f311ff21c2482b82b50d1a3fec1e682c52085089e01d8e51056a08bc7fa82271bde37b417b89e100aa3b1c0b289d885ef089c01d8e51056a3c940af89d8856b08bc7fa82271d2a07e47ce8153056a3f4417b8fb905fe3e341fd864885ff097c1508eca85ef161c01d8e5101b216ec02f85db0d320fc47fd8fe105ee3fb215ac153045e3fd4113803b1ca23a5402f80d900720ad47fc857d05fe3ee422c8f8d01121c143a381d5054e05e476344598b76162418583110f0e005c0f042ff8076394401c8ed30e0a1d1c7988f8d098e192215ac22f1fea089c15a42db831606741be81b6856b03642dd8585098e176a12fc03b1ca200dc02f80890e0a1d1c7988ff90e12415c3468ffb06fe0bfa12ec03b1ca2017c1f883d908b108be01d8e511d2a07e47ce80d90b760e1c117815301221c0c384905704ba41c43c38241058a097c79286c122de3ee212fc19d1ca509761c3803b1ca23a54117815301221c0c848805f010a46547f0422f807639440fc80d90b7637bc6f682b51d8e180c7c6855301021b0483887871f72097c12e82db02ca0ce401d8f9d01da0df4028822f139a0d340ed45538076394415a8ec7044e154a301c3870076394474a805f056a3b1c01a808d0e0a1d1c11380d90b76421c7dc86c10aa73c940ab89d8856b0e1c01d8e5103f23e7474a80d90b76017c6f78ded0aa6020407e90710f0e097c12e82d505b60ce47dc82b51f1a00dc2bb8609011a1c14818874714023cc40ea8fd11ff20a6483042b580aa0ad40ed83570c05182601d8e51009e015c7398fd1080e0fac3a2911d05b1173602a8593056e07822a9cf250076394474a815b234515163d884928a7f014c1db448987de1e2a203c5770fb909ce2ca8059077908a6169808c844f00ec74a81f91f3a03641138ff50c563fb47fd80f101b208a47dc85bb080e41c41208f350076394402f8eab011a1c1c858838304e5101e1148fb90076394402f80851fc20bde01d8e5107c63cd417b808c845300ec728805f06fe08a404280811fc23c941f1815f01220bde38387a30e3908a601d8e5101b216ec6f78ded20e209041398763223a3b4c018803719fd089e06c85bb044e)) (q (ReplayFast.packedGroup 6 0x84c6824c439886092c1228d2c988713c427384df09da31fc1238c98952b0c8c199823b09e2137c6a88c530876310a47fc323066608ec278818709be062447f8d5118a62a54678821718863e5c21e4c4399e2085c0c38189121a10947cb8d40952b0c8c199823b121d23fe19183330476243c1958323066608ec47f8f8d04c62a54278818709be062462182131f3a23f4017839d087a24342128d19048a3212621cc4f18863134122821111f93e7654a821306460ccc11d88d2921f061c0c4890e9f1b2a541918333047623fc27884df0876111c0c381891f1a084c4868f8908420e7482a8d211b4a00bc00285ad00e215640e983b90e7a1bb61ec86ec9f1b061c0c48f8d189a08444868f891f2f0e74469802e9f1b061c0c481c720aa00bc7c488e89f17430c046490f83be071c2ab802e921b061c0c4890d121e00ba7c4cf890842107462d4f8998ca10946c54a9586460ccc11d8187031231b454a802f038e341410788d2952b0c8c199823b18da13c426f839d087a364c54a8d05041e243c20f8dc29f0f0f7c85348ff830e06240e4802f0aae23fc6368e4303be34127c2c59f214d390e10788d491ff137c278839d087a23fc26f84f1073a10f4108890f1c86316c20e8c649c870e7421284211b152f463e985c691ff155c1ce88ff0426243c21281df19ed23fe0ef8c4c91fb061c0c488ff11fa00ba564c21118992a562ab81de856f17bc2f9856c83c70adc0f14207840e09a218bc39d074210d2111c5170a322fa210ec223062e0872528c5190a362b9a50dcfc51c860f7c7eb4a1981c20f4c226448b86aa02bc24544e389c610ec21b805719fd1ac627f864d0d62426c5e8476d94a22a545648a0b14321db42869103152a29445648a0b14321b845288ac914352f462308474941706ac0d68a0a94332f440d48a189593294454a84c515922d0a7bfc52d0a9d3dde08c82be9eeb135c26d8e949ed70cf41378f6a8ac7158c32941e38b26078a269c4d3082a11ca7b9c52907a6114a135c66d0a56153a133c26b0652099a3edc11b0fb53d461aa8f509ee3038c30b827d04d13dbe36a866d0e553db627c87dd21013dae0fe821e9ecb18547b24f678d96440a7b2c3790a993d8e286900e9ec3030c0ca4f298cba3ca2528ca5106263d841c886e316b13d861428b588eb70c4c3ad4f3f8a420db432e8f3e9ebf0d34186838c9eb701f40f94f59a38611326f7cdef101d3d5e1b685210d793d5614d86f89ea70dc413c83889ea304640c94f4f8b1e077a768c3711da11c7e1a3871f0c9a1cc440a8ece9e9b07f40f74f3f827a1afc80181a094a32a5452886e5139e06ac5ab4a5194a22a544e781ab1dba2d5a79ac30f0719294654a89cf03462942799c3131e4b0a141c84edd8a1a440a76cc285142510a621484d10a693b5e1a8810503253b5607182688eb70d441c647018eb61c040c74ed3818640ba13dc37104f60e3a768c27920393b3e2f585030d613b2e28190809d8f14347384eab881210d2754c6d50c2a41aa74ac61701c6113a291c5230a753a062868e738dae475a6f7c7ab08e910462088dee8be317d42f8856c9ce31b84881479186de1e423d9c6e30f6539b603980a09cd30d1432686ac9cc31c4424b4e538502473a4cec3570182064c08981170d56136c04a802f21be2674728c0e90159387e05f80bb005d37be06f80ac9bd7138c21d4cff8b1a46ca3b8c77110252b4680d86ac959306b45ab4a01870a404c357480d86ae2032154c34505521ab24dbc357136d278640b86bc936f1434355499d8182064c11d8235022e22c62c781e09043046415e4743869e09dc3a1480d8182064a401c2810fe31b8c3f1c31307211e2e286878a8fbb204c3ce85348f9b17dc062823a8f771b943d9c30f07211e3636c838e8f171b9c881476d933a1db40d781a5136d1db650581a315b51d9687c821a8ec70dbc184838c85531d94154475d86e61b7c1c74121824240023a9c7ab08e11d0e1b8838e8e5f143473747258cba1aea38fc34109fa02cc38ec10f031d1c4e02580a08e231ecc40f46ab8182066234cc235040a17e2324c36f06021cba305c05503b5182655880b31489180e2c481dc8aa71434816448b8a1a0662243c36f060e0e3222ec5810fb910362c483f98096077a1e6c3f908190d8e79882a31da90c6e0b28e8b0e7e024216dc07b20090ad62d681ea84c311843a9425da16e1f72129c07d04c1093e2bb80370e0a1c0c3a390070efe0754872834103fa02d206cc037216e101a05ac5a100c6439412791a0807702d406c84470075093e145836304a61d7418d41f98b42395a01dc03b1fc103e6293854e807703e47c680d9016a04047cb85ad03f200ec86b8e5083f302d406c84470f9a3f8207cc0b501b200ec72880f9088e1c7a07cc0d9016a03e42238fe081f300ec72880f91d8e00d406c80b5020245b47cb413f88de2b2207cc0f91fea036409f803b1ca202d40808f9700c601547998fb903f203f412787031da20974047424f81b202d4080874281f300ec72880f905b60ad476380550b9a0ac47fc81e10ae6093a15ac0f901b202d40808f970076394403182b485b703e406c80b502023e5c01d8e5100c607e416d813f016a00ec72885cd01fa3fe42b9880104bb00e40198fd11ce602ac82a40f98076394407c81671f7103e601d8e5101f2) (ReplayFast.packedGroup 6 0xfa45f7845c8ec341bc3b082688ceb19d417249f382ca0a844f94c7f9a420fa468c465f80c6197c4fb4c299b8e0fa46cb4c258c4a17e25f7d02b10b52eee0c3818500aa0ac40bc81228d03313c6968d1d0d0231fa564c5830146176a54ac0330072316a53ec037006631324b5cc2507ba307a47ec8fd07d60fb46c548fd98520f9c60f486d88061db23fbc3ad19a91e966c282d119ed1e4e87690d085a3019416846fd89e2139c2244681814a15ea2a1c06b235d117e22f85bb0b6e34d222fcdf30b7e34b210ac0650789016e1e4876c807b016c6a6803d042a117c60a83ed1a91117e0268d4107ce35221d6c1870946052210ac05b1a9a00f42a1803118a613c40c284df042a013402580491a8233c46548d49086e095c20f87890dfa07548438d3d02f627440848a52842b016c6a6803d0a8600c46298c15042a02341d6845f1a79150e2ba85771a820164678445f88be1a2c6ad445fa23a1f64216c59d0b950eb6382874720620eb46a082571a910eb602c805719e2421c6544215830e019403180611a8a344c66885430946054416f8d411a92356c20f859d205102d6046911d0fb2451a01ec05b1a9a314c005818702fe06246a483ad005e071c0e4855919e2344c01e85770b4210b422f85c90fa61f443ec8747200e447451e81d5042a08343408cff21320fbc60a8d451e5e0b6405a46818906120465482a71ab1117e2ac81d707b20f848d98d45095e0f5a216cd4918a635041e3c3e701a50eb66a4805b1a9a314c278818509be0e746a08437083e21ec45a82570f0a1e8c20f83e703bb069c22f405b98a613c40c384df0312016c0ee802f073a0e7c6a08d451a9210dc20f83db12b2100407b41dd86460ccc0e382350ace016c005858318a613c4273832b09be35240ee8d41086e107c2fe86310c4a35846aa854d12d61ad46ad9069089107760e38cf106460614197876f07f632a48d984811ab20b04153818d10d9075e0c381892321074631287f682831ad45f7405b82823504018805b0b3216bc2d98d451f0e305402481d080b705046a080310016314c199832300b6012402a8c15046a33c40eb8d551a920fa4797885b1a8a1e243b5870d19a2018404641d78b0613c426f86250bc210dc2fe405b82823504018800b0b06314c0c28ca903ba18942f0912107b20fd42008d451a92423c60a805b00ca107c2fe808d03ae1c145958a532062043c1d641dd828207466aa8ca91a820c8c273832b09be0cbc27686910d2e1a1c34e8d59091a35842a68d5b1a7a0af423786b5054a2eea0a0c03100b2013402b8cf1182a32a41fd81d11a92050468986910d3a35643c38d3d058a05941b14141828235140e9c5ad07c6429a0a0c0630ed620648348cd1091e356c0ab80fb18ea0b34340814083a332a460a85990b6a16cc2d88d131a8a356c031910719a2004424781d102e6443416287750ea21e4c1e341d19ab6344c6548cf106460cac1978d3d05720b8c15080b785922c92008c18706560cbc0a4815102e60b8a005c01103a2354462981dd1a8201646788217009a305401881d30e821d1438a911d085a35346a4842107da02dc005808c885b354434886971ab21a9c6b041dd83a2314c6a8801106460ccc11d84f109be0e942bc8425087a10b410b8cf100aa32a40258c15074a00c40c284df09da1e9454a83af0f0a1e2438a870d03ba164c6ac848d08de2edc53e810911f92a561f586031a991e960258c1500aa0c8c19787a507d6353434e869105791e9602a8ca90096305401883af0f0a1e2438a870d0f4a23f6045800b22cd1e9602a8ca90096058460a442d89be13c41d2843d03a2314c6a88323066608ec47e41d1952a00442168c3100960c8c199823b03a2364c6368ac90f4a370a216ca95002207446c98c6d006233cc6828055085a37441f58e431f1236b42238de30b36034c6e14f8987d63e12721ca95002207446c9803118da33cc6828055085a37441f58c9505b21c1481882571b8510b66c9842d1b2632fc7218705206204fc3488de69c8731d40468ce500ca1dac6d64cf388ba1d14828842d10b6370a216c3e91b8507460188059009a015c5648d05186232fc0e88c7519ca10b46e8877f0e7a401c679809101120f940318dad0a8634a2679c18702a6059488681491aea0b1425182d51b5a1dd4694442d806231d4672876b1b5a01942164c7580c2055c04441d198da1c143a38a3d080e07442bf8dd11aea1a4c6f34c03814a02da54ac323066608ec0088cf301ee2a541098185009a01246018caf149306345244c0389be13c4026843d042623f254ac03118060134025804918b62b246268e4318d21a446228c4d18b60c8c26f832f09da31d4160848d1529390e3bf874520a21e0c6324cf3810e03da665c3af16f342d40464721884a1c823f0c7e120a20eba54ac46f054e2de2487c2d5221924360c3815302ca055c6798ccb05aa051a47fc24b04e123f62128b0e900f1284172401186460ccc11d890f11fe0c8c199823b030e0cac0c48a951f2e2b24486801104ca0724017839d1f1231b47218d0480232b244868187031223f47c688071bc6091c69481c90021201e47e890d09e2061c27381890842371c2248247073e201c6904f8d91fa061c0c48c6d18e2091c62781c9005e0e747c44ac99f1a2b246364f9789e2137c21d4f8d841e))) (q (q (ReplayFast.packedGroup 6 0x4ee0058c6d00a20f6409d816f18620fb41f48dd11b261dbc8a4858906460cbc34e82bd03c105be09d83d9001631b402880791b5a0f841ed8dd11b2639dc06283928277002c6368051038e061c0c49055005e0e7c6c983db1b59016e27884e7211a016a09cc039044e0acc65f8de702ae45dc09f40d980a213c40c284df0312033c37984348163057c048405b801631b402881c709e2061c2738189005e0e7c225800b18da062402884f1030e071c017839f09ce0404224400b815e016c64a80d90162002c69440d981b20b0461884f109be02bc21d83d907d202646c940b181b2071c1608c3100b6325427884df015e10ec0c38185031202c482a8d93083e23a4529802f00aa04e2058c03300c602343819091200e1c140e084f109be02bc21d818500fe01ec6d68ce5072e16b43ba83c5027a04ec54b8a3301621bc206cc2c1186200cc02d817f1a0a05bc6e883ed0aee079469480630862023406c824e83cb016c64a80af001701f4005825900fa3a9c6b0416f80b6325405781e51a5205bc03e803c83cb341422e8d930f8e161c1ce82c1186213c426f80af0876139c19784ed07b20f8c0f283b90d8a36b43f48017003616cc834848120191f1e1608c3100c600cc046870321221db438cc3f10e5236b222ec2c1186200cc02d8c9507d2117442d8d510f1205bc3868d290dd7018c04642c180b632540578da080b70b04278805b1862139c06883f708950b0627884df015e10ec02d8c3109ce034422586eb1b26107c03c800b073e113c0c38323065e13b40c48719005e01240258cbf1a0a1f1c6e887c90b0a379c160848d054e11bc5db47c7883e0f9c5a847198ab2255c3e483e71ba11bae03c804d08ae0fcc2ac83b88273063465f405b81a213c405784e700b604e4845803c8273016c06884f109ce113c06884f109ce096c524844a80b734a402f80a5015e04e46f181e505b2430c02d41e589e2137c21d83d907c60fb41f48dad1ba2364c2c388af0d8a005c25790c080b7029402f8d290272378c02d8ce5006613c426f80af08760cac19782d90e0a1c0c88e9031212203543ec8729048a36b46a885b903ca468488485ab1ba200ec316868905c20bdc59d841f1b25079627884df015e10ec16381e5059a35d401d86891ba2095c6c987c71cae341202dcd290066017c2a382d90e0a1c0c81890910e5236b4375900723420b1402d46eb8a7a16842d58dd11bda0abc1f8912f1b25151e1f183ed1b5a1dac6e8405b8e0642440c387291b5a020c02d8150827309442d38f6881ab070438c900703d6079c06a854702721baa6ddc3ed0b420dd26d0c07301d2002a6bcc1a715b9358627884e7149211223c9c8fd0f26362a6accb4b195329640d28a9c8cbf056c32f4c4d9a9a0f946a24a49810a41ba480c3e120d923561f18f2e90d334a46728dad1aea370c2d683e32189101e01e840701c2301a3afc2470ebe27da3b0c5830e8316bc88f46b1858e2c522fec0d10585101e06880ec8707160c2ed430b8aae1564017420f848a235a0a2c3e107ce361201ec03d028a04040794145807a0ccc19587610df9034e1cf8448813b0c2c0a2867481370434358403d81ee0ccc19580d3007a099437e839f030e062404d88d7005d026e0c2809b151e292c0d189c6807b03cc005803d01ee29244348323066608d404e8c4d0705036e0c28ca881a703cc04e8323066621a411a8a4901ee00f400580d3189a00f407b8a4910d20c8c1998235080e13c426f8741048e33bc10785fd086e036c68c474189e2137c683820f0bfa10dc6cb80db883e2c3a069c383080e034c67782471a0d034e10785fd01a6349468c8d2d07ce036a069c2471b2e37541f385a101a5101e627824718e10e0e27884e709be13b42238c6122e236a410784070e821d14858905104ea095c1c18d851b76115c31389148bfb013446a4457830e06241ce804d005d027622b83bf06460ccc4348235149203dc01e800b0bfa1bf46268901013a0f8469ec3db1b1d027669e809d0ed934f60c381891a7a00ba480c1870312013401789011a7b1db40c2809f195320ac62dc8670346223a480c323065e0f641f08cff1a021204241820f1bb232ec16082a71201313600585e106460ccc43482350b0632a22fec3bf09e2139c6278c4d0bfa31a466184488bfb0f8457681f888af0c8c1998869046a292401e800b09e2137c1ce84370bfa316c62783db0b5a1e7c63891c908ae31a22fec323066621a411a800b09e2137c1ce8437149215942ab85fd073a0efc27884e7089247243138d3d1a32363c6d0807107c214cc8364d3d883e23a2434ca490312061c82a84f109be10dc0e380f7009600bc69e803d001606146ac8c5b07b61db404f88691126068c416485590aa22140d188c09ab306240c381c7009600bc82a858f1ab2012c0c28d6103c20ac4657818d10d13586191832b071235941be88e09ab3061420f83db10f622d44ac809f0346212269ec39f01ee0c8c0c2832b18c2361420f887b116a06340d181a5196621244a081750711292607b800b030e061419581891492071c2c7804b005e0784434889303460694416901d11c1292663280f7007a0ccc1918235000a083c52488d5830e062446988d5005d29260c28049149232da679c3bf0df9330e2c185e1195318942fd4bef9a0e35e41138cc288bb) (ReplayFast.packedGroup 6 0x8c4105839f020e33c467780630b421d7c0468d070e06447480387d90fce43441dc425380060e7c17b800b030a06240008031007200dc168810704a610cc067820b046233bc3af853117520ee6223846c84a7074c67b400385ee021c005800304a600c401c8037006a114c0c28189019e08c467b8ca10b1a120c1de416b819e08c40b5425384a63e146d2425387721174382808d01220194031805f00c2322468e8cd904a60b540b38d6888bb1d1c1f8800b09e2061427384df09da06242c68433077a033c240820b04621dfc8b88d0900ca167c2b9808d0fde1c6a1f8c08710d90ee6028804f00a60ee4382808d01220194031806102a636146598cf91a3a33642ba831b121e35a21dcc7a5206215d47c28cb319f20c6c09f8d690d2a36d21bac413086635248448d4085a306140c483f080070bdc0c3818505a207241dc80031f0a36c42cd837522d615d43e987d9206244748f2808d012211ac02e806102a633640a382d51ad205948a78cb286eb002c0c381891b0a0e74029802f08ba01741ba41e38866362a001c1c90016061c0c480010062000c01c8037006a14c422e857b08da01f4017839d0f4a32bc11881e31b3615cc205445d89e2061427384df09da06248b8845d1b0914c60c281891b2e1174683446d830a0624642845d18f90ee617b800b030a06241dc83f1806211b2168c2f7001606140c483f10b420b446a2845b214e11b601c80371a8233c422ec4330462033a168c3f10b420bdc2188db105a2116e01890a685a310c46d88087001606140c482d11a0e08c406784538eda10cc20144318b42018c85643f185ee002c68e82d103a633ba17bc03d05ee01ec03e830b00ba10c41f88033006a29f46348c49189e31141f2859f218a2eec62b43f1807a017418582f700fa10c420d83f122da3492218cda918c2369401983ed0451106e2cf83e5214d105622d8dd887e30f8c6df43c598fa1ed468343b9989a35146a68d550b36429a16cc5a713ee07ac1288c82841f3494696916b1a3100566468cdd18ca34841078033014a091400a420f81220b6410743939a420914646430b807a01fc17bc08701d90b063408d12853b0c14188814a83a701440e9424f80b2029a126c96b0ed9083e0ad8c4883df0674670416f82de36fa0f3c6330b6a0e0a0f2c25908a5067e039819e83a7163c11881de837f06fc0d281ad110906fe43c81a7129906e64568865036623020cfc0e501d200f20bfc0e9089505be69e8da8827718cc2c18bb08273061c0c4830a81ab061c0c485650ace00ba054c0730585029e1168f4e8017002c6e1405b8d3a0af200ac0d50e05002e27884e70152112c00a800b18da029c029839d0152325419981870656062408380791a5200bc02d8d5104c6083a02dc00b18da03ac00ac00b18da029c029839d0152325402d8d0502fe30c401b805f0276041c69481391aea005404687050e0609343a390071ba23cc40498de70cf637b200ac1391aea029c1ce800b18da014c09d81071a5230c40548c9500be016c682803707da151c6e88ce50b0e12240af8cbf002a022209ccc3102720fb434e8dd08273029c1ce800b18da014c09d81071a5230c409c80a9192a017c02d8d05006e05fc0468ea5049a378c6e885b90c5a0bda09dc0a9058504e605480f4820f061c0c481c9010a00ba053c05b1a0a364c2c08045072a137c2788435015232540df800b18da05fc0c28189027230c41f4805f011a03643828707041640c43a38739019e3a8c8f281d5009e106c20a8341197e11b414e810d021e041c37880a701ea09b40f7821f033e1d540dc85310ee504e61998323030a062402380eb046e033a06cc581008a42dc51e40a9801631b40f3805b1a0a002c63684f10666061c191818509be0624136823701b203946188037015201fc09c80cf005e10d40e48d290276151c2238ce50cbe378a09dc06300b6341401b876d011a0fc488e8dd10fb207e209cc0a9001631b40728c3100a6013c6c98cbf07d205843b68091223a1f641fa8dd1088e45ac6f140a980b634140058c6d06660c8c136823701ca30c401b80d9030e06246d683e30eda04e4032808d1a521c0c0e4807d212200bc029804f1b26100c65f8581063635d40fb8ce502021da43de80a88273016c682800b18da0394618803703a503660c284df0312007418b80ce80b7002c63681870312071c028805b1a5204ec06c9055005e364c1cf8dad02720394618803922d904e60058c6d03120144278818701b2071c017839f219903660058c6d00a204e42ca80d919ca05bc38b8d5081b3036427884e703ca112a0f3c0e71aa107960398c31025e016c69480d91b5a017409d88690f7e37b40f381e50ed9079e0ad809083cb016c69480d91b5a04ec09c85ad0e06447484887d90e32374433f85c90ae6379a09cc00b18da0144278818509be062421a80cf045635440b7813919c905be06c8dad0276016c694807b1eba325209cc00b18da01446c980d900ba04ec02d812f0bfa32540728c3110d21db420185890272078206cc05d0276016c694800b18da0144278818509be062403c807f010630c464a8ce501b2364c21a8039019e08ac6a882450f4202346e88703200e07ac0f385ab058e37b43448d7481b301fc64a813b00b634a40058c6d06660cac06c822b1aa2098c12283ef1631)) (q (ReplayFast.packedGroup 6 0x4fc1538bb28197000c0658015080e002c201858d00a610cc25e83bc8197032c04b803c819713c427380a581ca112a03ec3931a91005600584f109ce00543128448802b000c00a8401080e002c0e9869d080230646078323065e1a4415d8c3905462cca00ac0150016160c17f86fc802b002c31286fc8007002c001801507b2160c3a086fd0196000c00584f10666139c195839f020e029401e807f04c601f422740a5802a0f6400587ff073e032c08380db0666061c1958189014a01fc2238c7f185200bc132824711ad0296005839f0196041c00185b30666139c1958263014a1784312807d0c461a5c834854e814b13c4273844e802b13c4273816b089205ac052800b000600540e881d319f2036c06585830bc2189407881c9030e0c8c19581890b02036402e8061005e33640fb83891ad20df40b3831b108a05b465941d1802a002c0e9816b014a347403180db002a032c00580030b0633e401b808d0e06401c4fb8db10bc2189406c80f1a1c6361203ec0230b660e7c2c1822e802b0c2c06580db014a00f400a80f100ba002c001858318c200cc0468703200e0b0c03e8d1d13ee07446d8401580ba00946d28107010601fc00a40f1882600f4043823100fe03c2117c5e10c4a188c117856c846300f402e80a518c200cc0468e830e0d029600180a5006600d41188a950ede3112118c00b0006029401b8039046233dc1fd87fe8463074c00540a599e6029400580030b0617840fac6250bf2077606285fa81f7009486940a58016000c3b680a50b06178431285f907f6423a052c065011a1c2482b87032122401c382803d072e036c065800b0006160c278833309ce0cac26f84ed03ba09a411885b50102429c29e85490b4a31c464c8ce904ba02941e286f103c203ec0fa829917de0b140af82fa83bb00f403e81dc84630efc1608c43056907768b681dc845f139c195832f09da19942a7868d0bc5036e06d822e844b0ebc8158a3c81b7000c34380db1a8a089400183fb1a8200e48b08d5a845f036c6a2876d044b0f8c6a440db844a0f64117807f19060e7c06581071a26018c001800b0ec2355416c82510e9a444406d872718a5036e8c780db1a810896117807f19060e7c06581071a26018c001800b07ea1d846aa822505b2314c3a882d1214908be1cf80cb020e000c0058187031200f4017918f1a82036c689832b065e41a43b583f51ab60bac66882cd1265036e1f48d488197036c06586fc83f306cc0d6898e83c7069c4cd40cb8016032c00141dd9d0e34b2065c017007a160c2f086250bf2032c2fd41738b023a2a06dc0db02d7000c1fa876c81b7036c0018017007a0144027803107d232dc002876b0d3a160466e8d6d18ea1cfc74540db802e00f40278053195e05ac00b803d00a2014c67b804f195e000c018876b19aa018411786911b35000e043800b05ee000c1ec87ff11fa036a0b5c15302ae1fda06dc00305ee002c1ec87ff1b1e0fa46df4003800605cc69280db1b5205ac2d6845a82d7000c0b98d2500c60bdc005816b03a6340206dc2f702e6000c6928d4d00c6036c6c78039011a1c0c80389f71baa021c8b2417380060bdc06d8d8f03c60e7c083804f00a232ec6808581063607746b8806119c205cc48741dd80060bdc06d8d8f03c60e7c08380511a02160402781dd1975078e06d83f083bb00e4046831b0e0a35c4818813f0d2a37620b5c0db1b1e03662c08039030a062404680d90e0a082c8188233019d036e0058187030a06241ce858d00a610cc1de80cf041608c4680803701b634940e48107005e36a402e807d010202346488ce10e0a1c0c3a39091147a1ed43de857f1baa377422f841481b700dc031808d0e0a1d1c51e857f09023762001c2f7010e002c0c2818901b6000c0188039006e078c0b5400381b6000c17b81dd03f20ee41cf810700a6362a0fcc2f7000607741cf81f9020e014c027805106e907e600180db04a6061c0c481f920aa00146e38d491a4215dc107425380ba021403f8d49075a34820eec1dd01b6000c12983b99a42018c6a48447075b32347c587e684a707741d280db03f1083e03187fa83f3021c6e3859b1a42018c3c941dd80060e7c08382f7009e01442ba81f901b6021c8b2916b1b8d036e00182f704a6036c029804f00a20774107844706ea15d42e781f9802e1f4c3ec90310e8e44748f2808d012201840a981f9075a327a0fcc1f912190dd667b8caf0aee365c2cd85c90fa61f643a3911d210e024463a8d6502a6243c66a420f810e03d20fcc10d03a9077606d801704a6000c0ee808d0122018c0308153075a33320eec2f701b6014402780530036094c001911d0fb207740fc80631b7507e688e87d90e0a40c41cf800b1a32083c65285e10b7204fc8688d310b3a162c69a86450ad9077667b8cef0aea035a06dc25300060e7c17b800b030e062408380db082610cc0ee81f9011a1c143819031200e0dd48448cf71a32071c3f3802f00fe11b20fcc18703120174031802f038e33ba0eec2f704a6036c00584330826000c1cf810703f2077404641f9801610cc2098705223a40c43ec908903f234620eec187030a062402e8063005e3464433888f21121e143d181dc81b7000c1cf825305ee061c0c28189019e082c1dc877f0e8a4474046809100ba054c06d802e8773002c0c48185019e) (ReplayFast.packedGroup 6 0x33a582c6970c752c060df88ad0366219254ac5190a36145c5804a7d89ca13bc22747f381060f5a219c5c10ad90ef621983bc88bf1fcc2e342058ada081422f4a7b8aa20f5a530c063100926d60e389b4851f13942778448807b0464161817d051a0a3c01e48e1905a06d44704a3d8d1e0af24dac1cb046d26762c78600930f3d6c17c8f2c8b2302641da86f70b220afa4c1c5850b120aea08fc11f076d25ae2c391b292af13e427b895e823f0d5408f8053032525361aa81cd057a0aec0e384ec9267144c21a490f955e17ac578490d86d22c5a454c58f07f107e60fc81ad036628ca43ac8a9034e21d2430c1ad036621820fcc1f9152523f647e8d7914e123f60d681b3147d07e60d38a4e83c707e40f181f9136a06c451d41f9836a07e20f1c1ab03c522162c683b4877b16341de42ad910a2a4a155c2ad0555230622a8f6c820f030c08348b1916a3b2c44c48af818203da442ca8f04de2a32249c517092521b64ef8ecb141921a6288822489b313642f1485b8042005c09548218a3e04f40d0480186c20d7c58247f78476015445847e986120e423f3ca5913ae068c54e47a3a0421aba177cb3f16620bbc5a5471d822e064a19cc3730f450a5e14b83388a0304bc0d043438686140438e47698a26045c3f3461fa02642521c3c13d0ed10d9e1b3861e841b0d0410682a305360e1a3dec36f0f791f9e06481948ce30cfc35746678cce19c415b47cd894a19da323c5bd0c8d1bd60fe83410de9086e3ab86f5053e086a3e4c58f0bf1151e1bb85468f8f1b643b146ef89ae1bba154c64d09fe0434154461f8a3a187a3dfd02304611ef6184838a8f6b154431147a5826e1da23d1c34f071d1e8628f8bfa8f2716cc2b647878db2153a3bfc3770cde1b647bf476986ce197416781d08eab16240f0416380b2058a3a6c33d04351d162bb81d48e83005c092473f86aa1c9a39cc6bf00960ae2393c11908b23d42179c2f316951c962c48585057d1c6e7ac82668de3174437846bf85721c240ef461f8cba1afa30dc61b0c3e15b238cc04f00a20afa38bc51d0cba074423081371cc11166384845905711c2615c85930579133615d858f09991c1e024812488171b2c20546f386e61bca37ec50f08691bce36e853082a305f425b81508de316fc34f46c98fbe1f5222fc5f108be15b2355c3dd1c711a3614682e08d030d4c08f80c7032519fe4048673902e0742336c075028d19a61e485290891053603a814c8cbf01dc3c346458c2614f230ec50308421aba306c513217117f636a853085e7275c1798b3e8b570a3c07e82b88aff0cfc35645318c2614c22bdc52d233d11761e4844c839b073422e454d89ae37aa2a4c605089d151e365866f1efd14f636a906a8a6314b42a645078d963b2a278c1cf057113b608a811f005d139e23790f489a70a442f144cd85760af402a81de8913260c4c3856c88db19b4364445f881e141a22ec28f005d116e09b849688a7176436a863e81a70e8406943bd80a60ef2155c2ab067110b61588238882b184c31c440b8cde1caa203c7591ed50fc6028871682430d5409043c58c1a18442b643c186aa40021dcc529089d0eb60b6899c81970f8406543938b42127a1bac4cd09a50cbe2c08e7486370f841e0430b87ce1e8217fc3dd14f505be204816e85ef145c80b42eb8b36127a16cc573085903562bf80d481370d1404d42d1806a31d2161c35510410b0614187cc856b018c733425d82b2452a0ebc52103ad07461b381d084a714948cf41458a5a0512126c50b217108ce03882b4846313fc734413f808604fa117c3491d9d08961ab86aa8243144409041fb80ae12220fbc06f0f7907d61a8819683df016437941eb810a33f20ebc36d0d75074628e8724831319a433982b6830f149c1bb854e82df457c21b416d81823d420b5c0c30fb5051630e866b0bb9050e02b81fb19fd041e289819881e319ac8c140db806e15dc40040d98a1e102423140d5854e0752065c0710815004604184a3002102fe89181ea81530b1c0f6403d80f60542018c1a517b100562c080da8007000c00a807907ee0e7c07881070312061c017803d00161ffc0eb83d7094600c406a813909e2139c072844f03ea32440f7888e80fb03142fc4031807a0ccc19580e504c600c46a08c851a323354122819d113500c6195833304c6238c46b83e700f9000e00180a907b200541f78c1f07ea30b42ba839f017e041c0188407009e30240288c0f01b230e40658c3522d61f4c3a390870d2a3062065d165002902fe1f78c1f07ea30b42ba8c1507b230442d087a121a2301c3e89007088e01fc60885a107b230540c38c350ff6091c03681e90792303416281508153000c203800b0152074c60740a9802a000c0548c2d0ed63054195832f017e01fc2239069186a038c065869d05ca050a065cc3d0b4630340c2832b065e3044175806d048e0b348d48ab7034a298205fc003001600540548c2d182a101c27884e7180e02fc661844e817f1dac606806700161ffc60f80450b020e7c10580bf147a041c39e8c11200e27dc3b08c3481531db4001840700161ffc47e40158006002c06580150152101c3ff824c81530054065800b015200f43ff876d028a36941ee8d8a802b00540018c2d0196002c27884e7213e00f43ff816f0ed903c600b80470079036e022822481b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12441658b3c962b1b345a54a6f85c629ba53bc0710fe9261e02a8eda8bab019404642c191ca17442b6405b8baa15b2013c3d9004e016c04c82c1130e0f8c1ef8d8c930f30ac1ed8c208583009c1ec805b01320b046138d8707d2369a02dc9870ca2058c1ec825f0ede016a328c4ef09ba10dc0e9843480b70c94198865100b5261e4c38027058229b66178dab07c637024fbcc7d184e0f7461049878582009c346d0a318560f946d34027804e01cc27282c109de112a06ecba50131009e02582c107b20284013839d0aae07841ec8325066231a46328691015b36ac6c883db1b81009e1ec804b01420c941988c8907b2012c4fb802701420c9419881c723b605ec0568e1f08b2076a056c04b07b2028416084ef066a27dc0bd91db223631a435286a3064a0cb419881c7015a03a406e838907aa261c34687390e12082c2b68a7714da0f6c68f8d6b1a8e336c163837d166d29b6192832d071213748008c5d1a36350c6588d6719ae06341be82c714d929de6e08d4b1a4631842d7875f1b9127de02583d9066213ac0e38a7685830f6419a84ef066213ac0e3839f13ee2c540258079058203ac07480ad14ef040c01743d5866a0c940ed81e10b1e08ea081d11b23b6040a160c3d907aa27dc58a82c1009601e4050832d066232fc88d817b100e29da65fc3d913ee2c54025807901420c941988c899912058a646c247164132268998c648583012c03c80a119760cd4192832d038e36440f7859502c6314c84b809902da10cc2dc811d018a0b046938dd7197a31ac5d28d4f04ca091c0c68a6493ef0f5465d83d913ee364404c8ba5182b32ec0e385950866349c64481ee974b13bc26e824f182a10ea4fbc3d507b20fb45d281c71b1a165462984330b72348c6e48c530b32171c0318099082607bc10587d30fa21f3c80385ed077e371412789f6974b0f541ec8d8d02c6097c3288c8c962b0f5465d83d9185e30840b1825f162a15cc3288c3a962b071c1ea8c210b2a13941cf84dd0d4a13bc19b8647187e32ec61783d904be11ac629859902c60a642408c3b0c86193c8708bd087ab0e7c35286a3038e2e942b683d5174a2c541f383eb07b232fc61545bd986e304c19a832d04ca16f460b4cbf838e0e7c19a833109d6012c0ef911b23b6040c0178e1f082131968ed817b05792e9658a83e707d60f6419683310b2630ac6e5804b00f2028488d91db02f6337c65c88071ade09746914b1599762c54617804b18ca163c2c98ddb1ba60f6403c80a1074a13bc192832d09ba0cc46e08435083a446c8ed817b0786338c1728cbd0e1235cc6ef82cb054a2e92632ccbb162a30bc1ec8079009602841cf86a5066a13bc351833709ca0cb426e833109d6071c21986470ada077c6ef85b92236476c0bd8ce305ca040c6b982cb005e387c7288c649977071c2c48792962b0fa46e045bd848e2c52250c6a30d4216f42504807a386201c0f5449d8faa42c41be827480c301840af849c996f409409f4cb38b921f4c3ec9031223a329465882d119ad32be6b98d671afa139c6564ca580721e0a219c6a50d460e7c21944a79aee00ec2e787d9223a02c46508ce685bf359c6c88d870b3a367c2e787d9223a02c466b84a705bd328625282df8d461a842df82df0ced327e272839d038e165426e86a509de0cdc3238d3707da1a541f78d3301320b642098c9b9d061f5264cc5c7191a0fb42e74c9587d636324fbcd4b21e627dc6e48da71923111c6474c8d8ae6372a3f7c5c90fde1baa644cc530b72375c10580630ebe353a3c9c6a50d460e7c3c94c85806600d46234c83a256436a63fc425075d12761f5849c8943128433b4c7d87ca0fac6c34c758ae2171a638cda307be3102636c2c9059a334a571c2c719d529de66b8d1b1ace350c73282c702ba4772521c59503f526960f189a5148606a40d18a7694872b8c0d78a4298d331a41f083e71b0d31a66d383dd1b1931966a78d27066a0cb41328dd7048e353c6b98325065a0e241be8b9498c3348c0388da698af128c0b8814a98a71a9435181c7073a16542b64c4f873e1a9435181c7189e15b42cc85b921a241dc6cc4c4f8b1e164c62685a1207634ca626c49f228e37a2624c59f0b42347a622cdab1b220f7c6174c438aea15cc6ce4c3d80d2091405f412b824a3d7c0954c398aea0f7487b4c3586a2064a618c3db083a15e48678001075d02fe2d080be985b0d3c140838e8f0f0dcc3c34c298812326a60fc075009246d260cc2a105463b22430c86111dd305611581ee982300e40464c0f8b5a432a3f0c425007e1f848ef4c0d971617ac5f84c0981d610e23a0c0210e81301e1b7830907111e9614587a4904308c43268dee86670d9441040d580820352001c33300061794191823a876301c41d84bfb80f643c25f7cbef10ca06c44144bef834e06ac4124bd9948e06c44e1487590ea26ac0d88a3297770dac44e4bb789461fca5d9c1b5176306b44d5403d8dc600f40f14b058aae15943004b01936606c451c4875834e06ac4c846ad86921ab238cc52f160100f634d8b0510ea18bc371803d02da07e201ec0df007a03dc06181f8807b12dc34780f70e3200f40674b0590ea18bc07a4875960a21d40738f510dc607e243ac6e30dde403c0fc486190c221d25d4c4c723812c163718b0501ee074c188868f1eee07e200fc01f002e) (ReplayFast.packedGroup 6 0x17243e890910bca194435286a3064a1a8419881e1023a367c0fb8cd7188e089c68d9193219216ec47b86c1147a1902113d091200e0e5c0e08775181e196432e87cb0bce2d9208ec001008636442b88d8d0d4a1a8c0e3811d0ada16fc2db8d1b0196366208ec043000236342f2865111d223dc2108c5d07e201be34186408087009c0e3858900860efc35286a311ca15b402dc5af051d010e2c486a50d46071c006c5d911ee016a000c651004e1a9435181c7023a00042c4800d083a31945a8400d800204743488c4d1b95000608e800100860414328802709ba13ac0068593091a089c2cf806f09ce372a037c783204a01ba113cdc11bb610742378b5c801b04743288227001a0bfc6e0400d844e0474328800d05ff10745b1400d823a15e401382ff07e2319c00688a885ff167c1138001004e0c9419686a116b243d42378dcb0d2a1a3c26182c187162c546e74227823a15e42f280010086009c160859f0b92089c87a87d307e211bc81886410f061a3c6e542c1823a15e400080430ca20efc01386a3038e370420e8b5111d20ebc201878500961f7c0ef820b0bda0f146eb42278af2167c2e487d320621e0c4548c66823b000432880270d4a0c9419686a1038e04746e2858f0c0217e41168d4b024a37042cf90f508de372c34a868f168635ba0bac2c11b9d049635286a30ba21764472856c823b00043288027024a05d411382ff023a15f42378b5311da10946e9890116f1109635286a3038e074c2c78c6b0ada174c2fc42ff820a0c9426e80af083e066c5ae8a5308de043c0858ddb165627441888c0a844f00043288175004e0c6c61c8cb7023905d60138325065a1a842c986950d1e1a440ba831b044e35dc6378df107e22ba46a94227804e1a94192832d0d42074c3008c5918f608b45748c5482eb009c3528325065a1a846e98d731bc218041168ae91a9d0496000810509ba13ac24684e509de0efc22481c70d46009c2c984bd11ca0f145ac406ba1920a3a006d0310fa630e2000c651004e01ac000800d083e05d2006c0010e1201ac3288027024a0032037c59f21a10036037846b004e089c0e98c6b0b3e003417f422798c2374a08ecde903a631da037c46b0b9a01541df8755023a1094113806f16f2074c2be8de8844f089c01384e5065a1a8419884eb08023a245ad89cf0d0e12a41728b551672114432e8cea96f3009c03781d316f230ca212c027024b10740ba40018e121734035846b00aa19440138dcb0afa00046e08589044e04946e28175084a319c1f88d4b189630ac5bcc06500722de482d40018e120004035437f81d60dfa0bac4bd16a10006235859f0b9a372c2be80270b921f4c3e8903121220002035c7090ca2009c03581751856019401c8c7d1b8243b461c4c7d8b9a372c02a8227024a31346e241258b12009c35281c7014e04942fc4c6591d2016a626c6a70d2e373a1bfc651077e009c1f8822b0b12100c5a885eb161905d6035870902ea352c1bf80eb18cd0dfe03586510e120dfc6e285cd1b9615f4013842511522d4481887d3080230e46e0417580aa09b462682b102ea182c63283d4989b1944625c37f0b9a009c6258dc108021db2625cd6f04da3714192832d0b3e31343ea90b118630e241be8b450bd609d2454c03f18fd0dfe2e68dcb0afa015401386a5038e163c05388a90bf2261c6a5820b1ade04941bf8dc09687373c574c38b05810dfe2cf8027093a1722160c37f162a130c5a141258d4a1a8c192832d0d4218c46e7838b162a130c160406b8e1219441df86a515d2107420f806b0b12049448085f90c4a0a3a480c589004e1a9435181c718de0fc46a989010ada16d42d78d2b129b1e7c6f2490188022392092c0551cee162401386a50d46071c03781d3186600e47438de50b5e15b401688e50182131c092406f8b12009c3528c0518de00e42fc86251d0e31ca035c06b004e1db2035c41d083e31f402a83bf080605dc618894d210601ac625806f05fd01ae192832d03a603ac0728dd3192e0e2403581e312010bfe17f8c6a929b173402a84dd129a155c11281de986313746184c7d930e0ac42c7860b18de05e4632c0c1024d2ba6384865109ba2d7457482b102f230c63058225024d2ba6384865111d2009c5a885cd00aa0efc35286a3038e30c43268b2b0986131c5b089d10362294c6328ae908053196474894d864a137404b894d01720662618c7090ca2009c2e68c0b1bb6167c6188de903a60f1c63b4c318aea167c2e487d30fa240c48488c30988f0efc1474c0b9afa23a435286a3065a0cc40e385890ada16d42d882e31a6637e41648b3a95d3162402d47098ca232e46058ae90e122d740138b510d421a54663864d16561a6c261830f162a3322574ccb909ba13ac235848d0d222ba465e4c0b883a107c66081d3188d2ba62cf8ae9078e311a574c575004e074c660841d15d2127a384c65119721c246568325065a302c3478691199232f418d8c4703a60fc4655838b0c820dfc5a64c0b99720efc01386a50d460c9419881c7198e0af459e81e1003a012c028856d1816100c62388d50b5e3312384c32509ba0cc4275858f0b261c246608cc7091a10745ae864d165531862cf800d05fd2c560a78b14969f424435286a311ca15b42df87291a3500068f2800123292cf65a9864d16512c5658a8b4e966f)) (q (ReplayFast.packedGroup 6 0x1c0378daf083a00fc01c80270af20ebc3c090070b120e5435286a3038e180c73b801d0ada16c42da81751b72347c6db90db056635aa01fc0070ca2000401381c7007e162465d8d8700de36bc20e828f014f1a9435185af0ada029c4b4406f800232ec6c38589000e194401386a50d461a840e381d300aa063463186311b66107c6de80a70ada16c42e981411b7100fe0038001004e01bc6c38c271b5600fc6d7841d02063a14631410381d6001c0008d871b5600fc6d780271a8e040c631811d1a3e0c2c0728c8a823b047414741038aea1f8439081031b660404645403f8002361c2ba80070ca2009c0e9822718c6082c01f841f04ae1e1481887150fa6300c6458103020245a46d9410398920f1a037c00700de07dc0818c331842074c1158c050b360f1a115c39f000e1a9435181c703a6163c2b685990b720f1c6394213873e1a9435181c71b2a36642c785b90ad907de037839f000e194435283350d460cb40e38dd31b22074c2c7804318d610cc2b68d4f083e349c2dc8dd704ca07a61238b1a80df01bc081c027020504963ea90b10249076675381c584b229f20e1c17b0141040e1fb876c80df040c2f280070ca2009c6178c37184210740378c9b093d01be61785a10b3a304c61f80851d4e01bc5b14103800e009c0818c2f1842166c0e18c1703b230140e2825683b318140738a7c8387001c0818c21083a18142f2865104da18ec5b14103800e18142f28651004e040c0e1826d0c760bfc13685710c0a0cd419681d901ca09a46438a49187a346a0ecc26d0bca0cd4192823b18ba10841098b888387001c3028651004e07642a881c307ee01e427783d701d20ee20e2d0310389070e30285e51a8618ec20e81c283b3040c02580070c0a17941cf8651004e1a9435181c70ada077c0ec822b1a8618ec20e83cb17d9076602581df041615c4003802703b2317421082eb0d9217b20ecc04b03be082c2cd8571000e009c20e85ed0f9e07163e9849e820717940038d91083a07146a7807900960e7c19a833109d6071c1fb8103005e03ac20841c58c0a1944013826d0c76070e1fb8bec82eb16642d785b10b6a36cc6dc8d1f0bbe190c0e087ca817f018c05f413f8562182a033c241048e2924609406180c63a5a028c06119cd001e00080270d4a0cd427786a3066e139419684dd0d42071c3288da71b1a0e7c65d8dc100a2001c6e2858f0bf2010c2f884330c8e352c2cc85b91a4609946e68dc9048e45ac5918b190fa20f3c8038b1d0cba07a2003c051038e00046d38cbb1b82001c0ec820b1b1a15d401385cf0fa61f4481888a918ce08ac6a580670b42348c73f8a4880cf372c6c69031027e32e46e085751152319c6b781751ade37046e58d8d0aea0e546e6864300ce470c69181c10fea1f2c2f3902880cf0e7c196833105c60b9404280fd1c3d001e0008da7197637040ec8dcb00a2082c6c685751802009c0fb8d232386021489f82c505ae337c6e686430b3a001c6e48101191e019c2e287d10fb245ec88e8663091e43041fb8c111855001e2ce86430aea0e542ef82eb21fe1f4c3e886b90d6e1f3c818917d22f617b40e18007038a198c20c84230d5209848f241f78002369c65d8dc103b2372c0288d8d0aea0e5401381c10b4208b46e485df05d61f4c8be86430d4e07da116ccbb1b8215d401380d70fa640c44548c670456352c61e8c9083b300046d38cbb1b820e7c6c680270d4a13bc351833709ca13740e385930866191c2b685990d2a37346918575065a0cc46b782e30592320c59c83f7185501466c680011b4e32ec6e085750ca2009c0e3805118ce089c6e288a920621f4c0ec8dcb0b2610cc1c98d2283b336342ba839503b1089e352899c83ef37343428dce80a300046d38cbb1b8201440ef85931b96074c6e28d8d0aea0e54328802703b31a9c6e781d90d0637320ecc2d90c8616743e881d9161e23442f387ca83b317a42f588e70f9505d66a583250d42128434187bd02e9066e071844a831b1a94612411d89de13940fb40a78bb2256202ac6a50f91010e352858f045a1802000c651004e000408e8cb10b9a010c6c8859f1886015462e81d31b2a17243e887d5212242c40538d43024a261c15885510c16082c13882410e5246548398d1a824b350c192832d1862359a053c00100aa31740e9837f1b290156000811d196217346ce80551b1a19441df81251a86029c6ca842116c61a9c6d1862f051d049605780430002047465885cd00aa009c13683d50562049410582131e9e3652092cd671b3a36442cf849d228d04760008651077e009c352832509ba071c082811d1b2a074c2c786010bf231740cd820b045a350c0928d91051e189c6d181d90d42063452e41d98d9e39ec13a411d820a00046c68651004e1a9435186a1038e17940218d910b3e15c42e487d1023a23945a88b590bd610845868c5d045618ec0ec8b4f2192367c1138d1a83b3009c26e84eb0b2607642468b3d1b39047600080431b2215c42cf80270b921f448038105077e1a8c3508403023a15442c984251b3e0bec68d8775096a3dea17dcd9d1b2215c42e487d720ae04148db8ca10cbe32bc66b82c5054a056417d44258002010c6c885710b3e009c2e487d10ca20efc27784e50d42089c6238d1b03ef0404225411d80860efc201804b000236442b8859f004e) (ReplayFast.packedGroup 6 0x165484c8007800e00042ca800d0086261c028803b00aa32ec60a824f1ba501560008c530b32009c6d78dab196a093c2d785b5006a351c6d980a71a3d00ee02880010b2a010c4c38163056600340038c530b3207bc105839d004e1a94351803b1b5e36dc65a824f0ae600d46a3805f0b8e347c3ea87d9219242c488e8db304e223fc16882411916336c16a8f5a8077071c0008595086601440218c9f0002314c0b18051038e165421984e5073a137435284ef066e191c02182b3000e166401380630076023488e87d919310146000800d000e07bc1058c53004e30cc613824f197616e460b8c2f186e019c73e4043801a00046298595073a1a94277833709ca0cb426e8331038e01440218c27183610cc32385b918260b8c61f82c90b79010e028800d000207bc1058c530b2a0e7401386a50d46010c2da85c1219236ac6a38d6b1b66127483b404380a2003400081ef0416314c0218c151b56351c68f85af00c61d7c6d9404380a20034003800118a61664013805503a6010c6318d471ad6347c019806100c620141238db90b6e36ca021c5c30002314c2cc81ef041616541ce80270d4a13bc19b84e509ba071c32385b90086016c69f8d7b014e345a02dc05b1a2a34bc2e78e7d0fb2092c88e8c81012202c40a98165199e329c2518bfa80b7018c4028d5d0ebe37d202ac00103de082c6298daf1aa634ac2dc80630ebe3792028c00d000e000406e824f07de36ba006c00100a20efc3528001073a1a8c2ca806b000e0004629805500b600346a98d4f03a616bc62a88d51aad0036013800118a6015402d80070b3200342d785b71ba6074c02190a6801b029400380010b2a07bc01386a50d46071c3cf8de51bae003404c85f716b1016e1df805b185d01560138055016a305c609879f186d02d6003802700ca0294169808d006602d40e9894d1aa502d662a879f18e502960038d2b1a5e074c46a8c5080ab170c003800118a6009c2db805500ca029469581d3008608a2052c00100ca314c2db80070076019401380a50dd500ee2e180010b2a009c01a804303a600ec6608805130e35da052c02721a9010e0008595004e00cc6428987008501560008c530b6e058c0138c13187e01c44028c1b056630ec57682d8800f000462985990b2a009c27784e5038e1794003805500de02946178571016a309c22485bb14d2304a05acc17066a0cb421985b9182618ec61b82651919029600081ef0bca0cd41928055047602d427784e5014902d600081ef07e6031404c406f800200fc6294055800201465d28273097a0372021cc6b18a231e45308c58807f32ec02d4007800200fc0038ba5097a09ca003c0070002314c2cc80270ae217243ec911d00a201545b781ef0bca0cd4192823b012203040a98874800f00040288c53008616dc2dd803f07de0fec00380270d4236ac6938ddf16e62db432e915080ab130c01f40518002010c2ca839d0d46071c1e24043800200fc1f7828e807f000427785e5013207bc26e803e800f179400081ef09de1374003803f818a10ea003c099095a09ca000c06f00aa292404281d9038e01bc02a84330ade010c65d803f000e009c0008d910072107437d83ae8003010c01f8007004e014402181c700de0154219856f197600fc3288001004e02d416f81250b9102d6003803f1a86010c0e3806f00aa10cc2b78a490482470c013913f05ae367c2ce8e7d1966082c09f4055808601bc65d803f000e009c02a80b50ae202fc6a18d1b187a018c64387fb088e366205fc0070086009c01f806f197602d465290310fa6313a02ac04300de32ec01f8007004e015405acd911a4e00e42bc841d00c6332a02ac043007e001c01386a50d4215c402a8d1b0b42018c1c980bf0fa2090480391a1016a108462e83f101ce15442c98c871b3a0ad46cc86230c5e1a9c6d140b5858a01bc32880270d422d445b284a11b3e197425a8b5e80ab009c01f8043000e01460c88ca4808701bc65d839f007e009c35286a3038e010c6ca8dd3007201446f285b90ada164c6f480551a56168403180b480bf16843f740558086071c35186a500de0e7c0288de50b7215b42c98de9007e365401c8cbb1ba6009c0808c9700be023488e87d905b200ec34584a680a3010c0378335065a18140288d2b14923b54021806f00a234ac524860503890146021800700a2365420f8c6f00de32ec6e98575007e00e401380631d4a1fec64b80e71aa5010e028806f19760e7c01f80070ca2009c35181c703a6163c0218055044e17c421985b90206107c6358c7318aa31442ba820e8207071c037858f086619440218cbb007e009c6c882131a8610c468d405180de194419a832d038e01446ca82130b1e010c30284331a8609940f48d1a80a301bc65d839f007e194401386a3038e00e40288dd30b1e010c02a82270be210cc6a785990b72349c6eb80a7848e0182028c03f007201bc00380270aea42243c490310e1a1f4c0289169045501462ba802700a2035c695405180de00fc01381c70866164c6f482d900761a2c65080511aed01be01f8087000e194400080271b0e01bc20180a71b5e074c7358c62814f00046c3806f000e00fc04384030ca2009c20e8b5080df00fc0008d870072001c3288027038e16240378daf0af210741d787850fbe040c10585ed014e36ca081c0011b0e))) (q (q (ReplayFast.packedGroup 6 0xfc371804083a72fbc02dc03f00b613ec0e981dd0d963cca0e9c03f0c2e005401e85190c0a04960928f5717761af2069c0d312790056449801508aa1db40e9803d0c0a3d5c0d5881b1016083c25f8bef10d207da107c1d3007a18147ab881f0e6a206c40581ab002a11543b6803f041e23845f7884d050a3b2c11888331076030432480f31082034419984b510a1083e00a820b88aa077e263876c802b074c01e8015007e181445a82271eae069c0d5881b10f621244058351032e257c118892900b31b8c02c41d38d9a00f601e803e80b30c34792403d80b623ea00ac03f00b6005436688fa802b0164209803f073e0e841ce8015041e144c49984370c4e3f347ee8fe70476167c13481d30009005601f805b00b209840ef8265034e009400e839d062e10e400a862b04160f6410980a1119e146401e420b84c206c447284c71059005601f805903be0e7421c84130aae0e7c7e68fef1fba15e400a862d1fce08ec2cf874f008a0fc4002401580b20e7c7ee826103be0e747e68439062e099400a83d907be39240d9803f00b6009400e80a10fc612dc111803c802b01647cd803f0366077c3208fef062e137c26e81b108260e747e6820b000a084400a420b873e3f74012801d04aa3e4c03885ad219e1e3c3ca90b10e1a09d4048820b081a39220efc413007e155c1cf801d073a17dc31386251f9a3f747f3823b0b3e09a40ef800484d315d4022874e84cb0164209803f073e0e7423582650c4e18947e68fdd1fce08ec2ba859f221e0eaa132c3a1073a1bf2130c4fb007e016c446851900b209842f285f710d60d243ee86ae84c30e841ce8261086901661d0839d00b210d44998261887200fc297839f07761c6405f80e70fe100f601f805b034e233c05784f50a5e18141cf801d04c20eec38c88b9113a03941a5836b0d7a206c396818f06860414451803d02f509860138ed11172228c3df834280b314cc02c803f0bee179402d860503b22234435886509f60d2412fc7a31ead077636686d312a9016601f86290c4e062c29787190fc602fa01fc03f03ba016426288891192068c42c425989f614d43e2880b044e22c47b681ad1211093e1d3824b89861db209fc4c5023b047409f886484830d3c3ae41dd91e600a401f419b8bf610d201fc03f0abe15943118557073e0e841ce80e3077610dc0ee8434807f157c2b28623073e0e8401f85250335029e0008236807f00fc479855f0aca188c07180a704820dc413c90390eda2fbc04fc09f01e90906479876d098e2382053c5650abe188c01f88f30dd21a6c1b882790eda04ac052c4c717dd00fe05288f3045a029c11d86e904260f641cf8025003a0e74341869b007e3eec7e580a1223612dc1208ef4807f084c1ec85650abe188c125839f1f5a155c012801d0142446c8ed80e31da212dc7818ebb1d1e0784007819d007d092e10983d9004a00741ee8fe50142446c25b8f11048312444bf423b873e0e747e68fdd07ba3f9a116c45512d108264fb8c4482570d441c4402982562384095802d0db20dcc3bf86a10aca15a4014903d17de06141a89039071a09fc1878209052d04ae02d812b032223240d68950845713e428d81ad0a6a3db44a287c51212202c0b682311245089e4a081ad116906461b98226825704ac26086a10a5e009c1b986d906260e34191851523a1054646481a7111104ae02d84c7098214bc2b2855f0aae00b4012801d0ad20e740c8802706e61b643f183131ebe04ac2ed827f0ca61a7c2fd866f18120542109c39f073a084c50d83dd04530f9471742278db21d6a109c39f073a3eec0308fd6841f0e841ce8625126507de765883283df1b4c2bf41e98c9a3b0a02dc39f074214b402d41d987420e7428980c3086d06fe14287b2837310b409841918aca155c1d0839d0a26030c21e82250bf505061a68140831b144c7b0417b869a0c347af8391064e09fc35f4175867e2b420b1c345203608c20a0c28d06020af209fc11d115a06bc4144125a0fa14d208ec11d108a068c43c411d835206944124103911a21944408f3f10e501660c2850d00b103764b485eb1231035e14287f081a725041d38944817f2fbc42a40b58b3631d2058c34f1ca502962b2855f0aae15a40528488814f0f642ab855f0bb50296366898c80df142c18b406b8a4a034a033c52509e501861f586aa80bf14e429b901880b7184c22440598d42149c80c4055834e269a028c10d02122952021cb2d149a042c4e4404186a209ea01fc2a1152100ee0208362806b07e46ac4027837e06e2006c31d0325001e2f087b50bf1000603780071b82001c0008dcb0ae6009a000c00d000e0004192832d0d42120412f82730d1e130c5d282c0804f0034003800118a616640b18595004e0c94198864b057a290c2418da7213230ac03290ea801b001c0008c530b32058c01382b3001a372c2b985c5000e00040b182b31b960034629803b0b7e37342b986430b82369c2ca898719720a6401387d30fb2438488e864f08d6426461580350ba900360008c53007616d4006403b800e0004629803b007e370201dc68b000e00046e681630566372c3218d230532009c2b980d70fa61f44870864f08d6097c1f78aeb1b4d00366e080078002058c0f78059064a0cc4003800d07fa44cc241809901ba0af40bd80a100e60314079400d8002) (ReplayFast.packedGroup 6 0x344401e8c41006e0cb41988043058a01440408d3b05c2020c042cdbd0eea1d2c3a38f311bf619ec06587451bc1020602180011a2200f462080370d4a1a8c04281f11b7a03ec03a841b1bc101d66c080011a2200f419283310b0a161c4c18dfb18e20a8c5944051865a0cc4171808105c9010e6c0803d188213942758043010a02046de8ced02be01446fe84a9166d01460428dbd18820004688868701b63782021c0431bfa014402ec4a11b79014669d85ad008637f46c080011a2200f462080370d461a8433e8dfb1e621cf480382330f8233b403d84a5193a19dc12885b71bed010e69d805d1b020004688803d188200dc16480930e961d1c7988dfb00a2020c6de804322a101466c080011a2200f462080371a7601740498751223a33b40af808880874524638403d9b020cd41968331007a358c021807300ee01d464e82631a7633b417082450d61010e6c0804300a2000468882a30d2237ea028c04300020c9426e833109d61a446fd82bb23b61fac6648da3091a46e2021c015000234446c0803d0d460c9435083311bc2010c1e18dbd0196014433e832f0576373c6d183e1015201345da89251a761bc432086770cce407a065c0011a220a8c33e8dfa80a300546f08043078636f40008d11007a0c94198867d065e0aec6e78da307c201345da89250c82062480f40439bc200046888d81007a0c94196838b066237f434f91331b46010c02882e501960cbc6de80d38b822eda065c1710002344414c82a11992012424290e880a344cc6d1859d000234446b183350d460c940658cc9009205dc24280510532194c094858b01fa37c411b8ced04220b2c5bd82f513b901460008d11008a15dc02881d4819700046888577210e01463a38bd0808737f40008d111b020c9419683311a760b8c16491db19920ae41508b24807b36040008d11065a0cc402180511bc215dc01e8dfd0b3a172c3e987d10e8e401c8438cc9233634ec1718a77225236f462b8cec807b00546e786a50d46032c69d81c901d6464c2df856d18f600f46fb858d0b360f1c6d140cb800234442bb85a10b961f4c3e88747200e421c7328cc919da03f403a82af02d20ec46de40a9800234442bb86a30d420f0c6de8071019637dc2db81ed01520b143e68cec80a3010c0288d3b1b02017c035c6871bf9017e19683310caa29ba028c0eb03ce00f2021cdcf1b0213bc19684dd0662010c0288da307b636f43b583c3027633b41728dfd1be210d4165841d167501466e780431b0200046888325065a0cc43b7913322fe1a1c15c8c1919da0b946fe82cb1649010e6f083e107ce36f46d183c322661a7a01ecdf11b9e0004688833509de0c9426e843b18f608f42108217170900c621d8143209100b600a80bd1ffd00a60288042804f26ac4e681a51321009600c910a803b23f4579803114fd005603588f3004a06b400a88bd096e007200ac02511e606b4013802d117200740ec8957002a145c01488cf0da200f429a82590f8a05b44058231114500f600a8027003a07641058226804b00742638015127a009400e84c5098223cc01388ad03b2250422a822a804f005400e84c5004d00b6260801c804b007400a802512aa00a401e4025802a1acc00e84c503ba23ca00ec01d11e60054470401d802a047400a805f108a04c42598949115a04d40168025029212e41ec85650aae00741ce850d136e1ff448480c31282034c30085eb1df1017e09884b9002a15942ab802d003a0e7408e81850a1a26dc3fe80c30c02066c0e981a9117222d402f889883a70e74424884d1066017e1d385eb1b2a017c7e9419b802a04742868f6682a3149c2ee4131802a092c47088f2817f1374272853a802b005403588f3033602fc0a8401580d623cc5f7801504fe02fc2b2855701823b4c61a85f90262261c11c419b817e00542b2855701823b4c2fc801504fe155c00e813104720c340f0410386de040a05fc0bf1006005205fc01505021b8c00a834f00d6155c00e8391071e0c3c19481e1017e04fe0608234824b1b34765410386023cb206ec0e304cd016e2ec863e802b037400a85650aae0e841ce805b0335037606e806b11e6035c5f740dd83b20052052c3510f2100562b285570c0201ac47980a501ba049400a8102824b08b44ad40dd814a00542af855701ba2c142ed81038dc6040a06ec5650aae180406e80a51fc60e7c7ec839d1f8e0f7447240dd8bca005409280dd0dc618f2092c28501b9029600a839f073a1ddc22680a5205a039420181250bb22322092c39f073a00542268777014a40b407284030bb201ac47981ab098e2162052c06b014a23ca035c01500d5029e19a80a682070a1431e405b802a0e841cf82fc807f0f841f68e2c802b0054479805b0a1a040c01f86e10a75040e00a852511e501be27f8461021a208202dc01511e6016c285803f00de189c881405b820600fc00a88f300b61b9c302813f050230b419c836f024a034447d88dd11263cfc0d184c50966214209fc05b0aca155c300803f002a04fc4794103820600fc00a88f300b604fe373813f050a190209fc62d0d3a3e02081c03f002a23cc02d86e70c0a15942ab86290c020904616836f024a03442598102824b0e7c1d090be80b7005409f88f2807b13144794015807a1b3400a805b11c1005627d8015007a1464302812503a6)) (q (ReplayFast.packedGroup 6 0x6c47740fd81fa219a078c12301e20e3c091c6e311e903c63f1834d00360d4447780f1105503f647781a7111d03c60d888668037156400d802b0ad6131425c8653025203f426191b31056048c07888d8824712e447540f1821a048c47180f107d207a2078c5610046071c25983d701e1048e3268eb6823b142c88140fd8036008c26180a081f72454765896481e338247038e0307ba383434e86911c0a0a8c70840db81b603c475d83e91d5d03c61ef83e31d61036e7048e0707b6382a069c529079243ea065c4ff0e1d03261379094815713f41d3842a809f149c36f83730a9d0056055804f002902de5b780ad8da62d32053c34d1ea5024e3378186810b0ecc064843680ef118428b849480eb142c29d40738a5a103c30c844e802b005416d406d802a0812035c0150399018e00a84ec80bf005430d405d802a0f12022c01501e1010e00a85f0807b005415b403b802a0eb2017c015005d00de01e8043006e01143b68001064a0cb43508331007601741578bb709460b8c2a88c57019607ec15c868f00c62c9402f8b35165e0fb432e8dcc80bb1a3c01d832d06620b84250805d1a2e34dc6918ccf07da0b2c609807900d5017601d832d06620b84250805d019601e40358c6d15c635fa035c00106620c9415d832d05c22c948ed806280bb0004198832505760cb417084a100d601746368b2500c6120c37b8107024d01760008331064a0aec6bf8ceb00ba036a035c00106620c9415d805102fa120c37b81fb0aa22ea4083885a80bb00046bf8d0d054637e2028c07909822ea42a890968077170c000832d0662017434680a7009a44cc34182e300a2446c035815302ee01b41f08d6b1b7232d46db8cfb18da00ea035c6830d1a170c053913300020cc419282bb0d1a170c053804d09ba028407580210332048c036806307c22c946368db880a31a342e180a72266013402e8335064a0cb41c4807500a201dc050807300d6098c12282ad162e06a44e3407780020cc419282bb09ba13140bb900100c607e4598407181ce0662022c76d012601dc0428043006e01142e1832d0662029c8bf80708127010c01b80450d190216021804509de1394042825b03c902160218037008a0214346876c811f1184044c4ff104102161968043064a0e240008331007a00dc2e186a50d461a8404280150d1e1a0c86485bb0cbe0b940b8917f2236165c012862709661ba2042c043008a0a3a040c04d076d01c617c82e503e501b66e58d6f19be097465c405f987e306c196833100be304a01bc0370d2e00f2031c00100c633d468582a51945018e85082a3054e32b201bc043007a00dc0008d031ae6353c192832d06620e241be868f0576376c1518b2680bf0b8c05b4045865a0cc40f584a3100d00de0008d03008635cc01e8045185e00dc0368d2700c6017c04280811bbe024c038874a8103349c0008d03006e35cc1578ce302be0b1c33c83631bb5017e01e8043008a01b46938d73065a0cc402f8ddf01020abc67182e1231502060218d73007a01140368d270002340c6178063006e47346d5406d8eda01b41968331100e0212036c0d30002340c61780371ae636ac032808500da054c047870500e31d1c798868f1bb501b60428c2f00da00041928331010201c421f82bb00ae120c09440718002340c6b9832506620ae403840818002340c6b983250b5603f4038c9f3197901b6104876c808b010c056804500da464c3f68081009a029c3b6406d8002340c6b98d2722320064024804d197a36440b9873d200e01b40a684a51bbe024c0388c571b5501b6693832d06620b141718775055e36aa022c0ad0002340c0218d73007a0c941988ce301120a6415d82b9087e01246c887ed0b020114693806d03aa1cf480380930cf2377a044cce3015a000468180431ae613bc19684dd0662022415182a11bb632f421f80491b221fb41708d27058e03a40758dc1192631ac21b819d083e2b4a044c0ad008603ec8c9808881f7338c6b9832d06620b8469380db858e05744f740ad82e200f406d862f0159036e02184e50002340c6b984ef064a0cc40bb82b9197a0a840bf8ce31ae60cb419883c31bbe0b941658ba68197032c1f683e71841032e64a8c2a815b03a453e40a98dea1df2053cc6901590226040828e810b1a345364081838a292203acd4f1a960f846a3406b991e0f84645405d9a4e347c1f08d2280a3000419a8325046a1ffc05340438d3600f6021876d007a36f41f08dce807b00f4028869d1bc10146028803d0eda373c1f68c4100f201340e1404380863782028c76d1b46010c6f083e71b9d010e34e803d9b0200f4620805100d63784021805d000234442bb803707ca43dc3e987470109010e0008d1100d637842bb80510086360401e8c411bfa167404080751b7a0f9406d90f702a6057c0b287d119da332484880fd08fa0852040c06b1bfa1a7c6f08d810002344401e8c411a76436c02f874b07d61d1c6d19087087e332203ac051238501ae0358051008636040008d11007a310401b86911bf63cc439e900721b6419c69d405180a201d46de81eb0b820cb41988bb70ce901d600a805103921a9435180811bc216d403a856c810b032c0ea40818002344401e8c411b02059c06d4051858a36040008d11007a310401b832d066234ec17182e1055e0212021cd810002) (ReplayFast.packedGroup 6 0x250c0ea8920841313fc10441dd809e147c45f41d5872a0e6c1cc84ff0c9a0752065c04f0196214c41184fb009e214c1cb839b03ba124c3d885170732086a0eec1dd107e013c429851707360e5c1118495027a209a0eec1dd10be013c4298827035a210c1a887c684470e6c1cc87b104371c3c0c1882683bb197441f804f10a60774109c843035a209a0eec3510ec61b8c42b40cb819604d443181dd019604d40f6813506a204dc45387630dc6231a0f6c1b51155032e06581dd042607b41cb839b0a2e12543d88799036a0e541cc88b71156144427d8ed310d240b44598897015e08562f5842a8427218c0f6c517030613ec0f441dd809e220c45f81830352147c09a894b06a2013c083821512c5050628189628197013c06588bf028211ac247804f072a0e5c0f682131b0613241fb81dd1839084e235848f009e13240a081ed072e084c0eec4f7072a0e6c1cb815b02c2077403b421387de0ff4611421180f229ec84b420f80f243020f6c4f70a3a0e541cd821b03d21e9c0f641fb89ee0e541cd8c35020a1b3423987a90a690506065804f117e23340da8141115507b60aa8472838f0a1481c41418de6231a027c1c70dca013c27a9102809f071c37291030282084428681fb041e013c46680cb03d9013e0e3804f0de61954463851f039508460e384b313021bcc4be41418a1a07ec2598213041e12cc1ca839b073213543d584730422050443f8863098a04d44114141841e0e6c1ca839909aa1eac238864b08e604140e3810b021e088c0e5865d098a20e40a0883e844712cc262884e8423083c259820d10fe1314085884e838f071c10884c51085086e1cd83990a3a1dca10bc4ff08e508460e388ab041e12cc0e380cb128d072e1cd83970395083e0e3820f0422085c25c887c842f1b9476e42158a0607a2109c51d0a4222ea108c4c50972212c0d188b6841f12e44a1420d8a3a07a2102c95d03ea211a0fdc1810306218a0f4c39b072e07a20fbc6cb0239071e26281c703ee07ec10241c790ae071c423850b1ce107de0e3839b03160834423818d020e04141aa88390972212c04486cf03ee215a106c4b9038e08340d488b2841b143426180c3031a083437084e300e908261ca839b046207be326909c838f07bc0e388cd035207b20e3c4c5038e08220e5c1cb0a89071e0e384c510ae08360d488c683ef217c0e3882283df12e426281ef03ee08260fd8827040b06bc43141fb834a06a441141f789fa0e6c1cc81f70f4e07ec0c185210ee507ee76388c683ef143427e8395073611cc08283c120020d5c0fb8827021a22820fbc39b0732060c29081a90ee620c440486cf1d9507be0f788b683e70edc1da801714f507c673c847283df06a4262884a83db131442f41e983961ec424a41e79d9617ac0f2c8110f3610aa0eec7b10e1611ca0e9c6e71859032e28f818307360e6406587b103a507661cd83990a061dcc4048ecb122d07563a984d483a70e6c1cb81350929072e1cc839b0e1d01fe03f8818838f14348ec413b8dae0542048c5252021006e1f68090802b006c00a402d803600b207ec01b0f2501b600d806c80c7006c031405f8036017a02ec01b00b9011600d80448087006c021407d8036115a01ec01b007900ee00d803a805f006c017402393fe277413789e8803703f401188df111e06a400d882a804703f409d8023069e072c0e3813f00fa316c37387e3105503f609d81d301fa008c060813b0396071c8de802282470d54083401b80363d8c09141d391be223c0d688ee839b030c306413b91ea0a140e681d3111e04ec0d68edd11dd074e0e6888f035a1b8447741cd850a237a0e4c3491d9617ac3b241c58c0a27820e1c6130af5066e27d87dd046106267d38fb707ce3ed2013c027030f061c51981af1525061e0d181a9149d05fe26d9102810b144c042406187ce01820bbc2f10f4905ce200919a81271b5c04941698682086a0b2c217041901b602e806c823f048408f400180020aaa0a6c3730db209aa0a3c35f121904fe1ab813e80fb159c2ac81cb038e08d403e89b482870a2c1c3413b90c2048c46f41318d9a0742091c4c510ce06bc41540fb85160aa2078c4fb03dd00ae28c86bc8047008c18781230721008e46980f106e623e4078837111ae00ac447802311b100ae078836f11b5008e0118183068a03c41ac828b03fa1d9c40a813109f61b343564023826203c41b980fb0276008c3f181ab10b9008e09d80fb026203c401187e306e206ac41a402382621b3409d851b01f613ec078836f06b2008c01581430d763d5c0a687e3028e05940d5883c82cb0d140e4828b02ca3e3c1668ee682cb060c0e481c7048e090c79b8ee50ece04cc40a882f04221aba0a6c13b01f605340984143827603ec0988143029b1f8c0d588368287206c40580f106de050c48181250fc624d441e8ed3036221ba0a1c81b030603c41ac828b0dea1f8c0d5882e827703ec09884fb01e20dc41b7837306b207240e38895113e232c452889b06921464366828b03fa231409d88090d5e17940a186bd10361bd468782111abd050e302863c8277205c37c86bd1abe091c69c40fb8dc6231437189150dc624c437180f106e619344c589730dc603c41b7893b030603c437186cb06e22474145834906b20cb419581fd0dea1be440d880903a203ec06c897a8263)))) (q (q (q (ReplayFast.packedGroup 6 0x9045288ae7095e2b940f18adf1eda07945548ac7048f0d5c0608283032603cc06f80e100c5090e4e681ab048607b2122c405089d090e0d582419ede2b9211ec0e11ee508ee0d58adc846b091c7c94001800208d211bca2503562bda119c3c9077508b63668b7281471544051422b8d3208e2114c6cd1541089e344864084471b344ed421b89de19a401b421797862f041d38bbe842b14ac7b240438c7e18f42e8804284270d841ad8ad8841b13842544209943601841148fba840b11942f141fb888a12a20fac4f709f22bba0f8c64d15dd07b63668ae683d311545ff41e78c2a11b20f2c519033507663668a3081f70bc407d41d583aa1f4208bc02107ad031e08b80c718690026004917c83ab00243e541bd80fe18fa0cac47b185105ee1268cff209505a6377910282a314fc37b8f788283202c3389093099e05a2097c6cd17f901b636a806c82370dcc36c8f3482230d443c641038cd60542069c5d9103101b639586130cca0514021806d0bae18e2065c6d7207902f637187bc802700b438e40098012004c0d38890810b02bc2f290b880b30c24509404f8a260614204852901a6021427980df01c2119c0174013809e23c2004c0bd019604bc00480130206046c02c8111101a20c2088c11b031a016442384fb0a320e6c1cc812510121dcc0c1811080b3063427d86cd0a320e6c1cc8111030606b43b9880900b20cec1ab83510d5e241c2f5893e80b31b3408884fb07320e6c28c81830e1e206c7ab86050ee61f0c29a88090f2e06b40c690010326065c26d80af018205ec0a0895d0412249c02c89668283049422a8669121504460c684fb0d9a05040c980af018204440f34141831a0d441aa81951142082445b411b8a32046c08281bd028212c410941bd8446060c25b88268283250c0d688b68237041427d851907360e64769811103061dcc1118809040a049408d884b01ae25d208dc4b110d220c2081c013020606ac088c4fb072a0e647698111023630d2088ced309f60e541cc8111023702bc06088b3112e17ac0f2812482233b4c459902d0a2204143668519072e22dc0fd8217044611543d583190eda203c1e4861d18bd040e0d581ec80271b34009892d041225bc45d81ad0356251c0fa884e80271464366801312c213ec1cd83991176060c0d58773109e20240b681251221004e009884f1da606d44a340139cb224b410484c112dd002609780cb009e07c442980091296013c367820d12c60504009810304361f6c4b84103809e02bc060821503b1004e0278119023607a2004c04f019604bc0f88853002600241bd81f5117e25c40c18521037a3b4c39b81030e46075408841f1809e089c4a581f1122622fc027839507360e640c185211da6258c0a085eb0ee61e5c21580af205a30d42888105020507c602782271296033445f81830a4221a40608ed70207013c1ca839b073225c408181f0844f013c0d488be84470e6c1cc84ff1cf2085e1ca839b042d08562f58912832b144427d8869032a02bc0f341dd86e61b740e3412f819602f4027812f03ba08544bc814d1295085610a89470322213c0d588ba842b05347b7894e83bb013c0ee89791ede2612106c04f02d639640f4c971041224ba0eec1ad11763dbc463412f817a032c4c0812f12da013c4c484fb072a0e6c1cc81dd12a623340c1851b0f6e13543cd87ab03d240b461a8511020a11cc4bb41e9809e262427d8395073202bc060842b0bd6246a0eec04f131212dc0da885e83973b2c137861e825f013c4c480cb1da6254c0d688cc8197013c44180cb10ee218c0d5882301ae221a065c863009e06b444140bd817a218c05e821510ee077402788830a2e032c0c181e9111608340e58313025e04f432a887106de0b9418f87630dc6221a0f4c0bd042a21dc1b9818303ba013c4418517019607a4097813d10e20c1c0e5865505ca0c7c36c848683d302f40ee804f1106145c0f44215817a013c44181ad017a218a0eec0bd009e13ec44141d9872a0e640f28670817b077406580bd03ea41043ed81d90283013c27d814083b302bc027839507360e640ec8963117e244c0c1851f0bd61dcc3cb842a83b302bc1cd83990a2e08540c181ad0ee61e5c0bd40bd8196077405e81d88207013c081897109fa258a0ecc1d909ea132c26784fb201e088a0ecc1d9009e22fc08c8105044e1b4c36688ab032223320ecc8b7009e076445f421b809e0e541cd8f51032624bc1ab864d122611c484d822e83b3076410a8f51115622843698208842b02bc06081e7872a0e64455889711661b4c0f341d9872a0e6c1cb83991cde30d426b80af0182225c45985eb08561e5c3cd87af1022124c09286550f0e233205ec0cb03ba02f2081c4f709f2257205ec51f0306013c1ca839b0732076480781191ea205b427a80af017a1dcc0e581e90f2e202432a812f027a040c0bd81ad122608544b1417b872a0e644838215127d040e081817b126e141c48241d98a3e060c1ca839b0732088c27d821b0ee607a41a887a7101204f4115847303aa041448f892703261d8c06b80c10d960762115c35112560d1449c8487014a1b2c142827f181a1aba111c04f12e2075449741dd8196013c289816b1da6403c0c68223117e07744b8892f03060752111c105044622ac3698227873622dc04488a08447145c10dc183035a) (ReplayFast.packedGroup 6 0x3b1c4cf405d93ae032c0448283136e1b8426184b903320174367806d046d01764db84b90476130c3b683a70966040c14186e104363e641be8fab00da1a54345869d046e3f5431f865d00ba08a414a8200847726ec0d289a08113275c04480ca846b17ac1228eca820726f40d289a28113149437084c30972440c76e84b309b613d474a823504d6038404482010296040c11b86cf0eda08ec4d689bd04bb19fc765423b834a09a44c989a3110a17ac11d41038206184c1eb877681131db404982370d9e0224182859104d226b412e898e84d31b3c0c181a50a42264c4d189a10bd63b2c23083a7101220447e687730eb2105c7b54089839206944c9826f0112265a0e4c269135902264c989a3134207f40e5846103920a84044426b8dde0eec860801f00f203ba11bc237138509762f58ecb016609162038810848707247aa88088197275c065823d936e009a11bc1a5135108d64d781a5132908064d981a51331032e51189d7040228544f289c1046a27b42868f67138217ac19f85031d9620240c185250196038c25c84b3146228a4516852104be118430282450ee5080611b823d06d6080450a89e5138208d412a833f0bd607f40e481cb0306202440886f905361d644fd848b1ed508f64e08a311d0208d211dc13d1e4d08de1218a14846b28540d289a6825b04b40224229a206136402e421b8bae17d4320404380ba010a0ccc8850d8a1902016c35507820454016819882071b6c3078102842b266c507810f13e108063678a1483f706d411d41e7808206ac54b40df8356010457a81e70d9a06d406f81e7808208da06fc0df0082079c0d581bf15b9079e003804103562bc456e8acb06a20a140bb8c0715a5037e06f804180821b4c067c0cf04e107161a68762819f001c02081c503ce033c1aa86cb0a5e07b60f685d90a62184c395806d064e18e4345867d099907b609084c8819f07140f381dd0082001c067840b029607840d58ac7159e0bc429986cb0e561a2c77640718a620c7439586130a5a11347fe8777008a175c038863e83cf071437981e283c304dc09a8ace838b01040d5822883730efc1dd419b8a5e2c5209fc1ab03d90446140825c808306d402040b18602156a020c007035602c409f8ae10a2e2aa40f1804103f63b2c22a88090eda2b943d7811102421b542fe8adf0e560ddc230865508b62b3a088c4bd022104fe02081ab0de62a7a058c0b1040104465638ae100de2b7a058c041022202c40cd411186e609fc088412b84fe04aa020c1b5008103ee33987c2819f06ac57040bd83562b92020c1ab153e010410040978c2218fa020c1ab000e0a1404b83510dc61ecc05e903906520d6454a813f153606ac55081ab019e3db47658455101201043b640cf954a05dc5534097850a06ac0d880070dc61ecc1c883091482291c51b81771471016e070809680ab0a1402c4041838a016a003c007019e2742003c007019e26aa003c041035a033c50a800706e20104067827903c20152020c1ad019e001c07d86cb042a1b2c0dc80410d9a285a0dcc6cd04d503ee00381e701f5025e04b80f481f703ec0d6851b019e001c10d8a1713be049440488171eae18147b684550372282a10dc0fb000e1b8c10d40fb800e03ec0f18f75044908ce3698a16845717ac558421b84fa14a430b8e950c7e18f420785d70c01081e30b827d01c61c6a067c1b5019e08060d58a9283db1b4c0f641fb9eda2aa20f2c0470141033e003837104f2033c0f0d0390d3604aa0dcc0e308b9033e067819b836206ac52240cf8dc6001c3a1827906e2038c30b820701e603d402380ce81f70dc41008f70800f07940a6800681bf037c4dc81a7133d037e0d881ab147d001e06f8007046d037e06f800713a1037e366800703562bd40f28285000e06c40d58a3f06a212bc57787b3017a2b2c07d8ad2800f001c11a89ed03562b0a003c23504e628c4366836b0a3209cc43a8185046a07944e0800708aa1db406f825510121ccc40b86bd0d76181432a821b03f5037e1e4835104fe089406080f704661ddc61a80970092037c877806303c208aa003c23504e614640038f6d13c9001e11a82730a32079443a88691452001c0cd89fa800f030461a822509b609fc340830f0372045409580070652104411e802e84eb13e43ce8779085109ce11a827183562a7a11ac235138e06ac11a8a8e84a306c40d58a34846b079437182850f6608d443a8185038e0ca41968359027e088c1428391135640d44e28ecb04a2202211ac1e50dc60a140d58875038e0d6425a876d08aa08a455084f90a3214d43e18817046a1af2128c5190e66205c7ab81d70c0a08d432a825103f714a41e4866908ba1ddc0fd426b9352069c4e14269931e26c438f89ba83f713a4068850103f5099622a853484c71b345d1426180ba18f212ec1c706521ecc09fc351018204fc3fb8c3484b70d3c13f8c0684ab3b2c4f242358c0a18fc50c8f9b20ca08d2109ca1d074e28aa0f2c1e504aa06d40d689b88027006400941e588260792108c35f0425046e1f9821080070d3408d40018d8e08041b8827700060d3c000402982a600a212cc5a3233109560f2823b141907960f284b504a311543b6420d8a520832125c41100c5090e13789e48483042c5d541e597660792064c33d0191072e19f81ca83cb27340d58add0486)) (q (ReplayFast.packedGroup 6 0x2fa4404881306ca04f423087330f5e1e740cc8179034201dc24b81e903fe16a42a1416383f2049614c834d061e07340df830f02420d340c182990232049472c8c35015e3b440e9812d02c60da40e88b4100ba2e2c0cc8bf083a302bc5c781fd02f22fd20dfc34d05320c3c0df81cd9ea6008a0dfc0d702d7069c52d405d827a0172095c7c30f8a205c4058ecb15a62bc40e88af681b31b547b240cd8d9a08ca053c30f014d0276342822681131a4415f402382c6036401181bf004602740d380cd1322008c066800303b2048404e836903060c3c0e681e31452145c27d8535069a11840f4876d011209fc09580c100b60ca41258192811309544f28809101e07f41a485eb0ee61eac0448375020a05aa0f1c00303b21f0c3e288171016078c0e8825504b6281a0f1c00313b507367698a22813b03340df89c080470334247852f03c60d540e681ad0406008c36586cd03da285a011c517019a078c297809d09f607340d68a0d0242283c230820303060d541148a17048e277c0fe83491d963db42f58809101e204404488170ee61eac3ac821f044207441ba8023039e0414182855a8453078c247852f06aa1b540f64203835a28520e6c9ab019b21d406680031da6037a0e4c6d31429070e3668a2e837b1b345444163810a06fc0b1808501b22a6c0d581a7037a27540b68a56837b2a6c0d381ab06d2060c1a68a2d061a06f45c68a871cb204647a88bf3015e06620dec6cb1ebe0dcc097419983fa05e676583490bd605aa0b1c4b7010a001c7698874810b03640b1808502f206640d681bd036629040b68f51155e02bc3698234837b01044de419981b2058c0428179035a2bc20bccae117ae033c0c183690622069c53a8355023205b47a88b7f015e07f41a485eb02d608bc3258f770586073c144873a82d7202440886f90eb20a242788220819f033c508408582c6021201ec6d50812070c309852d0e56051407084490cca034c01e863882c7048c0fc414f8da62b920a3c08b15bd036606c812d156a06b45c880d7172504b606c812d02da051c0d38a4a825b04b406b8147034e2994096800301ae098c0a3851b1cb2131c3b68b7711822e7a0a3c12d01ae2b0a096c311025a051c0d681a7173a298c0b68e59096e06f45ba8b97173201145ca4147825a0c4455c8ac5036628d40b68e59096e06f45518abd157e011455b412d862204b40d681a714c60d540b68b9b026317f41938726825b2ae40d986d3146a3d440b68e59201e12dc5518abd157e145c7b6845515862aec30981c908a50496142901d064e0c341a6872681b3036455a81ab13cd036606c81bf13da079c091825081b303344f581ad135d03360f380c98a5e027609189a4811703642568036810b12dc003405d8cba074438882f6808b04948108130801b04b45a5800d008a2ef2006c085001a00d40618513020e063418f831d020a022c177805d0192275c118864d09fe02744078b6b0f56118423b80b7874a4122045c0350116200405b40c98192003205bc00d04da02140b180b68193017401a80c916cd022e006808b019a00d2045c045001a022c14340b796ce05ac12189d6810b011405b40318a2600c2022cb311696011413e800d050609b419f880116222a740c1808500ba275c0a0c0350153030c289816b0ed241240b784c72365021658f81fd029e058c1018b670ef61df428786f90eae202c0a080850bca0a7c0e6849b14b10116598827d163e0a0c5888045153a060c32280a8819305ac4eb40a996960d74177821901520322022c00d0d9601140e68034808b18a42f985ef008a1b0c18e8107006900365b7827d050a0a0c136800d16222cc45b08a9d163e051c0bc83451d96060c0cc400d801a06261428b1482f32c445a58b6103962c7a006c00d025b0a145b7400d96de0034073812d0bae01ce36a8073008a1caa096c6d5001a0a0c13e80af082a09b42f286290a7a2c445988a9d163e051c10c834503063d32006c00d16dd01761148b4a801b017431b800d0bae04b4395405d801a184c36a8638801b062402e85ff0c5200340a9853d062900362ff86290c6a032c02e80350d1605e400686c280bb01740c4c28316dd01760c4805d04872d2c0d48a9c831313042ff86290a7a0bbc0c4858b0ac618020c4c5ff0c66131c4428b3116ce2d5c326818880bf038c02f8266847709fc3c840dd84fa185c06e423784de2c7a114c2f516610866598828b167d084e1b6813d0cba0b3c1b340858e9a021410c4203870a42541b08ba0840314843d0408b8a5a038c100404f87b2022a018c52901860614204804f00610806310919e83a70c0c0de402f81c200ba0e4c0e70ddd06f6146873e833307f4121410384061042065c9d7096601744ec89d703321b9c14283910d2a0c2434584b90f76052c0658a211372287c4fa8a030c9a04f479440cb8dce0a141c8869d0c7e181434a83090d1612e43dd84c30a4a1e2c88180cb09b6112c068810303a6086c1938228820707240de8f3f020506f64ee8a0513de1c7c4cc419980ba27644eb82850dce0e44379878b0972289451789c3135228ac26187bb0612084c0cc89fd024e052c504810f027a3a62081c9e31346289c38f89f880bb01744e640cb8196111c0de40cb8dde083c07a40ab8f6e1e6c05540898c3a105c3b8405d8196275c02e89b9034a) (ReplayFast.packedGroup 6 0x1c0018001036a06b403b89c08003000c43a802b0002001c0208107063a0c847b880bd000e01040838321063a00047b880031429000601580030046001c01e800113e100f60038003008201cc03b818d020a144c0618185007a01b40d5814715c100f60038041016e00f2039c003017a2852001c007000501b6508808b141d01162ef81d4806300c44de402b800e3b4c0204007800e00ac116400780e6011406b80071da60312022c02b00da04bc036802b00e6035c0e180451da606c40de402b818e02b4039802b1da605340368a87036228b2015c073029a01b405680c717e600ac51640c78de601ca056c073029a01b406b8191150e069c57f4073815a066c3698f6f169201b6039806d034e2a7a036c07300da296a039c07300da031606b88748177085412080ab82120434539407383f201b6039806d01563b4c0e481ab029d02ae03680c900e701b41168191015a01b6036807301563b4c09f80cc815701cc0368045044501ce06b819b00db00b4369806d03ba02ec4e6406d8da613ec03984c70a66145c36581dd15b62b74247852d0c2614c403680710e56051418e8aa907ae0ba40cb85eb002e038456f83b701de113c23083a7015e10146c480aa80e7077436585470a6201c418e8197098e1b2c0a2872b0a66123c3b682af05d20f5c00b80e1076e01cc2eb80c51c2e3c441f58ef4818b067409e82171d1902ee01581fa813f09f406e80e30c2e113404f81ea80ef02ec03b8001808206ac0da81b109f600047698123158d000602080030a5e269451b8001004501de03b802d008101de05d8041035606d403b8ed3152501de05d81ab000614bc5ec89a502ee0a1402c8b00800301dc06280008177031c0208ed30175031e00189cd00062ec205dc00310e9010600180c900821bcc06340418006001c02089d50176000c064c04113b102ee05d80c70082000c14286e307221ecc18489c905da40d40a189ca818f000c02080bb035a273205dc003008226aa001c003034e02ec06b8a9e817702ec0d3800281772a4c0d98003800602ec14180c7007700ec45740c78176035c0fc40bb800602ec13f834f14b600ec0608193018e03b4089802f801200ba05dcb4d03f2000c060835703260414820816d035a02ec57e808f096e2bfa05dc1ad159900f627f803c814f21d43f340718daa01c2052c6e3022102160b681d280bb0d3c11d405b8a360802011c299004501160a980de8083054c0f3402b88260102004c0bb0205000e260804501ae00245c5805b001200ac02e8003008a146c7698b890462204c3ce81e9098e2e1a001c0031611017601581a70012297a015c02b00b7035c022402b9562002625b804501ae002428d80a500ba13e47b68b69030602142308b6c8013029402d805d008a06440c584f906f6054c54a80c91d9620245838aff11862bf4561881708c206dc1b586bb0056029c39b86570cb6181c1d4800881930d441898f52814b000c59940859d9620243f280a680bb011406b8045010a3b4c0648bf3000601140678ed309f62fc4022819108c2146c0c180451da601740528b6506da08c40478809020a205c3b98e6f186a00ac20284d701ce152202ec0451da62d0402e8bf4819f3b4c5dc40c9808a02147698af4810b011406b805b82d6000c5668a4515fe2bf4087808e808b011402d8b0a808b0114258805b010a2d1a022c04500b6131c06488c10ed9032628b851b15c102160228ecb10261e74408879b0bd602140ef404580b601145a2405b835a2a3425b805a814f07bc765408588aa13e41d381e909a2109a02dc4c1035a01140538af10416000c02280a703ea0214408879b121e2bc457c805b09a2109c1d381de80b7000c02280a7010a204c3ce8af100b62be2053c0a70a2e082c7b640a7808a2a5a042cecb01e207c4565405b83d2077a022c0a903f100f63268231213611e2016cf6f0079000e27d808500ee000c29780a703ce001c02289ad137a26e44d285170532008c13e8f6d08aa1db4071861700b61bbc01640a7810a01dc0644085810a0d5405380cf062204c2067c003010a3d4472c84c70eda2ac457a80af08aa3b2c2f582751025029e053808503a6396400184c7096e1db454a812b0a6a115454b40a7810a074c72c812100062acc5538aad1556146426384b70eda2abc07d81e8810b07e403bc29900ee029c011407781ae011654f8003853206ac0d68045000601dc01183790bfa285203bc003035a146c03b8123024202145be8bd51d96131c409876d0f3a0992042c31100ee3d44057900f09ae0464001812306aa01140d68183053202140e984b7019e0364096836903322d12067cbe717b6118428d8ecb10122d0439987af066604f406881b90929021600181ad161501de0fc8003800601160d681ab0a36060c14c812502c60d540918121008a008c4ef8a0d142e283c003886d019e2024407846100ba3db43b987ab13fe0dd4146830501c6041422c873901dd01160b18121024a048c0d6807703a612dc0428b7d17aa2f0c0228bde810b058c0928077096e074c1b68f51015e403c26d84d7062204640918355035a060c14c81790342021402e8bc103323a54096408585323a5404241a197ce01745e2417996f601745bf40779ea202bc18881190242048c1aa81ad0a36060c5c18bdd17ca074c25b8ecb178e))) (q (q (ReplayFast.packedGroup 6 0x19043ec83bd223a398c019808c809f131c012c01f1e8200940278f3b000a06b405d8f3d00a23872027c01f1e8206d4002404d83d60b9a016c4b703e5009600f8f41004a387405d8004804b007c7a08005036a06b479d82931e79007e0168f3d003e38742008025000a068479d8143009a12ec2558e6d001d007e002802d1e7a06c41fd8f3b0072019404380f5003e01ac02786ed0e0501ae2d285ad1e8a0404795402d87ea00940168e1d00d600140db8f3b0b0e12cc25c80d3002e46ca035c3f50b661a441c1869702f23d2a016c02509660f32012c6970d0e1a447a58f49000600947a2862502f1009600186b50e56038a00fce1d01ea03dc0b0815b1d420054766401d803a0024142800d162607f437284b9098a09b476e811d2206032c27a802d003e0364084401f80d60034372817f0012130c2598edd023a440c074801f217e039c070826d050a12e4589801d03fa131406584f5005a2d8c04280bd076e00940a480b314b5021606580c101b2049a035c26d00120a1400686e5097212cc589801d03fa3b7408e84c50196440c27a802d098603a40b4877701c207cc06c8198805b2d8c57e8a45019e182409e401f8b72111c1eb801f01dd007614282791641004e25c84c319fd00360068013003a0214076401d81be032c0bd806b0005004e01e8119023e02e406f802d002600341368041003a04bc06e8235015e3d4401a401d869213fc0fe83690306072c84a81750ef6192c37c828902c60c44161801c823f000c13e80f88233002407840df8006046406f8103050a05aa08cc00d1cb203b600182850069037e091800c81730a14001402d80060034016812101bd00b6142802c80d70a14020402d805a01ac092402d805a01ae26089a4805b04ac0d280ec802700b4001800d050a06243658035062200241aa8e59201e04647a884c7023e004c26b86bf01d602e4193806b02fa153c0418687007d00b600182850312000c0168184827b042c09e41898312000a046c3d9011906f61ec85c883770f648f241b987d61db20dbc3e90ed906d61f3876c83670f943b641b187c61db20d6c3e10ed906ae1ef876c834f0f743b641a187b61db205dc3ed0ed902ae055821480d301a405d419d8c4a06ea009c0170025050e2c38142809314347bc80490ff9053625984b7029904fe09f80f0830b0614065414d829a066e0c28102804300fc223863e8033006401080a08333049c08480c081b7111407a4095812a4362060c76d0182206406d40ab82a602aa01fc403007e1db20cbc3a70ed9064e08e80ca8323131406540c18182064475883ed1d6506461f583e91d7d05266ff815b1ca903fe52482e705c6020c07f814883172b840d18a74830b01040bdc1a9007902c61a680b082f33d0c3538f4682ef01a480380ba822b056c707405984f2016437287e880b309e402c80028227076c87e804b01ed019e285840900cd043600482868177169c21740ab817602ac53341098192042408641078a12118a031c3d30419010e10d804280c3018c51f81af15b900fe089820900c200fa060ce071c160f9c7064009820e09fc0bb89a502ee003434083530182064c08a802f001105de083827f047903a607483bb041e1bba062c0c5035e068c572416d82ba059c70d40638352018a004c00901dd018e0d18a7080130d4c00482250326018c03c83ba82d701040d780728227082408983e907b638ea089ce3107c63ef2083c4c5000d03660b581a3020e03642598a86820f041c0b5816d1dba044a0b6c10702da1434001416d8a46000a083c16b035205b45f381a90966041a0b6c6e5000505ae0d481a316c605ac00186e50d9629e40838121011626dc5f181051702118427e8ecb101e1eac23983a709862f4a0b5c1a9034605ac53c8edd020d05ae09a848f0346054c0e2814b16c60c3c1c8827f162617fc2f58ef102ce000c52d8e1b01d6154a0b1c1a90195053e7b1812301950436064810d150904f61a38701043d043e2858eaa819f08ac57a405d94be17ac540405b826a04dc56b403b8092011c61a403181f600c40784007800e00ec006816d006a001e25b80d7021e035c02e80cf04fe0d3c0a7838906e6016c06b80e302c6044c13f83910d96075c40e86ff027a405c06b84c1000d058e32e8112829f053c189803b807601da0a7c3110019051e19f8a0082870ffc02691b2819b1ad42d180cd0cc2152c2a0845f04b103362d187f90f7247843eb874904b1032656680cd14d6068c06440018002086209fc001046d0036000800c81970004065413180022002097c00105e504b60008ac08257000457d412580022f82089c00117f104460008ad4821f0004581410780022faa081c00113ad03ee0008b6a81f3000458f40f180022c42076c0011505038e0008b7081bf00045b340dd80022d8206cc0011515033e0008bce819b0334064c0c913f503360008bbd0a1a440c0008bbd03521b945d640c9800213145de40c7948e06a44d440c594f206a452240bd8dee015c0bd40b786f203e2056c07907ad022e28683c080ef010400084c5195101ce0008a5880db0004598404180022d2a01ec001153900c60008b3f16e209745b0402b8d9e2c1a011c001167d001e0008bf680072dbc000c001036606b40da8003131e001c0208107064a06340118003000206d40d680308047) (ReplayFast.packedGroup 6 0xad207dc00b01f5040e08080bb09460132080c0bb001600b46e281010932019a080c00b005a03ee6e280f9813a11ec033409d806e019c02991b30aaa154408b8468805b032c04e802c81ef02ec7e340038196049c001808501ee042474f40f7819605540ae8ead0d3a3b140408eb5006a06d2040c3fd0101000e0018f12803f01e400f40f181e206b40da8eae81e33af40d08eb28113022470540d1836606b4705400781a2001a067cf0103423c6a02ec0cf0346017206fc0df1d7d03be007841f1de603b60d68ef681d7396c72f81a11cb903a670b8e13036a3862071c071009e17fc050806d018a032a06fcebb034e3ac206ec009079a01fc07a4075819e06a403a40d997c6065c5b14001821e000206bc19300010126024800081a742fc00040c9820e0002033c0670001030e0bf8000817f054400040bd82760002054cedd0001024604880008127024c00040a7823a0002052c72f000102864db8000813f12ac000409d8976000203ec4b3000101de292800080e7142400040718dc20002036c6e50001018e29d800080b314e400040578a1a000202ac50b0001013e26280008083007c03c8040803f0004018801f2096010407290c104a50036006800080830004285904901ca26fa00fc0010a1600242928041137e03940cf8195003d0106000852500f2046c03e8194807b12e40004037849a000201ac4c3000100c600080370d9602fa011d1030001003e77a8f03034e3c42001c1551d8100060008002800f002407a40018002001c0114001801e00040388031060a0a340cd873f0069003e011805900e20004020803d162a060c06180f100da03e402b800900ee02a408980dd017a003c0b282348047066c000c6f30dc60024000863f0d3a0e42000c605009e015476c82ed061e00f401180e30002084c07d404f80e6035c065809d0c4a1784371809f0c02013c2c68009072212d434580a1007e00ec03140a180120f4c22380f500760282031c4b5223602840708062813f035c06580a5009d027606b80730196013c37180090c82175c0e3832707220274349820504c101ce76980d7014d013e027807280b3081c02c84b7013e016602c819a806300c40cd40179032005c16e4031896e001c0a08b150061031e0d08e14818704c41af835d06b604b475481108073034c01c409582ce384a047c009072101c604780c3029a002436a84c700e202540a283d68187023c0ee819a811f023c37989a4811f035c03b401d803a023a05ec0dd01e203e458a81ca816f002407b40af815e02dc7ef81a11fc502de0da81a71fb102be7e78fbf035a3f1a01cc0391f99023e7e38fd903563912026cf1302b6391200ec01d034206c4719401d9f7e06dc71e400d81860134004c009001a00745a4808f001a002454d408f8352023a045c18b035206bc52040899c1a06b470440878112021c0db81b51c5102267d08e2703723ec2043ce2501763e8a006c4b3001901be0b0815b1d7e3a740d884a31d79004e78881b71ded0026004800d1d8e023c00e81868013004c037808f01b20022037c0130246023c00e80c480571a740444013811e00240d480df003a2c9c015801d168e023c006806f01361b2c00980868057007404780090352293c0d1808e801303a452280090056022c067808f0192026c06f8a9881170034261818d0186037c00680bd209500ae00e8a9301d2003405b80c7051a024c0158a330012003413681230242022c1aa8f7d019e2a6408280af08c213fc338880f10221eac3ac847508e6192c15d81cf043a093c55540c7891e023c0a9814b001200341368a450a1a048c0908f7d019e17fc54c80eb09fe39cc108802b02da051a05bc01d021a0c14176808f02a60024006826d09721a6c3458a99016e13fc108802b028e033c56b81230e2e031a074c0e9035e023a074c01d1525039e0d58f0281bf12e4006408f801a131404780df0049004e0c680c30025037e204800d0a4a047431a862f049a039c22740d381a606840d88e3681a739040db8fc28037006c7ed8e4703563f2205ccfe3036e392a059c1b503723912047c191001902367d98e2b036e3e9200dc01b1f8206c471a401b836e006a043c01d001201d603a8b80810b02140b081551c35021608a8e9e80eb17ac5b1406b9fb22edc78940658a7e020407b4057827e0102028cfb11f42069c7d6404f834600f201cce4903563f72012c003019607dc00185250072009400140398006032c01c89a7031a053c08280c9096628b425c808f1451004e285853b02fe153481980570025013628584b9003d00e650a81a5138100ce4ed81030dae064a012c0cb0dca01d200fd04902de426407b401b9c7e0684723401587860132007c025098600940078f3d07ee387400a8f39009e014200ac06500663cec012800f1e7a0fdc70e8039003e3d042ba800500d61f4c3ec9031223a095c84481bb1cc6104c00a81530035005601283f71c3a021476680151d421a542378f46810b056c065406b80ca003c79e801f1e8200cc79d8575004a111c7a2859b03790196012800f1e7a0fdc07a400f80663cec002801f077e00fc032800f00d60394731406b803e0c6c7a04065896a0092019c02507fa387402780331e7201460b38102806700941fe8e1d07de3cf4032801f1e82167c25e86950d363d1c2b98003037a)) (q (ReplayFast.packedGroup 6 0x44001800100161a6c34e803500fa013c01e804b0012001c062400580161a6c05440038002002c34d869d006a01f4027803d061e0064001803b02520292001c005024e002400f80028013003c0aa8068800700240038079015a00b4051871301ca08e402e80028003002c34d869d006a01f4027803f001203d405380a901c2008400880cb07ae028c009800100ba031412d802e800f002403c80068023002c34e80350021005601b8046801b0154005869b0045002e005800d0d2e029a006c035001a0054024804f007a00240028017006600944e689d300e2190431f833f006213fc2f2860504be26aa00bc03900250056005800d006a01f4020400b801a00d403e804f0196005c014801b0056016400e8039002a032c01c80cb001600ba01cc15d010d00ae0158683004500ae01a807d002e07ac01482e70056006c02780cb005f016c5e6813315fd00ae0388022805300d400b876b0021006e00d801d806a01f406e80168037003401a8013006a005c03e80ad0b3201e486080150786006c0f58049003a3bb40da8eee803b02f401a803d003a00ac01481b51dc63c8478f82c90d6a2f2c0cb8bc880533c447708f151e320b24066401d809e032c01a807101c600a400e8f1880573c6c0da8f228053013c065803500e21a3c071801d1e223c5c7708f151e2615d432181c1008a02d200ec1b500ae3c7200dc03500fa005c0f5804f019600347748edf00363bdc04a83c300f2005477f90c105923bec0668f0100e22d0200dc07d009e032c1e68094802f00d4006801b0056007400b86911dfa013c34b805100720e04065802915921a9c77c40298d0e003477f86911dfa012401a807d007a1a9c77c8625017a3bec35a8be50052010c017401d806a005c00d800d0056013434b805100720e043438691009200f400e81a11e163c3406c86a71e0e189405e8f090d6a2f940cb8bdc803b013c01a80190d2e00f405487071d36007405540399dda3bac0d08ee88057005c00d804f0196012403e802b00a6017c01c808a80971d048ed40398d2e1a1c0068035026a04dc02581af1472024c1738a4702e61b3c01c405f809201f402f8053009e022c065405f809e032c09a80530056013c0658035007a2a640cb81af147d014e02180168097012c2488f9f02b23aba025cfa902b23ae2015c0170d2e02a402780cb001a012401a803d005604d40f08a9914762b74049846102160604282819715ce11cc28e87a70f5a0d2c3b9873102ba063c20b8fa08057013c065804900fa022a007c00f009600ac7794017801a013c00d8035002e032c0ae804900a601c407180af00af01d405080c480a701dc01f80cb0186018c069805701ca03ac07780608037006c027803500fa08fa014cbaf01362fa200dc01b001a00fc34b80c3033a00a200dc035001a00fc34b80390d22006c3538000808f011c70a4037806e3c1405d8f02801b00d401e8053001a02fa029c035007a00240328055004601240278071018a0092026c04d1dea039c70b404d809a06c40db8ef280a3033c787404b836a0684782404980da023a021c697015100be0048077005e00fc34886870d2e006c01c86a70002160c8ba876101221124564860109d2134c021402f82a600f400c8707003a0044034802f02aa3bca017c155005703b4007401d80121a4434b869d00561c9400e804b07f20a440178043089a16bc83c40479c3206b470b40278112009c75e81b11d7d00c636789cc805301dc22440278112034405d8eba802300148bf803d016e014c8d98555074614fc00480f5006201ec09c8066800b00f40048027007e128c15787f30aba020c0f58077002215441d1805f008e013c87880c100920a7434d8005012e00a40124049801203fc19680670196012402c80da809301dc0048005012e2a7c0d18a5a808f009c01f84a300a1009e0b8806b2232012c60f8019007a08fc33684a300de006488c80470092009a037c06901960294058802880d705c488c804700aa4122034c0f101bd0146027814a802703a400981b901763bd2026c0c71c2500de0d881b31e21005e00b8050805b002407a80f300f20792005c0790015005e00b81a1036a3eba00ec2bd057e0d4c20640179f4606b47cf400b80120f34003d0c10c7d001602b806280030014000801d007a1b144b58053006d001600080051c7a39140d68e4a800b001405d81b11fbd00167f181b31fb100060008005016602e2000c001000e380403e807e800300141d28001036e1dac026802c800b002c0028069002e0004204807700aa0654124809c802f001400b80699ba636542c380fc805b013c0654017802e01ac0028fcf0ed63be402780cb02be1a74046401780ee01ac002800b002e01a406486f70d8a01bc0164069801607cc039847b09e5005e04c80050886110404281eb03e6005c240847f1f063a4c7f88f951fe63b14034900901a90216035800507a22edc04f847f005a1b1476281571e390016002806b9c6601ac25180f708fe021401640f780d61264619800b00cd01ae619800b01f207ac7118c330016026423f81f31c42383c039848108f601dc2228e4f09e6380406a84410e7a05dc7264005817603dc080810303d603ec04c847f03e601cc240847b1d82055c05d83bf001637147c880051fd601ac22280d50b723a4439e8fe9200e) (ReplayFast.packedGroup 1 0x27800b0d36035c000800b0d3a00d403e803d000600340f986f70022009c0aa801480070004005869b007a029c040400180161a6c02780d7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31258 : (runProg 6 (evenMask 217) (s31258,get4 s31258 0) p31258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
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
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h56 h62 h72 h79 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3857,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4992,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1864 108),(R Z5922 u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2785 u126 126),Z6743,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z4168,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R Z5161 u56 56),Z1242,Z1242⟩,⟨(R u108 Z2176 108),Z6120,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3083 124),Z7086,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R Z5302 u79 79),Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6378,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,Z7361,Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4691,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u16 Z1625 16),(R Z5460 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2532 49),Z6532,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z7545 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,Z5023,Z1120,Z1120⟩,⟨Z1940,Z5992,Z1940,Z1940⟩,⟨(R u103 Z2833 103),Z6801,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4203 u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1321,(R (R (R Z5207 u20 20) u79 79) u84 84),Z1321,Z1321⟩,⟨(R u108 Z2223 108),Z6178,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7203,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z504,Z4427,Z504,Z504⟩,⟨(R u93 Z1486 93),(R (R (R Z5336 u20 20) u56 56) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z6418 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3390,Z7386,Z3390,Z3390⟩⟩,⟨⟨Z750,Z4914,Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6566,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,(R Z7689 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4076,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R Z5067 u79 79),Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z6028,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2892 u104 104),Z6855,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4236 u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1358,(R Z5230 u79 79),Z1358,Z1358⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6216,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3258,(R Z7267 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z536,Z4520,Z536,Z536⟩,⟨(R u29 Z1505 29),(R (R (R Z5359 u20 20) u56 56) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6454,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4933 u56 56) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),Z5654,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6608 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,Z7738,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4122 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6066,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3021 u60 60),Z6946,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4272 u20 20) u84 84),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1407,(R Z5262 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3307 124),(R Z7324 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4599,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1557 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z6490,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,Z7527,Z3547,Z3547⟩⟩,⟨⟨(R Z933 u84 84),Z4957,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z6672,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3816,Z7789,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1091,Z5001,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5962,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6755,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z4176 u56 56),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1254,Z5182,Z1254,Z1254⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨(R u124 Z3087 124),Z7093,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z471,Z4328,Z471,Z471⟩,⟨(R u124 Z1446 124),(R (R Z5314 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2356 109),Z6390,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3355,Z7366,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4707,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1653 u80 80),(R Z5477 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6537 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7555,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R Z5038 u56 56),Z1132,Z1132⟩,⟨Z1948,(R Z5998 u104 104),Z1948,Z1948⟩,⟨Z2870,Z6833,Z2870,Z2870⟩⟩,⟨⟨Z218,(R Z4210 u79 79),Z218,Z218⟩,⟨Z1330,(R Z5211 u79 79),Z1330,Z1330⟩,⟨Z2241,Z6186,Z2241,Z2241⟩,⟨(R u62 Z3176 62),Z7209,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z509,Z4436,Z509,Z509⟩,⟨(R u93 Z1490 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6430,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3427,Z7395,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z783 16),Z4920,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1729,Z5598,Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z6578,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3708,Z7695,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1157,(R (R Z5073 u20 20) u84 84),Z1157,Z1157⟩,⟨(R (R u103 Z2024 103) u104 104),Z6038,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2942,(R Z6862 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z291,(R (R Z4240 u56 56) u79 79),Z291,Z291⟩,⟨Z1369,(R Z5237 u79 79),Z1369,Z1369⟩,⟨(R u108 Z2290 108),Z6232,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3263,Z7291,Z3263,Z3263⟩⟩,⟨⟨(R Z560 u79 79),Z4532,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5367 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2498 49),(R Z6462 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3498,Z7510,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4939 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),Z5679,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6616 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3763,(R Z7745 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4128 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,Z5117,Z1198,Z1198⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨(R u124 Z3029 124),Z6950,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4280 u20 20) u84 84),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1411,(R Z5268 u79 79),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u126 126),Z7343,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z593,(R Z4608 u56 56),Z593,Z593⟩,⟨(R u29 Z1567 29),(R (R (R Z5399 u20 20) u56 56) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6498,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3581,(R Z7531 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R Z958 u20 20),Z4967,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,Z5742,Z1831,Z1831⟩,⟨(R u62 Z2743 62),Z6680,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3825,(R Z7808 u104 104),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5978,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2819 103),Z6761,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4191 u20 20) u79 79) u84 84),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1287 93),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7147 u104 104),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z480,Z4347,Z480,Z480⟩,⟨(R u124 Z1455 124),(R (R Z5322 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z6400,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,(R Z7371 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z714,(R (R Z4905 u20 20) u84 84),Z714,Z714⟩,⟨(R Z1657 u80 80),Z5510,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,(R Z7607 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z4063,Z35,Z35⟩,⟨Z1140,(R Z5053 u56 56),Z1140,Z1140⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨Z2877,Z6842,Z2877,Z2877⟩⟩,⟨⟨Z256,(R Z4215 u79 79),Z256,Z256⟩,⟨Z1347,(R (R Z5218 u56 56) u79 79),Z1347,Z1347⟩,⟨(R u108 Z2272 108),Z6196,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7249 u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z516,(R Z4454 u56 56),Z516,Z516⟩,⟨(R u93 Z1495 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2444 16),Z6438,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3458,Z7492,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z790 16),(R Z4924 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3718,(R Z7706 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5078 u20 20) u84 84),Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),Z6052,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u124 Z2988 124),Z6876,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z300,(R (R Z4253 u20 20) u84 84),Z300,Z300⟩,⟨Z1388,(R Z5248 u79 79),Z1388,Z1388⟩,⟨(R u45 Z2303 45),Z6246,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3274,Z7310,Z3274,Z3274⟩⟩,⟨⟨(R Z564 u79 79),(R Z4540 u56 56),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1529 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6474,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7514 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4943 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1808 103),Z5712,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2659 124),Z6654,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3793,Z7761,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5139,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z2157 u44 44),Z6086,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3033 124),Z6957,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z4295 u20 20) u84 84),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1416,(R Z5279 u79 79),Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6354,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7348,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z600 108),Z4655,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1581 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,Z7536,Z3591,Z3591⟩⟩,⟨⟨Z982,Z4980,Z982,Z982⟩,⟨Z1847,(R Z5798 u56 56),Z1847,Z1847⟩,⟨Z2764,Z6688,Z2764,Z2764⟩,⟨Z3847,Z7833,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z5016,Z1116,Z1116⟩,⟨Z1930,Z5986,Z1930,Z1930⟩,⟨(R u103 Z2827 103),Z6773,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z176,(R Z4196 u79 79),Z176,Z176⟩,⟨Z1307,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1307,Z1307⟩,⟨(R u108 Z2217 108),Z6154,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3096 124),Z7178,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z497,(R Z4356 u56 56),Z497,Z497⟩,⟨(R u29 Z1471 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6410,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,(R Z7375 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z721 u80 80),Z4909,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6556,Z2575,Z2575⟩,⟨Z3672,Z7651,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R Z5061 u79 79),Z1144,Z1144⟩,⟨(R Z1973 u104 104),Z6018,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2887 u104 104),(R Z6848 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4228 u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1354,(R Z5224 u79 79),Z1354,Z1354⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6204 u104 104),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3229,Z7255,Z3229,Z3229⟩⟩,⟨⟨Z524,Z4487,Z524,Z524⟩,⟨(R u93 Z1499 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2473 108),Z6445,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3471,Z7501,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4928 u79 79),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1761,(R Z5621 u56 56),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6596,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3735,Z7725,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R (R Z5083 u20 20) u84 84),Z1180,Z1180⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6060,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3015,Z6918,Z3015,Z3015⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4262 u20 20) u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1396,(R Z5257 u79 79),Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3297 124),Z7316,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z568,Z4556,Z568,Z568⟩,⟨Z1553,(R (R (R Z5378 u20 20) u56 56) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z6482,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z7521,Z3531,Z3531⟩⟩,⟨⟨Z927,(R (R (R Z4948 u20 20) u56 56) u84 84),Z927,Z927⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u124 Z2671 124),Z6662,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3799,(R Z7771 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1235 72),(R Z5144 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2162 u44 44),Z6096,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3079 124),Z7082,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z406,(R (R Z4310 u20 20) u84 84),Z406,Z406⟩,⟨(R Z1436 u60 60),(R Z5292 u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,Z7357,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z607 108),Z4675,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1594 93),Z5436,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,(R Z7541 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z986 u84 84),Z4985,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1854,(R Z5853 u56 56),Z1854,Z1854⟩,⟨(R Z2781 u126 126),Z6704,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3853,Z7846,Z3853,Z3853⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),Z4993,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),Z5954,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2786 u126 126),Z6750,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z4171,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1243 72),Z5173,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2177 108),Z6122,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7087 u104 104),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z455,Z4322,Z455,Z455⟩,⟨Z1442,(R (R Z5303 u56 56) u79 79),Z1442,Z1442⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6380,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4694 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u16 Z1626 16),Z5463,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2549 113),Z6533,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,Z7552,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R Z5025 u56 56),Z1121,Z1121⟩,⟨Z1941,Z5993,Z1941,Z1941⟩,⟨Z2835,Z6813,Z2835,Z2835⟩⟩,⟨⟨Z194,(R Z4204 u79 79),Z194,Z194⟩,⟨Z1322,(R Z5208 u79 79),Z1322,Z1322⟩,⟨(R u108 Z2224 108),Z6180,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7205,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z506,Z4428,Z506,Z506⟩,⟨(R u93 Z1487 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6420 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,Z7387,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z778 16),Z4915,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5583 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6568,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,Z7691,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1152,(R Z5068 u79 79),Z1152,Z1152⟩,⟨(R u103 Z2016 103),Z6030,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2895 49),(R Z6857 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4237 u56 56) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1359,(R (R Z5231 u56 56) u79 79),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6218,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3259,(R Z7269 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z537,Z4527,Z537,Z537⟩,⟨(R u29 Z1506 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6456,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3493,Z7507,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4936 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),Z5656,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R Z6610 u104 104),Z2628,Z2628⟩,⟨Z3758,Z7740,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4123 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,Z5104,Z1195,Z1195⟩,⟨(R u109 Z2110 109),Z6068,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3023 u60 60),Z6947,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4274 u20 20) u84 84),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1408,(R Z5263 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6272,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3308 124),Z7326,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4603,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5386 u20 20) u56 56) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z6492,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3550,Z7528,Z3550,Z3550⟩⟩,⟨⟨Z934,Z4960,Z934,Z934⟩,⟨Z1825,(R Z5734 u56 56),Z1825,Z1825⟩,⟨Z2731,Z6674,Z2731,Z2731⟩,⟨Z3818,(R Z7803 u104 104),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5964,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6756 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z163 u8 8),Z4187,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5183 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6136,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7094,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z472,Z4331,Z472,Z472⟩,⟨(R u124 Z1449 124),(R (R Z5316 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨Z671,(R Z4718 u56 56),Z671,Z671⟩,⟨Z1654,(R Z5490 u56 56),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R Z6538 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,Z7556,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z5041,Z1133,Z1133⟩,⟨Z1949,(R Z6000 u104 104),Z1949,Z1949⟩,⟨Z2871,Z6834,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z221 65),(R Z4211 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R Z5213 u79 79),Z1335,Z1335⟩,⟨(R u108 Z2269 108),Z6188,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7214,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z510,Z4443,Z510,Z510⟩,⟨(R u93 Z1491 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6432,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,Z7489,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4921 u20 20) u79 79) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1733,Z5601,Z1733,Z1733⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3710,Z7696,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R (R Z5074 u20 20) u84 84),Z1158,Z1158⟩,⟨(R (R u103 Z2025 103) u104 104),Z6040,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨Z292,(R Z4250 u79 79),Z292,Z292⟩,⟨Z1370,(R Z5238 u79 79),Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6238,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,Z7307,Z3264,Z3264⟩⟩,⟨⟨(R Z561 u79 79),Z4535,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5368 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2499 49),(R Z6464 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3500,Z7511,Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4940 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),Z5692,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6620 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3765,(R Z7746 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R Z5123 u56 56),Z1199,Z1199⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R u124 Z3030 124),(R Z6951 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4286 u20 20) u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1412,(R Z5271 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6288,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩,⟨⟨Z594,Z4618,Z594,Z594⟩,⟨(R u29 Z1568 29),(R (R Z5403 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6500,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3582,Z7533,Z3582,Z3582⟩⟩,⟨⟨(R Z959 u20 20),Z4968,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,(R Z5743 u56 56),Z1834,Z1834⟩,⟨(R u62 Z2754 62),Z6681,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3830,(R Z7809 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z5007,Z1111,Z1111⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u103 Z2821 103),Z6769,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R Z4192 u20 20) u79 79) u84 84),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),(R (R (R Z5197 u20 20) u79 79) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u44 44),Z6148,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3093 124),Z7158,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z486,Z4351,Z486,Z486⟩,⟨(R u124 Z1458 124),(R (R (R Z5323 u20 20) u56 56) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),Z6402,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3373,(R Z7372 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z718 u80 80),Z4906,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1658 u80 80),(R Z5517 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2557 113),Z6550,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R Z7611 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R (R Z5057 u20 20) u79 79) u84 84),Z1141,Z1141⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2879,Z6843,Z2879,Z2879⟩⟩,⟨⟨Z267,(R Z4219 u79 79),Z267,Z267⟩,⟨Z1348,(R Z5221 u79 79),Z1348,Z1348⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6198,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨Z518,Z4474,Z518,Z518⟩,⟨(R u93 Z1496 93),(R (R (R Z5348 u20 20) u56 56) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2455 16),Z6440,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3460,(R Z7493 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z793 16),(R Z4925 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R Z7707 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,(R (R Z5079 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u103 Z2029 103),Z6054,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2997 u126 126),Z6887,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z314,(R (R Z4254 u20 20) u84 84),Z314,Z314⟩,⟨Z1391,(R Z5249 u79 79),Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z6252,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3280 62),Z7311,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z565,Z4551,Z565,Z565⟩,⟨(R u93 Z1531 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6476,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4945 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1809 103),(R Z5713 u56 56),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2660,Z6656,Z2660,Z2660⟩,⟨Z3794,Z7762,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5141,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R Z2158 u44 44),Z6088,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3034 124),Z7029,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R Z4296 u20 20) u84 84),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1419,(R Z5280 u79 79),Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z6358,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z7353,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z601 108),(R Z4658 u56 56),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1583 93),(R (R (R Z5414 u20 20) u56 56) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,Z7537,Z3594,Z3594⟩⟩,⟨⟨(R Z983 u84 84),Z4981,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1848,(R Z5803 u56 56),Z1848,Z1848⟩,⟨Z2772,Z6694,Z2772,Z2772⟩,⟨Z3848,Z7834,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,(R Z5017 u56 56),Z1117,Z1117⟩,⟨Z1935,Z5988,Z1935,Z1935⟩,⟨(R u103 Z2829 103),Z6774,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4198 u79 79),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1309,(R (R (R Z5202 u20 20) u79 79) u84 84),Z1309,Z1309⟩,⟨(R u108 Z2219 108),Z6156,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7180 u104 104),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z498,Z4367,Z498,Z498⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5331 u20 20) u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z6412,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,(R Z7376 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z722,Z4910,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5538 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6558,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R Z7666 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R Z5062 u79 79),Z1145,Z1145⟩,⟨(R Z1974 u104 104),Z6020,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2889 u104 104),Z6850,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4231 u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1355,(R Z5225 u79 79),Z1355,Z1355⟩,⟨(R u108 Z2281 108),Z6210,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3234 u61 61),(R Z7257 u104 104),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z528,(R Z4498 u56 56),Z528,Z528⟩,⟨Z1500,(R (R Z5354 u20 20) u84 84),Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u104 104),Z6448,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3472,Z7502,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4930 u79 79),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1762,Z5637,Z1762,Z1762⟩,⟨(R u113 Z2614 113),Z6598,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3737,(R Z7733 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,⟨Z1181,(R (R (R Z5084 u20 20) u56 56) u84 84),Z1181,Z1181⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6062,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z3016,Z6922,Z3016,Z3016⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4266 u20 20) u84 84),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1400,(R Z5258 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3298,Z7317,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z570 16),(R Z4576 u56 56),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1554 29),(R (R Z5381 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6486,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3533,Z7522,Z3533,Z3533⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4951 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R Z5721 u56 56),Z1819,Z1819⟩,⟨(R Z2677 u84 84),Z6664,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3800,(R Z7773 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,⟨(R u108 Z2164 108),Z6100,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3080 124),Z7083,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4312 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5293 u79 79),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6368,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3327,Z7358,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z611 108),(R Z4678 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6520,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7542 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z988,(R Z4987 u56 56),Z988,Z988⟩,⟨(R u108 Z1858 108),Z5856,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2782 u126 126),Z6708,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3854,Z7848,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),Z4995,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨Z2787,Z6753,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z130 65),Z4172,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1247 72),(R Z5174 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2178 108),Z6130,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3085 124),Z7089,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z459,Z4323,Z459,Z459⟩,⟨(R u124 Z1443 124),(R Z5306 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2338 45),Z6382,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4695 u56 56),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,Z5464,Z1628,Z1628⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7553,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,Z5028,Z1122,Z1122⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨Z2867,Z6829,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z195 1),(R Z4206 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1323,(R Z5209 u79 79),Z1323,Z1323⟩,⟨(R u108 Z2225 108),Z6182,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7206,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z507,Z4430,Z507,Z507⟩,⟨(R u93 Z1488 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6426,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3422,Z7390,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z780 16),Z4916,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z6570 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3696,Z7692,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R (R Z5069 u56 56) u79 79),Z1154,Z1154⟩,⟨(R u103 Z2021 103),Z6034,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),(R Z6858 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4238 u56 56) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1360,(R Z5234 u79 79),Z1360,Z1360⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6220,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3260,Z7278,Z3260,Z3260⟩⟩,⟨⟨Z548,Z4528,Z548,Z548⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5364 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2494 49),Z6458,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4937 u20 20) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5659 u56 56),Z1789,Z1789⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6612 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3759,(R Z7742 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4124 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,(R Z5111 u56 56),Z1196,Z1196⟩,⟨(R u109 Z2121 109),(R Z6070 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3026 124),Z6948,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4276 u20 20) u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1409,(R (R Z5264 u56 56) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6274,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3309 124),Z7331,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z579,(R Z4606 u56 56),Z579,Z579⟩,⟨(R u29 Z1565 29),(R (R Z5389 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6494,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7529,Z3566,Z3566⟩⟩,⟨⟨Z954,(R Z4962 u56 56),Z954,Z954⟩,⟨Z1828,Z5737,Z1828,Z1828⟩,⟨Z2734,Z6676,Z2734,Z2734⟩,⟨Z3821,(R Z7806 u104 104),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1101,Z5003,Z1101,Z1101⟩,⟨(R u109 Z1906 109),Z5966,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2816 103),Z6758,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4188,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6138 u104 104),Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R Z7129 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z475,Z4334,Z475,Z475⟩,⟨Z1451,(R (R Z5317 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6396,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z682 16),(R Z4720 u56 56),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1655 u80 80),(R Z5495 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6540 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7559,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z5043 u56 56),Z1134,Z1134⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨Z2873,Z6839,Z2873,Z2873⟩⟩,⟨⟨Z244,(R Z4212 u79 79),Z244,Z244⟩,⟨Z1344,(R Z5215 u79 79),Z1344,Z1344⟩,⟨(R u108 Z2270 108),Z6192,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7243,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z511,Z4447,Z511,Z511⟩,⟨(R u93 Z1492 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6434,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z787 16),(R Z4922 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1734,(R Z5604 u56 56),Z1734,Z1734⟩,⟨(R u49 Z2591 49),Z6582,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3715,(R Z7697 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z5075 u20 20) u84 84),Z1160,Z1160⟩,⟨(R (R u103 Z2026 103) u104 104),Z6046,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u62 Z2965 62),Z6874,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z293,(R Z4251 u79 79),Z293,Z293⟩,⟨Z1380,(R (R Z5243 u56 56) u79 79),Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3267 62),Z7308,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z562,Z4536,Z562,Z562⟩,⟨(R u93 Z1527 93),(R (R (R Z5369 u20 20) u56 56) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2503 49),Z6470,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3501,Z7512,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4941 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1798 103),(R Z5694 u56 56),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6624 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3767,(R Z7747 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1201,Z5127,Z1201,Z1201⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨(R u124 Z3031 124),Z6953,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4288 u20 20) u84 84),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1413,(R (R Z5273 u56 56) u79 79),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6292,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R Z7345 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z595 108),Z4619,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1569 29),(R (R (R Z5404 u20 20) u56 56) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z6502 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3585,Z7534,Z3585,Z3585⟩⟩,⟨⟨(R Z960 u20 20),(R Z4975 u56 56),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R Z5757 u56 56),Z1837,Z1837⟩,⟨(R Z2757 u56 56),Z6682,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3842,(R Z7810 u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R Z5008 u56 56),Z1112,Z1112⟩,⟨Z1925,Z5982,Z1925,Z1925⟩,⟨Z2822,Z6770,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z172 72),(R Z4194 u79 79),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1293 93),(R (R (R Z5198 u20 20) u79 79) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u44 44),Z6150,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7165,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z491,(R Z4354 u56 56),Z491,Z491⟩,⟨(R Z1460 u84 84),(R (R Z5328 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2381 u126 126),Z6404,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3375,(R Z7373 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z719 u80 80),Z4907,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6552,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z5059 u79 79),Z1142,Z1142⟩,⟨(R Z1971 u104 104),Z6014,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2881,Z6845,Z2881,Z2881⟩⟩,⟨⟨(R Z269 u8 8),(R Z4220 u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1350,(R Z5222 u79 79),Z1350,Z1350⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6200,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3216,Z7252,Z3216,Z3216⟩⟩,⟨⟨Z519,Z4478,Z519,Z519⟩,⟨(R u93 Z1497 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u44 44),Z6442,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3465,Z7495,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z796 16),(R Z4926 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1759,(R Z5613 u56 56),Z1759,Z1759⟩,⟨(R u113 Z2605 113),Z6590,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3722,(R Z7709 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,(R (R Z5081 u20 20) u84 84),Z1175,Z1175⟩,⟨Z2041,Z6056,Z2041,Z2041⟩,⟨Z2999,Z6901,Z2999,Z2999⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4256 u20 20) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1394,(R Z5253 u79 79),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z6254,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z3295 124),(R Z7312 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4552,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1532 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6478,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7517,Z3527,Z3527⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4946 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1810 103),Z5718,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 Z2662 124),Z6658,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3795,Z7768,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5142,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R Z2159 u44 44),Z6090,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3035 124),Z7039,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R Z4298 u20 20) u56 56) u84 84),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1425,(R (R Z5281 u56 56) u79 79),Z1425,Z1425⟩,⟨Z2329,Z6360,Z2329,Z2329⟩,⟨Z3323,(R Z7354 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z605,(R Z4659 u56 56),Z605,Z605⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7538,Z3595,Z3595⟩⟩,⟨⟨(R Z984 u84 84),Z4982,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1852 108),(R Z5813 u56 56),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2773,Z6696,Z2773,Z2773⟩,⟨Z3850,Z7835,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z5020,Z1118,Z1118⟩,⟨Z1936,Z5989,Z1936,Z1936⟩,⟨(R u103 Z2830 103),Z6794,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4200 u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1315,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1315,Z1315⟩,⟨(R u108 Z2220 108),Z6168,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7182,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z501,(R Z4406 u56 56),Z501,Z501⟩,⟨(R u93 Z1484 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6414,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,Z7383,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z729 16),Z4911,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3677,Z7680,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z5063 u79 79),Z1146,Z1146⟩,⟨Z1975,Z6022,Z1975,Z1975⟩,⟨(R Z2890 u104 104),Z6851,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4232 u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1356,(R Z5226 u79 79),Z1356,Z1356⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6212,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3235 u61 61),Z7259,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z531,Z4516,Z531,Z531⟩,⟨(R u29 Z1502 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6450,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7503,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4931 u79 79),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1763,(R Z5643 u56 56),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z6600,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3738,Z7735,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,⟨Z1187,(R (R Z5087 u20 20) u84 84),Z1187,Z1187⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6064,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4268 u20 20) u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1404,(R Z5259 u79 79),Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z6262 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3299,Z7318,Z3299,Z3299⟩⟩,⟨⟨(R u16 Z571 16),Z4595,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1555 29),(R (R Z5383 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6488,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R Z7523 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R Z931 u84 84),Z4954,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,Z5724,Z1821,Z1821⟩,⟨Z2681,Z6666,Z2681,Z2681⟩,⟨Z3811,(R Z7775 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),Z5158,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2171,Z6114,Z2171,Z2171⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7084,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5294 u56 56) u79 79),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R Z6370 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7359,Z3328,Z3328⟩⟩,⟨⟨(R Z612 u80 80),(R Z4679 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1623 16),Z5457,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),Z6524,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7543 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1044 29),Z4990,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1859 108),(R Z5859 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2783,Z6712,Z2783,Z2783⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),(R Z4998 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1880 45),Z5958,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2802,Z6754,Z2802,Z2802⟩⟩,⟨⟨Z141,(R Z4175 u56 56),Z141,Z141⟩,⟨(R Z1249 u84 84),(R Z5179 u56 56),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2179,Z6132,Z2179,Z2179⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7092,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z469,Z4327,Z469,Z469⟩,⟨Z1445,(R (R Z5309 u56 56) u79 79),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6386,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4696 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1650,(R Z5469 u56 56),Z1650,Z1650⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,Z7554,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4055 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z5036,Z1127,Z1127⟩,⟨Z1945,Z5996,Z1945,Z1945⟩,⟨Z2868,(R Z6831 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z206 1),(R Z4207 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1327,(R Z5210 u79 79),Z1327,Z1327⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨(R u62 Z3169 62),(R Z7207 u104 104),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z508,Z4435,Z508,Z508⟩,⟨(R u93 Z1489 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6428,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3424,Z7391,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z781 16),(R Z4917 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1723,(R Z5594 u56 56),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z6572 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3707,Z7694,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4087,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z5072 u79 79),Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z6036,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),(R Z6860 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z290,(R (R Z4239 u56 56) u79 79),Z290,Z290⟩,⟨Z1368,(R Z5236 u79 79),Z1368,Z1368⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6224,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3261,Z7285,Z3261,Z3261⟩⟩,⟨⟨(R Z559 u79 79),Z4531,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1508 29),(R (R Z5366 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6460,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,Z7509,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4938 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),Z5662,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6614 u104 104),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3762,(R Z7743 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4126 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,Z5116,Z1197,Z1197⟩,⟨(R u109 Z2122 109),(R Z6072 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3028 124),Z6949,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4277 u20 20) u84 84),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1410,(R Z5267 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6276,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3310,Z7342,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z582 16),(R Z4607 u56 56),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1566 29),(R (R Z5398 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7530,Z3575,Z3575⟩⟩,⟨⟨(R Z957 u20 20),Z4966,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,(R Z5739 u56 56),Z1830,Z1830⟩,⟨(R u62 Z2742 62),Z6678,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3823,(R Z7807 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,Z5005,Z1107,Z1107⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5974,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2818,Z6759,Z2818,Z2818⟩⟩,⟨⟨(R Z165 u20 20),(R (R (R Z4190 u20 20) u79 79) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R Z6140 u104 104),Z2189,Z2189⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7137 u104 104),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨(R u124 Z1452 124),(R (R Z5318 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z6397,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3370,Z7369,Z3370,Z3370⟩⟩,⟨⟨Z696,(R Z4904 u79 79),Z696,Z696⟩,⟨(R Z1656 u80 80),(R Z5505 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,Z7577,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z5046,Z1138,Z1138⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2875,(R Z6840 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z247,(R Z4213 u79 79),Z247,Z247⟩,⟨Z1345,(R Z5216 u79 79),Z1345,Z1345⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6194,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7248,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z512,Z4451,Z512,Z512⟩,⟨(R u93 Z1494 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6436,Z2435,Z2435⟩,⟨Z3456,Z7491,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z789 16),(R Z4923 u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1735,Z5607,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3716,Z7699,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,(R (R Z5077 u20 20) u84 84),Z1165,Z1165⟩,⟨(R (R u103 Z2027 103) u104 104),Z6050,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2970 u60 60),Z6875,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z298,(R Z4252 u79 79),Z298,Z298⟩,⟨Z1383,(R Z5247 u79 79),Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z6244,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3268 62),Z7309,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4539 u56 56),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1528 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6472,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z7513,Z3503,Z3503⟩⟩,⟨⟨Z883,(R (R Z4942 u20 20) u84 84),Z883,Z883⟩,⟨Z1799,(R Z5698 u56 56),Z1799,Z1799⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6628 u104 104),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3771,Z7754,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1203,Z5138,Z1203,Z1203⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨(R u124 Z3032 124),Z6954,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4294 u20 20) u84 84),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1414,(R Z5278 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4651,Z599,Z599⟩,⟨(R u93 Z1580 93),(R (R (R Z5408 u20 20) u56 56) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z6504 u104 104),Z2522,Z2522⟩,⟨Z3589,Z7535,Z3589,Z3589⟩⟩,⟨⟨Z962,Z4979,Z962,Z962⟩,⟨(R u108 Z1846 108),Z5760,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2763,Z6684,Z2763,Z2763⟩,⟨Z3843,(R Z7811 u104 104),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨Z1928,Z5984,Z1928,Z1928⟩,⟨(R u103 Z2823 103),(R Z6771 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4195 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1304,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1304,Z1304⟩,⟨(R Z2212 u44 44),Z6152,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7174,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z496,(R Z4355 u56 56),Z496,Z496⟩,⟨(R u29 Z1470 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3376,(R Z7374 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z720 u80 80),Z4908,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,Z6554,Z2574,Z2574⟩,⟨Z3671,Z7625,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R Z5060 u79 79),Z1143,Z1143⟩,⟨(R Z1972 u104 104),Z6016,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2884,Z6847,Z2884,Z2884⟩⟩,⟨⟨(R Z270 u8 8),(R Z4227 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1353,(R Z5223 u79 79),Z1353,Z1353⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6202 u104 104),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3228,Z7254,Z3228,Z3228⟩⟩,⟨⟨Z522,Z4479,Z522,Z522⟩,⟨(R u93 Z1498 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u108 Z2467 108),Z6444,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3470,Z7500,Z3470,Z3470⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4927 u79 79),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1760,Z5618,Z1760,Z1760⟩,⟨(R u113 Z2612 113),Z6592,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,Z7720,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4107 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1179,(R (R Z5082 u20 20) u84 84),Z1179,Z1179⟩,⟨(R (R Z2052 u8 8) u39 39),Z6058,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3011,Z6903,Z3011,Z3011⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4258 u20 20) u84 84),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1395,(R (R Z5254 u56 56) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6256,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),Z7314,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z567,Z4554,Z567,Z567⟩,⟨(R u93 Z1534 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6480,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩,⟨⟨Z926,(R (R Z4947 u20 20) u84 84),Z926,Z926⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨(R u124 Z2665 124),Z6660,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3797,(R Z7770 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,Z5143,Z1229,Z1229⟩,⟨Z2161,Z6092,Z2161,Z2161⟩,⟨Z3051,Z7054,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R Z4300 u20 20) u56 56) u84 84),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5284 u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,Z7356,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z606 108),Z4671,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1592 93),(R Z5427 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6516,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3596,(R Z7540 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z985 u84 84),Z4984,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5843 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2776,Z6700,Z2776,Z2776⟩,⟨Z3852,Z7844,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z5022,Z1119,Z1119⟩,⟨Z1937,Z5990,Z1937,Z1937⟩,⟨(R u103 Z2832 103),(R Z6798 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4202 u79 79),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1316,(R (R (R (R Z5204 u20 20) u56 56) u79 79) u84 84),Z1316,Z1316⟩,⟨(R u108 Z2222 108),Z6170,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3100 124),Z7183,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z502,Z4423,Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6416,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3386,Z7384,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z732 16),Z4912,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5555 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,Z7688,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4075,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,(R Z5064 u79 79),Z1147,Z1147⟩,⟨(R Z1976 u104 104),Z6024,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2891 u104 104),Z6853,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4235 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1357,(R Z5229 u79 79),Z1357,Z1357⟩,⟨(R u108 Z2283 108),Z6214,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3237 u61 61),(R Z7266 u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z533,Z4519,Z533,Z533⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5358 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2491 49),Z6452,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7504 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4932 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z6606 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,Z7736,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4119,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1192,(R Z5098 u56 56),Z1192,Z1192⟩,⟨(R (R Z2056 u8 8) u56 56),Z6065,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z3020 u60 60),(R Z6924 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4270 u20 20) u84 84),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1406,(R Z5261 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R Z6264 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,Z7322,Z3300,Z3300⟩⟩,⟨⟨Z573,Z4596,Z573,Z573⟩,⟨(R u29 Z1556 29),(R (R Z5384 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6489,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,Z7525,Z3545,Z3545⟩⟩,⟨⟨(R Z932 u84 84),Z4955,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3813,Z7782,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1241 72),Z5160,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2173 108),Z6118,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3082 124),Z7085,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5299 u56 56) u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6372 u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3333,Z7360,Z3333,Z3333⟩⟩,⟨⟨Z618,(R Z4680 u56 56),Z618,Z618⟩,⟨Z1624,Z5458,Z1624,Z1624⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,(R Z7544 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u29 Z1050 29),Z4991,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1860,(R Z5865 u56 56),Z1860,Z1860⟩,⟨(R Z2784 u126 126),Z6714,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31258 ok31258)
