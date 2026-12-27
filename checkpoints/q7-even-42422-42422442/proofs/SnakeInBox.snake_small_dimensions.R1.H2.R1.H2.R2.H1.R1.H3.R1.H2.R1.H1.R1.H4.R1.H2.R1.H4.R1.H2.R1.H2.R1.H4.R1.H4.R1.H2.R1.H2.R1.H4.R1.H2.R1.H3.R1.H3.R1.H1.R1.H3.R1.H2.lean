import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987273641484332) (lf 57349) (lf 57349)) (node (lf 1071961176664260750) (lf 810740298346299432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635)) (lf 14020088513050138345532)) (node (node (lf 2885804043) (lf 116559172075604) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161174) (lf 963886880033243180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852630117) (lf 107762542051396) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 14429905047) (lf 117659421491228) (lf 14429905047) (lf 14429905047)) (node (lf 139650796011694) (lf 1144013269854847028) (lf 139650796011694) (lf 139650796011694)) (node (lf 139104127639757) (lf 1108016360619688046) (lf 139104127639757) (lf 139104127639757)) (lf 3342681)) (node (node (lf 2751782949) (lf 954858784151683102) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097464516) (lf 85222217662472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150688575524852891828) (lf 135247849783352) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 116559171977244))) (node (node (node (lf 1597575) (lf 98966985769012) (lf 1597575) (lf 1597575)) (node (lf 7717953587) (lf 9298077839840896450600) (lf 7717953587) (lf 7717953587)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102)) (node (node (lf 13758472325) (lf 138546787385411) (lf 13758472325) (lf 13758472325)) (node (lf 1007677) (lf 810743596881182766) (lf 1007677) (lf 1007677)) (node (lf 15369543845) (lf 108862053744710) (lf 15369543845) (lf 15369543845)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 1135007169977434140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14295867589) (lf 1135007169977516086) (lf 14295867589) (lf 14295867589)) (node (lf 17114718443) (lf 5906235400) (lf 17114718443) (lf 17114718443)) (lf 3539301)) (node (node (lf 128104447402149) (lf 100062001020958) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783495310) (lf 127551604064264) (lf 130856783495310) (lf 130856783495310)) (node (lf 136905775440087) (lf 129749620555856) (lf 136905775440087) (lf 136905775440087)) (lf 98960543219742))) (node (node (node (lf 11074117765) (lf 100062001020963) (lf 11074117765) (lf 11074117765)) (node (lf 93089501971846011145191444) (lf 7822203208151649861676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332690018385) (lf 1130511269750145062) (lf 53332690018385) (lf 53332690018385)) (lf 3162371)) (node (node (lf 1171597) (lf 6442696732) (lf 1171597) (lf 1171597)) (node (lf 1400987) (lf 7822338317239982850094) (lf 1400987) (lf 1400987)) (node (lf 16577847527) (lf 127553751547984) (lf 16577847527) (lf 16577847527)) (lf 3309881)) (node (node (lf 95119098552453) (lf 1135023662652096540) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 117661971939392) (lf 15503909063) (lf 15503909063)) (node (lf 860241) (lf 82469278122006) (lf 860241) (lf 860241)) (lf 3449251)) (node (node (lf 59926403964941) (lf 1144026463994478622) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 85221547048972) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 9076897092324469669996) (lf 2039929) (lf 2039929)) (lf 783718697226534947))) (node (node (node (lf 10134610055) (lf 136347495456832) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796951) (lf 9150404810258172526636) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990885) (lf 138001863180344) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 12147925139) (lf 783720896249823260) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 1135002771931267118) (lf 16980091061) (lf 16980091061)) (node (lf 1117020816129425576) (lf 1062977065811017832) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162439)) (node (node (lf 100617059377319) (lf 1134999473395925022) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663115) (lf 1135024767532761164) (lf 1663115) (lf 1663115)) (node (lf 139104664576213) (lf 1107975676206120996) (lf 139104664576213) (lf 139104664576213)) (lf 116559171977283)) (node (node (lf 8707709974640019669132) (lf 6641602578033813061672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951430) (lf 1062934733740933134) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775554793) (lf 1134999476013858856)))) (node (node (node (node (lf 90119) (lf 1144008871808360492) (lf 90119) (lf 90119)) (node (lf 385069) (lf 819747497601056808) (lf 385069) (lf 385069)) (node (lf 1827019) (lf 137998776074262) (lf 1827019) (lf 1827019)) (lf 141304224719037)) (node (node (lf 7453250302387237781643) (lf 1135023662652096579) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 117659287683116) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 237595) (lf 1144009971319816220) (lf 237595) (lf 237595)) (node (lf 614467) (lf 954862083492184116) (lf 614467) (lf 614467)) (node (lf 139104127590573) (lf 140753998405750) (lf 139104127590573) (lf 139104127590573)) (lf 3539291)) (node (node (lf 2751782921) (lf 1135002771930857502) (lf 2751782921) (lf 2751782921)) (node (lf 8707854107422429315212) (lf 137999849668616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69827109511283) (lf 140753058463800) (lf 69827109511283) (lf 69827109511283)) (lf 10939531292))) (node (node (node (lf 7158066364012550996100) (lf 117659825102900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 117659019247656) (lf 16308936883) (lf 16308936883)) (node (lf 8389369933) (lf 90170356072484) (lf 8389369933) (lf 8389369933)) (lf 9445881521099734106334)) (node (node (lf 1171471) (lf 1144050653250650179) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 7822239238048180518958) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 1062958374113345606) (lf 7986815079) (lf 7986815079)) (lf 3195179)) (node (node (lf 352291) (lf 14361821212) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 954863183003811894) (lf 14295801989) (lf 14295801989)) (node (lf 140203773452463) (lf 9076861010750892507148) (lf 140203773452463) (lf 140203773452463)) (lf 3342697)) (node (node (lf 15570641060) (lf 112155286831134) (lf 15570641060) (lf 15570641060)) (node (lf 16309199059) (lf 138004682096648) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421687) (lf 1071986461069115472) (lf 140204310421687) (lf 140204310421687)) (lf 112155286855710))) (node (node (node (lf 13221798021) (lf 1135007172595253302) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 9297942734051098345516) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585320401323098192) (lf 137999850012710) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227907)) (node (node (lf 3422740499) (lf 774711497837576220) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 130852286480464) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 99517413499013) (lf 139652339056668) (lf 99517413499013) (lf 99517413499013)) (node (lf 1622212) (lf 1144030862041055296) (lf 1622212) (lf 1622212)) (node (lf 16309182643) (lf 747687703466000420) (lf 16309182643) (lf 16309182643)) (lf 3391869)) (node (node (lf 59926403915789) (lf 1135023662652096542) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 1062934733606715404) (lf 134705007206549) (lf 134705007206549)) (lf 66528440295513) (lf 819747502097350696))) (node (node (node (lf 13355901063) (lf 139648916504640) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 954857684640202796) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990887) (lf 16844980280) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 14295408773) (lf 918828887084204060) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 9372080992216517935150) (lf 4362592303) (lf 4362592303)) (node (lf 7449960491) (lf 1099005862830047336) (lf 7449960491) (lf 7449960491)) (lf 3342663)) (node (node (lf 127005875314855) (lf 94562295316510) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 1117009263874277460) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028053) (lf 1044926379994841126) (lf 139104933028053) (lf 139104933028053)) (lf 94568939094044)) (node (node (lf 7449468971) (lf 9297933724652820332584) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553853078) (lf 1130493676355878932) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140754200477940) (lf 878297596391964716)))) (node (node (node (node (lf 548883) (lf 95663954616366) (lf 548883) (lf 548883)) (node (lf 4362444841) (lf 117659018985512) (lf 4362444841) (lf 4362444841)) (node (lf 2056403) (lf 1062934734277804054) (lf 2056403) (lf 2056403)) (lf 9445872513900345131228)) (node (node (lf 24740957888517) (lf 136353804738680) (lf 24740957888517) (lf 24740957888517)) (node (lf 66524279136297) (lf 1116987273641721900) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 1098986071620747332) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 10478020865789331144716) (lf 98962489376796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1135006070466150452) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 140748494503944) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3440993)) (node (node (lf 57727112241161) (lf 918833285130780702) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040845511) (lf 107760394469384) (lf 16040845511) (lf 16040845511)) (node (lf 113039213253971786519593014) (lf 140753863868472) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 138549404860444))) (node (node (node (lf 2483101701) (lf 1116991674574110772) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 1144006672785342504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353237) (lf 1071946881670430756) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 1215997189164187654) (lf 94560953024540) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056381) (lf 9297978763947629002798) (lf 2056381) (lf 2056381)) (node (lf 7449927719) (lf 1107994370387132486) (lf 7449927719) (lf 7449927719)) (lf 3309873)) (node (node (lf 1400995) (lf 139646432968732) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1135007169977778230) (lf 1630279) (lf 1630279)) (node (lf 7449976913) (lf 6125057704176870785044) (lf 7449976913) (lf 7449976913)) (lf 3228021)) (node (node (lf 11745468587) (lf 136347495432222) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 17180876808) (lf 16309182611) (lf 16309182611)) (node (lf 140204310192311) (lf 1108013059601662040) (lf 140204310192311) (lf 140204310192311)) (lf 14361845790))) (node (node (node (lf 2617319431) (lf 116553870213155) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 963869287846936620) (lf 134702322458773) (lf 134702322458773)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 92363272028188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 9150539919346505515054) (lf 8389140541) (lf 8389140541)) (node (lf 13282196222757368004648) (lf 138005219033168) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)) (node (node (lf 8412490009117514285188) (lf 1144052852273938460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1900740) (lf 139652339056704) (lf 1900740) (lf 1900740)) (node (lf 68727597867061) (lf 140748494667812) (lf 68727597867061) (lf 68727597867061)) (lf 3539325)) (node (node (lf 103915460010125) (lf 139652339056670) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 1107970729880502284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 66528306077753) (lf 918826688061136936))) (node (node (node (lf 145136138895364) (lf 112161125564492) (lf 145136138895364) (lf 145136138895364)) (node (lf 93696104730989123407855638) (lf 1135001672419377196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 138004547862584) (lf 1925283) (lf 1925283)) (lf 3244303)) (node (node (lf 1237015) (lf 1116987273641295900) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 9297978767246163886132) (lf 4228309023) (lf 4228309023)) (node (lf 16040943819) (lf 1130538761970434152) (lf 16040943819) (lf 16040943819)) (lf 3457357)) (node (node (lf 127005338427527) (lf 94564442800158) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947140) (lf 138552827412576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641074869) (lf 9076861025044543668262) (lf 136905641074869) (lf 136905641074869)) (lf 107214061027356)) (node (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 778333) (lf 882790749048438804) (lf 778333) (lf 778333)) (lf 1024123) (lf 94568939257900)))) (node (node (node (node (lf 1335429) (lf 1144009971319816227) (lf 1335429) (lf 1335429)) (node (lf 1369129474180087848) (lf 7822338313941447966760) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9224371956932425629850) (lf 90170355810340) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 11610988683) (lf 136347495694371) (lf 11610988683) (lf 11610988683)) (node (lf 66524816023593) (lf 9372062976718496792620) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676933) (lf 140750642962500) (lf 15906676933) (lf 15906676933)) (lf 3227941)) (node (node (lf 10551816850382935736334) (lf 918834384642424860) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 55531042021381) (lf 954863182198341686) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 140748628738056) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 3825541129) (lf 1135006070465789982) (lf 3825541129) (lf 3825541129)) (node (lf 130856783528134) (lf 10402529288) (lf 130856783528134) (lf 130856783528134)) (node (lf 136905775538359) (lf 9076861041537218084932) (lf 136905775538359) (lf 136905775538359)) (lf 92369915805726))) (node (node (node (lf 4630618117) (lf 1144013269854871604) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 6641611587432091074604) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523603999) (lf 140748495478820) (lf 8523603999) (lf 8523603999)) (lf 141304291885304)) (node (node (lf 1171591) (lf 4295213084) (lf 1171591) (lf 1171591)) (node (lf 2056383) (lf 95663954591790) (lf 2056383) (lf 2056383)) (node (lf 16040927463) (lf 140750776918086) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 1117004865827602460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1761479) (lf 112156629106752) (lf 1761479) (lf 1761479)) (node (lf 909393) (lf 1098959680724205588) (lf 909393) (lf 909393)) (lf 3252619)) (node (node (lf 15772016811) (lf 117661435002910) (lf 15772016811) (lf 15772016811)) (node (lf 64327135158293) (lf 747682759690207244) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968232630) (lf 9076861061328427384936) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 138549404860446))) (node (node (node (lf 4764852231) (lf 6442975267) (lf 4764852231) (lf 4764852231)) (node (lf 1098977826827436180) (lf 7527091331768779194412) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 548899) (lf 1107976778201088038) (lf 548899) (lf 548899)) (lf 3383707)) (node (node (lf 29139004465157) (lf 92365419511836) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094009373) (lf 1117010367009980462) (lf 4094009373) (lf 4094009373)) (node (lf 16712016101) (lf 129752774836312) (lf 16712016101) (lf 16712016101)) (lf 3195205)) (node (node (lf 30239724216359) (lf 92363272028190) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679563) (lf 1135043453861691456) (lf 1679563) (lf 1679563)) (node (lf 112434528969722038816768052) (lf 1044925280483409956) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3441023)) (node (node (lf 846771849111306380) (lf 1135043453861691422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164807) (lf 85221681070094) (lf 135804116164807) (lf 135804116164807)) (lf 13872496543863466164280) (lf 92365419511843))) (node (node (node (lf 145138219294724) (lf 1135019264605519939) (lf 145138219294724) (lf 145138219294724)) (node (lf 135802505322663) (lf 918828888426643500) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 138005219033144) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 12282159251) (lf 819750793317302300) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 117659824291892) (lf 8523341855) (lf 8523341855)) (node (lf 8389501005) (lf 1130537662727225452) (lf 8389501005) (lf 8389501005)) (lf 3424597)) (node (node (lf 8486285992611741450374) (lf 810743593928343582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1144052852273938528) (lf 112713566560397) (lf 112713566560397)) (node (lf 134705544077493) (lf 5906235448) (lf 134705544077493) (lf 134705544077493)) (lf 100060054863900)) (node (node (lf 131403384938639) (lf 9371729708147047514152) (lf 131403384938639) (lf 131403384938639)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315)) (lf 2056435) (lf 954857689941966892))))) (node (node (node (node (node (lf 90117) (lf 1135001675037114412) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 9297969753449839362088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (lf 114852565098911132447113276)) (node (node (lf 5033287691) (lf 116554675683395) (lf 5033287691) (lf 5033287691)) (node (lf 1107986125593821334) (lf 954857685445673004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693637) (lf 138001863278660) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 963870385950048390) (lf 95663954444316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 963882482523537460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139104127639725) (lf 1130538762373087342) (lf 139104127639725) (lf 139104127639725)) (lf 3359067)) (node (node (lf 31338833174565) (lf 117659421491230) (lf 31338833174565) (lf 31338833174565)) (node (lf 990904631520952460) (lf 90170355646472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298262528114529304756) (lf 17180590136) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 116553870237724))) (node (node (node (lf 1204363) (lf 98960543318068) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 9371864816135868874792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (lf 115457101795695841518534718)) (node (node (lf 13758734477) (lf 139646433230915) (lf 13758734477) (lf 13758734477)) (node (lf 1007679) (lf 9297969756748374245422) (lf 1007679) (lf 1007679)) (node (lf 9003074085041038983332) (lf 138001997561926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 1335331) (lf 1144014369366392860) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 1144014369366474806) (lf 15369609413) (lf 15369609413)) (node (lf 140203773485231) (lf 140753058463752) (lf 140203773485231) (lf 140203773485231)) (lf 3211625)) (node (node (lf 11342758052) (lf 1116992771199516702) (lf 11342758052) (lf 11342758052)) (node (lf 1071978770662473870) (lf 138004279394312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905775440055) (lf 17180590160) (lf 136905775440055) (lf 136905775440055)) (lf 100066497314846))) (node (node (node (lf 13221601413) (lf 100066497658934) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337380) (lf 963865989312004140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585320401457348696) (lf 891803996086911014) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075)) (node (node (lf 1163404) (lf 136347495153692) (lf 1163404) (lf 1163404)) (node (lf 2056363) (lf 963882482120884270) (lf 2056363) (lf 2056363)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 125905692598437) (lf 14362083356) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 116554675683392) (lf 14430036103) (lf 14430036103)) (node (lf 16577896691) (lf 140747555143702) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 3020201997) (lf 117661971939358) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726248130400632900) (lf 85221547114508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393833) (lf 1153056760375722092) (lf 66528440393833) (lf 66528440393833)) (lf 783718705078321192))) (node (node (node (lf 11208351879) (lf 138546787123235) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 9297978762848117375020) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876163) (lf 108862053597240) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 14295408787) (lf 810742494416699420) (lf 14295408787) (lf 14295408787)) (node (lf 16980091053) (lf 1144009971320225838) (lf 16980091053) (lf 16980091053)) (node (lf 7449976939) (lf 1130533264412213352) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 96218610196615) (lf 783720896249823262) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 1117004865827766348) (lf 1679437) (lf 1679437)) (node (lf 139104664576181) (lf 140748494864420) (lf 139104664576181) (lf 139104664576181)) (lf 10938990620)) (node (node (lf 1062952877763625100) (lf 7527046293573482151976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999917328870719638) (lf 1107970730014720014) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956300009) (lf 1144006672785104936)))) (node (node (node (node (lf 155655) (lf 95668450885678) (lf 155655) (lf 155655)) (node (lf 4362461225) (lf 9297978760649094119464) (lf 4362461225) (lf 4362461225)) (node (lf 2056415) (lf 891797948437413910) (lf 2056415) (lf 2056415)) (lf 141304224653501)) (node (node (lf 1155085) (lf 1144030862041055299) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 1117010366875762732) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 253979) (lf 98960341893148) (lf 253979) (lf 253979)) (node (lf 680003) (lf 117659824554036) (lf 680003) (lf 680003)) (node (lf 130307497500845) (lf 747680004065902600) (lf 130307497500845) (lf 130307497500845)) (lf 3318163)) (node (node (lf 7046766631) (lf 1144009971319816222) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097415308) (lf 10402332680) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69827109511223) (lf 1108015258624950328) (lf 69827109511223) (lf 69827109511223)) (lf 6442999836))) (node (node (node (lf 1089541) (lf 117659824316468) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 1117010366607327272) (lf 12282388627) (lf 12282388627)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (lf 9445881521099734106302)) (node (node (lf 25840603750411) (lf 1144050657881211000) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548467) (lf 963870387492798510) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 1071965573368102982) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 417827) (lf 6442975260) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 117659958771766) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911023) (lf 738668409583337486) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 1400875) (lf 116553870213150) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 134150821412872) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 1108015258624950352) (lf 135805995245751) (lf 135805995245751)) (lf 112163272884254))) (node (node (node (lf 1105927) (lf 112155286831139) (lf 1105927) (lf 1105927)) (node (lf 103915996881045) (lf 9371729710346070769708) (lf 103915996881045) (lf 103915996881045)) (node (lf 843877) (lf 137999850078246) (lf 843877) (lf 843877)) (lf 3260675)) (node (node (lf 10134659219) (lf 783718697226534940) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 9371864819434403758126) (lf 4362575925) (lf 4362575925)) (node (lf 15503777959) (lf 138004682096720) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 125906229502117) (lf 136347495694364) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570878660) (lf 14362083392) (lf 15570878660) (lf 15570878660)) (node (lf 9224480056519836713138) (lf 9002758795676143108132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479)) (node (node (lf 95119232770189) (lf 1144030862041055262) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 1071941932861472780) (lf 134704470204565) (lf 134704470204565)) (lf 66528440295481) (lf 92369916002344))) (node (node (node (lf 13356032135) (lf 139646432993344) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 117659287420972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892547) (lf 10402594872) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 14295670933) (lf 954857684640038940) (lf 14295670933) (lf 14295670933)) (node (lf 4362592287) (lf 7527091336166825705524) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235)) (lf 3195211)) (node (node (lf 127004935774343) (lf 918828887084204062) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388872717) (lf 1135023662652194900) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 1098969576328593446) (lf 139104933028021) (lf 139104933028021)) (lf 94562496643100)) (node (node (lf 3154436111) (lf 9371720700947792756776) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905708437736) (lf 810742501865848876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116988373152940067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 368681) (lf 92365419708456) (lf 368681) (lf 368681)) (node (lf 1728667) (lf 1130534358420930582) (lf 1728667) (lf 1728667)) (lf 9445872513900345131196)) (node (node (lf 42333143932933) (lf 138552827732092) (lf 42333143932933) (lf 42333143932933)) (node (lf 35737953542185) (lf 1135001672419639340) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 1135006070465789980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 1144013269855109172) (lf 1728707) (lf 1728707)) (node (lf 1067481769849749676) (lf 91263223513096) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473761)) (node (node (lf 3825541157) (lf 117659824193566) (lf 3825541157) (lf 3825541157)) (node (lf 14966907023) (lf 108862053597192) (lf 14966907023) (lf 14966907023)) (node (lf 13798705064518622167094) (lf 140753998102584) (lf 13798705064518622167094) (lf 13798705064518622167094)) (lf 138546787147804))) (node (node (node (lf 4630585349) (lf 1135006073083625524) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 9298275998224501112872) (lf 1482805) (lf 1482805)) (node (lf 16980353229) (lf 1098968479434702884) (lf 16980353229) (lf 16980353229)) (lf 141304359002361)) (node (node (lf 11745222795) (lf 95660598870044) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 918829986595995694) (lf 1564851) (lf 1564851)) (node (lf 7986798663) (lf 1107994368239648838) (lf 7986798663) (lf 7986798663)) (lf 3195187)) (node (node (lf 1466531) (lf 954875276826345500) (lf 1466531) (lf 1466531)) (node (lf 179225160597510) (lf 1144014369366736950) (lf 179225160597510) (lf 179225160597510)) (node (lf 909421) (lf 738671708118220820) (lf 909421) (lf 909421)) (lf 3277173)) (node (node (lf 11611234443) (lf 138546787123230) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 17181925384) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 1108015258624950360) (lf 135805189939383) (lf 135805189939383)) (lf 6442999838))) (node (node (node (lf 4764803079) (lf 116553870237760) (lf 4764803079) (lf 4764803079)) (node (lf 846776247694688404) (lf 810742497369554988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 843843) (lf 1130533259983028262) (lf 843843) (lf 843843)) (lf 3449251)) (node (node (lf 1220629) (lf 918826688060915740) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 16712016103) (lf 17181139024) (lf 16712016103) (lf 16712016103)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 774711497837576222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 136347495694400) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 882795692287361060) (lf 66528305913909) (lf 66528305913909)) (lf 3359103)) (node (node (lf 130304812884133) (lf 136347495694366) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098995421161226388) (lf 140747891376140) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528305946681) (lf 918841537642201128))) (node (node (node (lf 1188972292462395396) (lf 112156629106755) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 100617327796375) (lf 1144008871808335916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 130852286480440) (lf 1990851) (lf 1990851)) (lf 3326223)) (node (node (lf 30238650327059) (lf 1135001672419213340) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 9224444023324234301610) (lf 140753058619496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125)) (node (node (lf 127005875298439) (lf 1116987273641295902) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827885064449117683724) (lf 139652339056736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104664461525) (lf 1153051258119880742) (lf 139104664461525) (lf 139104664461525)) (lf 98966985670684)) (node (node (lf 131403384971431) (lf 963865989043568680) (lf 131403384971431) (lf 131403384971431)) (node (lf 761931) (lf 891797948303196180) (lf 761931) (lf 761931)) (lf 1040507) (lf 918828892922937388)))) (node (node (node (node (lf 1597573) (lf 819754099167117364) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 963882481718231080) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 137999715598372) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 13758472331) (lf 136347495694403) (lf 13758472331) (lf 13758472331)) (node (lf 11511308765289750364200) (lf 9372080991117006307372) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15906676901) (lf 140750642700356) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 10551960965571011592206) (lf 117659958427676) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953868503918561476612) (lf 117659958509622) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8523735147) (lf 127550328602632) (lf 8523735147) (lf 8523735147)) (lf 3162467)) (node (node (lf 7046897705) (lf 1144013269854748702) (lf 7046897705) (lf 7046897705)) (node (lf 122059348295822) (lf 16844980232) (lf 122059348295822) (lf 122059348295822)) (node (lf 140204444672231) (lf 140750776631366) (lf 140204444672231) (lf 140204444672231)) (lf 95660598911006))) (node (node (node (lf 4630683653) (lf 100060054945846) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 6715398563727063498796) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 91269867438118) (lf 1827031) (lf 1827031)) (lf 17249059068)) (node (node (lf 1433743) (lf 112155286552604) (lf 1433743) (lf 1433743)) (node (lf 1466539) (lf 1116988373153087534) (lf 1466539) (lf 1466539)) (node (lf 16577798375) (lf 140754334302278) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 1135019264605519900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1892551) (lf 1117004865827602496) (lf 1892551) (lf 1892551)) (node (lf 7315726417) (lf 9076861015148939018260) (lf 7315726417) (lf 7315726417)) (lf 3277175)) (node (node (lf 15771984011) (lf 112156629106718) (lf 15771984011) (lf 15771984011)) (node (lf 64327403610181) (lf 85221546852364) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 9076897090125446414440) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 138546787147806))) (node (node (node (lf 2617434119) (lf 10939531328) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 7822239236948668891180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 46731190509573) (lf 1116985074618007580) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389107757) (lf 1135024765519495214) (lf 8389107757) (lf 8389107757)) (node (lf 136904835899561) (lf 138004547862616) (lf 136904835899561) (lf 136904835899561)) (lf 3227973)) (node (node (lf 88858040197222780681601030) (lf 918826688060915742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 1144050653250650176) (lf 15772262603) (lf 15772262603)) (node (lf 139104933028083) (lf 1062939679261327396) (lf 139104933028083) (lf 139104933028083)) (lf 3506559)) (node (node (lf 1062952877763674276) (lf 1144050653250650142) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543863466033208) (lf 92369916264488))) (node (node (node (lf 1138699) (lf 1144026463994478659) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 9150503889449974857772) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 14429642899) (lf 95661806960668) (lf 14429642899) (lf 14429642899)) (node (lf 12819292335) (lf 98962489475124) (lf 12819292335) (lf 12819292335)) (node (lf 8389500973) (lf 1108015261108060268) (lf 8389500973) (lf 8389500973)) (lf 3539285)) (node (node (lf 8486322021408760414342) (lf 819750793317302302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629957) (lf 85221546491912) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298276040563618513108) (lf 17180524600) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 10939269148)) (node (node (lf 855780147877691534) (lf 6715425583125804515368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608356753915930) (lf 1130531059751780372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056427) (lf 94564442988588))))) (node (node (node (node (node (lf 155653) (lf 1135014320024813612) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 9371756729744811786280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587)) (lf 141304224719085)) (node (node (lf 9597722763) (lf 1117009266760155220) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220062870) (lf 9150539918246993887276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315693605) (lf 107762542116932) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 1237141) (lf 1116988373152940060) (lf 1237141) (lf 1237141)) (node (lf 565315) (lf 918833286473154612) (lf 565315) (lf 565315)) (node (lf 130307900154029) (lf 140753461534830) (lf 130307900154029) (lf 130307900154029)) (lf 3391835)) (node (node (lf 22542605918217) (lf 95663954444318) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 137999715434504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298276040562678857908) (lf 1099005860212703288) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 14362632220))) (node (node (node (lf 1335435) (lf 918833290969448500) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 9298113868637915480104) (lf 12282405043) (lf 12282405043)) (node (lf 8389369941) (lf 90170356006948) (lf 8389369941) (lf 8389369941)) (lf 141304358953199)) (node (node (lf 112711552835717) (lf 1135043456478969976) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007667) (lf 819750793988456494) (lf 1007667) (lf 1007667)) (node (lf 1892455) (lf 1044943975603830854) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 303139) (lf 112155286831132) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 918834385984782390) (lf 13758931077) (lf 13758931077)) (node (lf 16040943791) (lf 1108015258624950280) (lf 16040943791) (lf 16040943791)) (lf 3260777)) (node (node (lf 127554691580068) (lf 1135007169977434142) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223437) (lf 129752774836232) (lf 6510223437) (lf 6510223437)) (node (lf 136905775308983) (lf 1062977062656868432) (lf 136905775308983) (lf 136905775308983)) (lf 100060054863902))) (node (node (node (lf 11074183301) (lf 100062001127478) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 783720899605282860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401457348688) (lf 1130512369261789222) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 1204243) (lf 138546786844700) (lf 1204243) (lf 1204243)) (node (lf 2056347) (lf 918829987938271278) (lf 2056347) (lf 2056347)) (node (lf 16040911015) (lf 129752774836304) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 99517145063557) (lf 136353804124188) (lf 99517145063557) (lf 99517145063557)) (node (lf 15637995717) (lf 1117009263874179136) (lf 15637995717) (lf 15637995717)) (node (lf 16577880275) (lf 9076861016248450646038) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 7315234853) (lf 116554675683358) (lf 7315234853) (lf 7315234853)) (node (lf 102762089264516544363790356) (lf 1044920335097200652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393817) (lf 1153056760509939822) (lf 66528440393817) (lf 66528440393817)) (lf 878297596123529256))) (node (node (node (lf 13355835527) (lf 138549404860480) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 9371765739143089799212) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876131) (lf 138001997414456) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 117110136283283) (lf 819749693805658140) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 1071984265065775208) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 127005338443943) (lf 810742494416699422) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162635) (lf 1135019264605683788) (lf 59928820162635) (lf 59928820162635)) (node (lf 134706483601589) (lf 9076861023945032040484) (lf 134706483601589) (lf 134706483601589)) (lf 4496539676)) (node (node (lf 1433647) (lf 774711501327269928) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 140747891392526) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283625) (lf 783720896249823267)))) (node (node (node (node (lf 548871) (lf 918841538044854318) (lf 548871) (lf 548871)) (node (lf 385065) (lf 9371765736944066543656) (lf 385065) (lf 385065)) (node (lf 1826971) (lf 1130512368188047382) (lf 1826971) (lf 1826971)) (lf 139104664527069)) (node (node (lf 24740957888523) (lf 14362083395) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558569) (lf 1135024765385277484) (lf 35737953558569) (lf 35737953558569)) (node (lf 107598678076773038304034852) (lf 1130533261996294212) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359007)) (node (node (lf 1269907) (lf 918833285130780700) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 1117010367412633652) (lf 1614019) (lf 1614019)) (node (lf 139104127393965) (lf 891795194289242120) (lf 139104127393965) (lf 139104127393965)) (lf 3375457)) (node (node (lf 31338833174537) (lf 819754091852234782) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040681671) (lf 16844783624) (lf 16040681671) (lf 16040681671)) (node (lf 69826975260727) (lf 140753461166136) (lf 69826975260727) (lf 69826975260727)) (lf 136350381572124))) (node (node (node (lf 872488965) (lf 98966986031156) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 1116985074618466344) (lf 16308953267) (lf 16308953267)) (node (lf 8389369885) (lf 1130531060825522212) (lf 8389369885) (lf 8389369885)) (lf 9445881521099733975230)) (node (node (lf 25840603750407) (lf 1144052852273938499) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548459) (lf 819750796135940142) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535)) (lf 3211569)) (node (node (lf 1351843) (lf 136347495432220) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1144031965311123510) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718383) (lf 140747018272782) (lf 17114718383) (lf 17114718383)) (lf 3482023)) (node (node (lf 3020251147) (lf 14361821214) (lf 3020251147) (lf 3020251147)) (node (lf 16309215443) (lf 138005219033096) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 140753998102608) (lf 140204310323415) (lf 140204310323415)) (lf 116559171977246))) (node (node (node (lf 1006706695) (lf 112161125400640) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 810742495222071340) (lf 134702859460773) (lf 134702859460773)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 14161191059) (lf 810740295393411100) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 963886880167460910) (lf 4362575917) (lf 4362575917)) (node (lf 1908841) (lf 134150821412944) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 125905692565637) (lf 138546787385372) (lf 125905692565637) (lf 125905692565637)) (node (lf 15570878660) (lf 136353804124224) (lf 15570878660) (lf 15570878660)) (node (lf 2007157) (lf 1153012775078117412) (lf 2007157) (lf 2007157)) (lf 3441021)) (node (node (lf 130303739125925) (lf 14362083358) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364932) (lf 1130534357749841932) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528440164409) (lf 918826688060915747))) (node (node (node (lf 891803995751956615) (lf 117661435002947) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93694038668630720082395158) (lf 94564442964012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892515) (lf 138004279394360) (lf 1892515) (lf 1892515)) (lf 3162383)) (node (node (lf 117110136283269) (lf 117659287257116) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523358271) (lf 819754094670823476) (lf 8523358271) (lf 8523358271)) (node (lf 15906726091) (lf 1108013062084804712) (lf 15906726091) (lf 15906726091)) (lf 3342667)) (node (node (lf 100617059360903) (lf 954857684640038942) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 1144030862041153620) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641205973) (lf 140748628885542) (lf 136905641205973) (lf 136905641205973)) (lf 95668450738204)) (node (node (lf 7449468967) (lf 6715398561528040243240) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1130494775867523092) (lf 66526963769429) (lf 66526963769429)) (lf 140754200477928) (lf 819749693805658147)))) (node (node (node (node (lf 1106053) (lf 1116988373153112110) (lf 1106053) (lf 1106053)) (node (lf 532525) (lf 1134999473396121640) (lf 532525) (lf 532525)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (lf 9445872513900345000124)) (node (node (lf 42334217805837) (lf 138552827412547) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023605) (lf 1144008871808598060) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241445) (lf 1107993270875504708) (lf 15638241445) (lf 15638241445)) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 1144013269854748700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 1135037413930401964) (lf 891803990382395400) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490145)) (node (node (lf 2751766537) (lf 98962489376798) (lf 2751766537) (lf 2751766537)) (node (lf 16040648847) (lf 108859906113544) (lf 16040648847) (lf 16040648847)) (node (lf 140204444672243) (lf 891820484265033796) (lf 140204444672243) (lf 140204444672243)) (lf 139648916504604))) (node (node (node (lf 1409392645) (lf 1135006070465912884) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 9372062974519473537064) (lf 31339638579221) (lf 31339638579221)) (node (lf 8523620447) (lf 1130537657895387172) (lf 8523620447) (lf 8523620447)) (lf 141304291885304)) (node (node (lf 1171595) (lf 98959536406556) (lf 1171595) (lf 1171595)) (node (lf 1564843) (lf 954858784151830574) (lf 1564843) (lf 1564843)) (node (lf 7986798631) (lf 1130538759688732742) (lf 7986798631) (lf 7986798631)) (lf 3391797)) (node (node (lf 1351717) (lf 117661435002908) (lf 1351717) (lf 1351717)) (node (lf 1468229558381068294) (lf 954875276826345536) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449944145) (lf 747678905762365460) (lf 7449944145) (lf 7449944145)) (lf 3342709)) (node (node (lf 15772000427) (lf 139646432968734) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610195) (lf 698136016963354636) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372063017957968363734) (lf 1108019656671527000) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 136350381572126))) (node (node (node (lf 1543626759) (lf 14361821219) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 9297969755648862617644) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 876611) (lf 1071947981182058534) (lf 876611) (lf 876611)) (lf 3514795)) (node (node (lf 29139004465171) (lf 954855485616750620) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 136904835915945) (lf 17180876880) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 783718697226534942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996939) (lf 138546787385408) (lf 5167996939) (lf 5167996939)) (node (lf 68727329169461) (lf 891802891542118436) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 130303739076749) (lf 138546787385374) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66527500640313) (lf 954870334661230632))) (node (node (node (lf 1188972292462395396) (lf 112163273048140) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 135801968418983) (lf 7822338316140471222316) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 138004682096696) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 30238650327047) (lf 1144008871808172060) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228243487) (lf 918833285130879028) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613)) (lf 3539277)) (node (node (lf 6715398561535624495238) (lf 1135001672419213342) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 1135043453861691488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461493) (lf 140750642249784) (lf 139104664461493) (lf 139104664461493)) (lf 98960543219740)) (node (node (lf 105015105872015) (lf 783718700582027304) (lf 105015105872015) (lf 105015105872015)) (node (lf 1007709) (lf 85222083919892) (lf 1007709) (lf 1007709)) (lf 2072827) (lf 918841537910636588)))) (node (node (node (node (lf 1138823) (lf 819754092724666420) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 918826689403387944) (lf 3691421747) (lf 3691421747)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529086)) (node (node (lf 112711552835723) (lf 138546787385379) (lf 112711552835723) (lf 112711552835723)) (node (lf 516157) (lf 810743594733699118) (lf 516157) (lf 516157)) (node (lf 16443547845) (lf 108862053679174) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 10551960982613777399830) (lf 100062001020956) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512599404548) (lf 100062001102902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523735143) (lf 17180327944) (lf 8523735143) (lf 8523735143)) (lf 3195235)) (node (node (lf 7046766601) (lf 100059853537310) (lf 7046766601) (lf 7046766601)) (node (lf 130855441318030) (lf 10402594824) (lf 130855441318030) (lf 130855441318030)) (node (lf 140204444672215) (lf 9076861042636729712710) (lf 140204444672215) (lf 140204444672215)) (lf 95662008287262))) (node (node (node (lf 4630814725) (lf 117659958534198) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 783720897457799212) (lf 64325255864341) (lf 64325255864341)) (node (lf 17114587351) (lf 137999849816102) (lf 17114587351) (lf 17114587351)) (lf 17249059064)) (node (node (lf 11745222795) (lf 116553869934620) (lf 11745222795) (lf 11745222795)) (node (lf 1466523) (lf 1135002771931004974) (lf 1466523) (lf 1466523)) (node (lf 15638257863) (lf 10402594896) (lf 15638257863) (lf 15638257863)) (lf 3178809)) (node (node (lf 88255274414891845003001860) (lf 1144026463994478620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630343) (lf 1135019264605519936) (lf 1630343) (lf 1630343)) (node (lf 893033) (lf 738672807629848598) (lf 893033) (lf 893033)) (lf 3342711)) (node (node (lf 1417261) (lf 1117004865827602462) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 882790748511567884) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957162926262) (lf 1153056760107286632) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 139646432993310))) (node (node (node (lf 4764917767) (lf 6442999872) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675319459988) (lf 963870387358580780) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1892581) (lf 140748629696550) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 46732801187861) (lf 1134999473395925020) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 1144031964774252590) (lf 8389107741) (lf 8389107741)) (node (lf 15638241449) (lf 130852286480472) (lf 15638241449) (lf 15638241449)) (lf 3293509)) (node (node (lf 88859811084653856798556166) (lf 92365419511838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1144052852273938496) (lf 13758980235) (lf 13758980235)) (node (lf 136905641320661) (lf 1071946878650286116) (lf 136905641320661) (lf 136905641320661)) (lf 3539327)) (node (node (lf 1062944631225090188) (lf 1144052852273938462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 85221681266702) (lf 135804653068439) (lf 135804653068439)) (lf 13872496543862660726840) (lf 92365419733032))) (node (node (node (lf 1006739467) (lf 1144026468625399884) (lf 1006739467) (lf 1006739467)) (node (lf 855784546461073558) (lf 9298077842039919706156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258181) (lf 891820486613844036) (lf 7047258181) (lf 7047258181)) (lf 3277079)) (node (node (lf 12282159239) (lf 918829986595848220) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 1116991671687970868) (lf 17114325175) (lf 17114325175)) (node (lf 7315497005) (lf 1130538762238869612) (lf 7315497005) (lf 7315497005)) (lf 3211609)) (node (node (lf 8486322024707295297670) (lf 95661806960670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 85221680726024) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618513076) (lf 127550328864824) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 4496818204)) (node (node (lf 1071961176664260774) (lf 810740296198815784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037)) (lf 2072701) (lf 1116987273641295907))))) (node (node (node (node (node (lf 548869) (lf 1144008871808172067) (lf 548869) (lf 548869)) (node (lf 4362461229) (lf 7527091329569755938856) (lf 4362461229) (lf 4362461229)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (lf 141304224719069)) (node (node (lf 13624254603) (lf 1135023665269669972) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 1228948) (lf 1135002771930857500) (lf 1228948) (lf 1228948)) (node (lf 581699) (lf 9150503893848021368884) (lf 581699) (lf 581699)) (node (lf 139104127590605) (lf 140753863925876) (lf 139104127590605) (lf 139104127590605)) (lf 3490139)) (node (node (lf 3825541159) (lf 1116988373152940062) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472097464460) (lf 91269867290632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 1108013059601662008) (lf 2023543) (lf 2023543)) (lf 14361845788))) (node (node (node (lf 1335443) (lf 954862087988478004) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 9371900844932887904296) (lf 12148170899) (lf 12148170899)) (node (lf 6241820701) (lf 137999715794980) (lf 6241820701) (lf 6241820701)) (lf 141304358953151)) (node (node (lf 918828891447050372) (lf 1135043453861691459) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558540946620442) (lf 7527091332868290822190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167)) (lf 3162411)) (node (node (lf 319523) (lf 116553870213148) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 9150503894947532996662) (lf 15369674949) (lf 15369674949)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439)) (lf 3309929)) (node (node (lf 15570641062) (lf 1144014369366392862) (lf 15570641062) (lf 15570641062)) (node (lf 14430150867) (lf 130852286480392) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 1071984262045827152) (lf 140204310421719) (lf 140204310421719)) (lf 4496818206))) (node (node (node (lf 13221666949) (lf 1116992771199623222) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 9150368781461153497132) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457315920) (lf 91269867634726) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847)) (node (node (lf 1543675923) (lf 139646432690204) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 9150503890549486485550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577781959) (lf 138004547862608) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 125906229469349) (lf 138552827412508) (lf 125906229469349) (lf 125906229469349)) (node (lf 15570878660) (lf 1135023662652096576) (lf 15570878660) (lf 15570878660)) (node (lf 16577880243) (lf 747687701855387684) (lf 16577880243) (lf 16577880243)) (lf 3375485)) (node (node (lf 7315234829) (lf 1117009263874179102) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393785) (lf 810740302842593320))) (node (node (node (lf 11208417415) (lf 139646432968739) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 918828887084367916) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925351) (lf 10402529336) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 12147925125) (lf 94562295316508) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 9372062977818008420398) (lf 4362592311) (lf 4362592311)) (node (lf 7315742763) (lf 1130534363923857512) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 100616656707719) (lf 819749693805658142) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710733) (lf 1144026463994642508) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 91265371144230) (lf 139104933028069) (lf 139104933028069)) (lf 92369915805724)) (node (node (lf 3154468879) (lf 9150359772062875484200) (lf 3154468879) (lf 3154468879)) (node (lf 1108003719927611542) (lf 738675560972320788) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284712) (lf 783720904101576748)))) (node (node (node (node (lf 548875) (lf 95663954444323) (lf 548875) (lf 548875)) (node (lf 532527) (lf 918826688061112360) (lf 532527) (lf 532527)) (node (lf 1728715) (lf 85222218137622) (lf 1728715) (lf 1728715)) (lf 139104664527037)) (node (node (lf 42333143932939) (lf 136353804124227) (lf 42333143932939) (lf 42333143932939)) (node (lf 66524816023607) (lf 1144031964640034860) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 1269899) (lf 117659824193564) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 1116991671688233012) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598604) (lf 90165322481672) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408225)) (node (node (lf 57728185999399) (lf 98960341893150) (lf 57728185999399) (lf 57728185999399)) (node (lf 13624729743) (lf 107762541953032) (lf 13624729743) (lf 13624729743)) (node (lf 13798732086666477846630) (lf 1108019656671526968) (lf 13798732086666477846630) (lf 13798732086666477846630)) (lf 136347495456796))) (node (node (node (lf 1409359877) (lf 98962489499700) (lf 1409359877) (lf 1409359877)) (node (lf 16308920467) (lf 1134999473396383784) (lf 16308920467) (lf 16308920467)) (node (lf 14832804045) (lf 1062939682415673380) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 9961448981879698046982) (lf 92361661333532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 9150404811357684154414) (lf 1548443) (lf 1548443)) (node (lf 7449927751) (lf 1098987171132375110) (lf 7449927751) (lf 7449927751)) (lf 3244337)) (node (node (lf 1368227) (lf 138546787123228) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1116992771199860790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144045712696983726) (lf 9076861011850404134926) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178869)) (node (node (lf 90068884478223274941366282) (lf 6442975262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 17181138952) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323383) (lf 1099005860212703320) (lf 140204310323383) (lf 140204310323383)) (lf 116553870237726))) (node (node (node (lf 1543577607) (lf 112155286855744) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460757) (lf 7527082324569524437036) (lf 134702859460757) (lf 134702859460757)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 14161207443) (lf 819747494782369820) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 954858784957300782) (lf 4362575901) (lf 4362575901)) (node (lf 8121032745) (lf 138005084799056) (lf 8121032745) (lf 8121032745)) (lf 3440961)) (node (node (lf 8412526040113757855906) (lf 139646433230876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1900742) (lf 138552827412544) (lf 1900742) (lf 1900742)) (node (lf 68727597867093) (lf 90165322645540) (lf 68727597867093) (lf 68727597867093)) (lf 3506557)) (node (node (lf 130303739125901) (lf 136353804124190) (lf 130303739125901) (lf 130303739125901)) (node (lf 990909030104334484) (lf 1098963530625744908) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077785) (lf 918826693899681832))) (node (node (node (lf 1188972292462395396) (lf 112156629106723) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93696104730989123407855654) (lf 1116987273641459756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990891) (lf 129752774836280) (lf 1990891) (lf 1990891)) (lf 3211535)) (node (node (lf 954862087049461892) (lf 94564442800156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309039) (lf 9150404814656219037748) (lf 4228309039) (lf 4228309039)) (node (lf 15906726059) (lf 1108013059937321064) (lf 15906726059) (lf 15906726059)) (lf 3375437)) (node (node (lf 127005875364007) (lf 117659287257118) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 136353804124256) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205941) (lf 1153049059096592422) (lf 136905641205941) (lf 136905641205941)) (lf 95662008287260)) (node (node (lf 7449468943) (lf 7527055300772736909352) (lf 7449468943) (lf 7449468943)) (node (lf 189124053770324) (lf 137998641856532) (lf 189124053770324) (lf 189124053770324)) (lf 140754200461544) (lf 94562295316515)))) (node (node (node (node (lf 1204357) (lf 1135002771930857507) (lf 1204357) (lf 1204357)) (node (lf 532521) (lf 1144006672785080360) (lf 532521) (lf 532521)) (node (lf 1663131) (lf 747687708499165220) (lf 1663131) (lf 1663131)) (lf 9445872513899808129212)) (node (node (lf 9887797121270128132100) (lf 139652339056707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279119913) (lf 9298276000423524368428) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 1107993268728021060) (lf 16443613413) (lf 16443613413)) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 100059853537308) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55530505150469) (lf 918834384642506806) (lf 55530505150469) (lf 55530505150469)) (node (lf 1135037413527748780) (lf 1044926379994693640) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3514795)) (node (node (lf 31338833158153) (lf 1116991671687872542) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845455) (lf 138001997414408) (lf 16040845455) (lf 16040845455)) (node (lf 136905775538391) (lf 1153030369411907652) (lf 136905775538391) (lf 136905775538391)) (lf 139646432993308))) (node (node (node (lf 2483134469) (lf 1144013272338382900) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412501) (lf 9372080988917983051816) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338079) (lf 1107975678689460260) (lf 6510338079) (lf 6510338079)) (lf 141304291885304)) (node (node (lf 11745222791) (lf 100059182252060) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 117659421638702) (lf 1564827) (lf 1564827)) (node (lf 6912794663) (lf 140750777180230) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 55528357404677) (lf 112156629106716) (lf 55528357404677) (lf 55528357404677)) (node (lf 1468229558381068294) (lf 117661435002944) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 909417) (lf 140747420925972) (lf 909417) (lf 909417)) (lf 3162487)) (node (node (lf 11745452171) (lf 954875276826345502) (lf 11745452171) (lf 11745452171)) (node (lf 48933972369429) (lf 738675560435449868) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372063017957968363702) (lf 8781713156148537688168) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 136347495456798))) (node (node (node (lf 2617368583) (lf 14361845824) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574676) (lf 819749694476828716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 942147) (lf 1130534359494672422) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 46731190509587) (lf 117659018788892) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107765) (lf 117659421900846) (lf 8389107765) (lf 8389107765)) (node (lf 15638257833) (lf 127553751547992) (lf 15638257833) (lf 15638257833)) (lf 3178821)) (node (node (lf 1368103) (lf 819747494782369822) (lf 1368103) (lf 1368103)) (node (lf 12175328511995280900106) (lf 139646433230912) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 112434676557187077582389332) (lf 90165859713060) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408255)) (node (node (lf 130304812884109) (lf 139646433230878) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13872496543863466164312) (lf 117660831776808))) (node (node (node (lf 145138219294726) (lf 1117004865827602499) (lf 145138219294726) (lf 145138219294726)) (node (lf 105015642742935) (lf 963882481986666540) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929278100447367282850) (lf 138005084799032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 1252030384766599174) (lf 810743593928343580) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523341871) (lf 954862082686713908) (lf 8523341871) (lf 8523341871)) (node (lf 8389501035) (lf 1130534364192292972) (lf 8389501035) (lf 8389501035)) (lf 3391829)) (node (node (lf 8486322024707362447522) (lf 1144008871808172062) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114897932) (lf 1144050653250650208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664330421) (lf 140750776483896) (lf 139104664330421) (lf 139104664330421)) (lf 100066497314844)) (node (node (lf 131404458746023) (lf 9297942731852075089960) (lf 131404458746023) (lf 131404458746023)) (node (lf 778323) (lf 137998642118676) (lf 778323) (lf 778323)) (lf 2089211) (lf 954857684640038947)))) (node (node (node (node (lf 1335431) (lf 98960341893155) (lf 1335431) (lf 1335431)) (node (lf 3557187603) (lf 9150503887250951602216) (lf 3557187603) (lf 3557187603)) (node (lf 6510321741) (lf 1130511269615927332) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014)) (node (node (lf 11610988677) (lf 138549404860512) (lf 11610988677) (lf 11610988677)) (node (lf 499763) (lf 7527082325669036064814) (lf 499763) (lf 499763)) (node (lf 16443547813) (lf 138001997496390) (lf 16443547813) (lf 16443547813)) (lf 3162407)) (node (node (lf 10551960982613777399822) (lf 1116992771199516700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940565910645915652) (lf 1116992771199598646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523735087) (lf 108857020432392) (lf 8523735087) (lf 8523735087)) (lf 3260771)) (node (node (lf 57728185999369) (lf 918834384642424862) (lf 57728185999369) (lf 57728185999369)) (node (lf 130856783528078) (lf 127553751547912) (lf 130856783528078) (lf 130856783528078)) (node (lf 140204444672183) (lf 1153055658313941062) (lf 140204444672183) (lf 140204444672183)) (lf 98966985670686))) (node (node (node (lf 10000375941) (lf 117660831891510) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 7527055302971760164908) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 882796796832153638) (lf 2089183) (lf 2089183)) (lf 17249042680)) (node (node (lf 11745222791) (lf 14361542684) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 1144009971319963694) (lf 2056371) (lf 2056371)) (node (lf 15638257831) (lf 16845045840) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 99517413531813) (lf 116554675683356) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 1144026463994478656) (lf 15503909063) (lf 15503909063)) (node (lf 893009) (lf 7305658333195195957270) (lf 893009) (lf 893009)) (lf 3424633)) (node (node (lf 3020251149) (lf 1135019264605519902) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610133) (lf 891797947766325260) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372058511608756486326) (lf 9076870070726705397868) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 774711505823563816))) (node (node (node (lf 4765048839) (lf 136347495432227) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 819749696624312364) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 107762541953080) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 10182981059645083369476) (lf 1144006672784883740) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 1116988373153349678) (lf 12685058221) (lf 12685058221)) (node (lf 16712016041) (lf 17180876888) (lf 16712016041) (lf 16712016041)) (lf 3342661)) (node (node (lf 88859811120682653817520134) (lf 1116985074618007582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1925323) (lf 117661435166796) (lf 1925323) (lf 1925323)) (node (lf 136905641320629) (lf 1098968476817162276) (lf 136905641320629) (lf 136905641320629)) (lf 98966985793588)) (node (node (lf 1062952877763674252) (lf 6420241649148895789096) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804116066455) (lf 1044920335231418382) (lf 135804116066455) (lf 135804116066455)) (lf 141303956300021) (lf 1116985077504344104))) (node (node (node (lf 2885787659) (lf 117661971939395) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161190) (lf 9371864818334892130348) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149)) (lf 3326231)) (node (node (lf 14429642887) (lf 954858784151683100) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 1135006070465888308) (lf 17114325167) (lf 17114325167)) (node (lf 68726792233005) (lf 1099009161364930670) (lf 68726792233005) (lf 68726792233005)) (lf 3277145)) (node (node (lf 1384489) (lf 918829986595848222) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 85222083428360) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618382004) (lf 134148203937848) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 112155286855708)) (node (node (lf 1071952929991475342) (lf 7527082322370501181480) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643)) (lf 14020088513050675216444) (lf 1116987276527599660))))))
set_option maxRecDepth 524288 in
private def p26711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c25a82331ac23ab41e4c3d91d75093e02885c10b9a174c6b18d611abe150c127831d84be098c73d83df1a79093e09384bd02be12c46ae8625067216d2124cd4f025e356c18e8e1b0792092469e8d57068a354c01980790cba1d1436c83051d3d0926097831d0b0a386c6ab84bd061e309c612804f00ee197433287450d921b643808d631d6a099c6b085e307de0d1426e8d53060a00cc1ec8e97077a357c6998543049e092431e84770c4e06e41634e7b897a16ec1a285431aa6181c6af43c99aae12f41878c270b8217342e98d631ac2357c24885431cf611dc0dc835f09e50c766ab825f07923af469e8ebb00660c7403c8e639cc61b6218ec30500660c7c18e83bd00f20ecc1b78d330cc6349c065870b007e1b0414d823301dd3af612f8eb5809e01dc32e86630cb61d1438587430db21b0433c85bd853608cc2de4ead8bc2357c1a28d530c0f00cc74b45bd809e355c1a28d53060a00cc18f831d07660ef41b78d331a4e00fc07b80c501dd0f66019831f1d2e0ecc6af84910b790f2612f8d57025e12f418785c10b9a174c6b08d5f04f612442a18d3d08ee013c03b865b0e8619e46b08d5f0a8612446b184bd184e309475a83d907b603dc0638d33079210642788eac87930f24303857a9d6b3ad42da4ebb868a354a75cc127096a09ac0af4eb7824e12dc0af4eb58c4a3ab2734c12704c639a403b4eb383d6057272ec0531ac239742594eb180a601dc757c6650d921ba46da4ead8a66357274fc31f077a3a7a259c30709653aae2f18d629d273a4c6aa4ea98cb601d2753c70b0d453a9626086251cf63a8e237852e88f711ec2684ea1805e3a7e0828d329d3b07b40ae4e9b8c0a3a66288846f0af53a5e182848707760c7a74ac6650d921ba46c74e9380a63a4603b83e98cca1b243748333860e0cca1f3c3e7080e0fa2747c3a707c93a362a1849d08ed1cde1de831e8b271cdc33c84a90b26113426887270e16198c02780f7000a01d2743c26b1d0d12ce25983369d1701d4142c70b0cc50a0e14182b305093a262bd822908c13a1e0938e868d431a84338c7390ce13a1e256805b02bd19f6395867c84bb0514076825984ba0aac12c4e1d821617cc21a82f90c3e374408e4e1588760ce41f0458580d638522bfc2ff1c39145e1ac839a88c31614230857e8a2b145c22f85149d0b12840aa4e8385f609f2740c475005139fe22e845f0a5d39f624c837f0a2d07263a186e11b1d04ee0928037039204ea2dec5430b0116e62dc84690b7905f6264817c8d8f1d7415386d50d8d1aee3a086ba9cf7130431285b69cf30ea42a54e77826206cc0144e758c4a14ba739cd8f1cbb397403b4e7180a63982737c26502bd36d625b8d8f860e0cd22e8cd8f0ba2173c6c04d8f9b1e17546da47338e561cca736c225058d35f62e385c51af939ae09784c508ed39a60af8e678da6196a732c0730d2f1a5c731c7450cb91abe39c86ae9cc30c1c19a8e5f80e639763708e5b8e86196a63bcc770472300a37cc7410df1151623b85f90a8a10623a4c4b909c119463a486510e1e110a39fc2cf0605194e329873e9cb30c1418e4e578e861b8272ac405082e0e0a729c12502753946182847d0639393e23e84d08d7b0a6c34f87430d7939362bb86149c9710bc19083829c9317dc21e85b10c5913fe2b9856108ed0fce16d84ff0c010dde38a87170da10dce1b983f306ed391e2fa84310ad21862722c10908860efc08a46178866185a721c35f0bf610fc290862f056a13ca323c5f50c2a185c2a1849708ed191600986470c8939062fb85950c5a101c2a54e3f888a188471ec7530e1938ee17f86309c7311fc09d4e37845a0b1a71ac42f070d38ce2b885ea8dff089413f464d8c9a1bfc1f746318bee18c235fc72b0d7d1bf6186812d009200a2005c00b00021bf233ac7450ce91bf606f86fd07dd1a763a286968c9f193c34e4089821e0222718c4c3099607f2713c02302051a36713868c9c5f146410046598d1a196438684449c5b17dc0be84c5099218c2715c4c902f538a6097817c9c4f1d543864e2581c603a40144e2383620802710c42f079d387e70884449c3b17dc21f852d0c5d386e09784cb02f91b6e36d866b8e7219aa33bc72b0ced1bf637e86749c3317d430b4e178e8a1b6270ac4cb02f5384e341870e9c23375c38746dd8dba1c2c34d4e0f89be0d4237ec7450df9383635b87410d0918ae2fb862a9c171b643a287229c13154416b85fe9c0f13ac2884e05836207f2701c6550e9d380604584f51bed37fe076832d07ad37ae16c8dea9bfb1d4c3a34df385aa37ca6fdc2bb040937e60988133058d37de0d881de9beb17d4171850d0c31377e2f88dde9be717c421685510bfd37861738de09be3378c18146a78d9a1a0e3a586828c87190c35381ae9bdf04fc16f81d89bdb1b3435ac74b0d690c461888313083137ae21684fb0c0137a61128de783620b7c1634de5821210b408a4de39bae1b326f0c21d04e1377e21685fe8da71d0c34f46578cae1b4a38dc6430e36116a6eec2ff0c6d376e06580289bb30e9c1e84dd78e961d226eac6cb1ba71d543464dd18eb61a4638b86908ea71d543a94dcf8116077a6e6c2df03b51a263a987550d95195632a86889b97042421182cf02291126085843705d60472223c44907e2111a6e4c4f3058210626e3c35f0731) (q (ReplayFast.packedGroup 6 0x4ea613c05f1b69185e2fa861681a30434068454b8bf2152a314c5f70c5118b62fb862c8c5f17dc3174179825e05e20bbc12f02ed0556096815482a704b40a9414f825a053a0a8c12d02a105d60978174865f0c3419744f38bf613ca30ac5f50c29184e2fa86128c2317d43084231826608c230cc5f50c31309616e8dde84f7019c13d4737887e3a22394c2fd1c911c760358e1a8def10cc6fa46e185760ad413f41e3874e0f820eec1dd055a078a360c2fb1bd11a9636486a48cff0d641c3433589820cd2336c43d1c7511ee01d8e4f1c1611ea305c71d0cfd09ee097827b1c55164e20783ea8b0b1d2c37b447b860a11f439b431f860a0c7a0afc12702bd0cd631285b482fb019c097827b02f9093e24b824e80f700bc03a4077866a0c3c03b8d0f1aae13346a781a906a211ec02385851a7a01a4065807b00a201346a48d2b025e132c0bc83c9817a00a203dc0cb00d201dc0ce85931ac201ec6a482651cde14dc1e4407b808e0c3c09784cb02f200a40f2807b017a1b046958e7b0cb5164e03b819d1aaa35243708ea100e9161603b85d5033a013c3368d49025e1614305825f1ac21b0472d85928cdb013c03b819d1cd1182e2638077184e3094097858500d605e40f286c10cb61d0c33685371aba358c0fc81f30a4a34ac13a853d0162356c03e84990c16349c1bf850e8d8301dc331c19d000111ee03b84cd1aae0d446878d4f0baa06a419a8d33020e01a423d8051009a3524695812f099605e40fc8e9088f701a40178077033a309c61280750cca198c32d86c90e161d0c39486a30d8219b429b8d5d09860e546958e9f1a9204bc2c281791aaa097c13b827303ca07cc6b0829b01620b1c2548d63047a01f423d8d5f1a4e356c30481d71cf939a62568e689d3b049c74e4d55825e09ec2c246e180ee12b4331870b0d4635543704e9f895a397a6aac077072a3a42370ce5f1a550cd66aa8d0f00a601dc25583070dc20cd274dc4eb0c0a143a748c5371ab93a262968e3a8dc301dc0ce83db87b61b82731ce6300e91a7e34f87431d510e4e1c984189c7f10bc1e843a1886a38fa1cec39d08120e8235ec18d04ca1af41f74e7b816237763a1866c8d871d5436182a680ef01dc6ee806b00ca34ac6878069009635246a7818d1a7a098c737c12703d60004733815a9bbb377403b4e5f824e06247594e5d831201d20e7c48f039d0cde18383369bbb353c0258d551a1e06647484337831a0cda6acc2631d6d01de03b8d0e9aa704bc2c246a18d4202c21ebc5a505050f4e1e983ff07ad18de02f86368db316941f34679881e10241f04337824e12dc131815f066e1a9231bc4b30c1e0fba31ac359073d0fbe09383ee8c1f3a9c373459180a601d228ac37d06f21062277c43b083111e672f8db4849312bc6c740779ab2092433c8076889b1a7c1edc7430cb6000203bc07707b635541a28d631aa617942438d5e87b73974755807684f3014c6c740798b2a11da03bc451089639bc03b84791d1239bc6ab84bd04f2353c00086650d921cf46b085cd089e309c61284e1068a354c2438d5f07b6097c70d8d630066000432e87450db2181403c8ddd07660c6c1b1850f0c6a13ac21f863087b7113422585910c36358c302863684f3112c737845104f201de6a4805100ed09e6000865d0e8a1b6409784791d1239bc6ab84bd061e309c61283451aa600cc2438d5f0a8611dc27584ef0a2a09d470d8e7b0b6e0f6c17f862f0c0a18fa13ac27504f20b1a28ac479089e183c2be857b05be0ecc28a836306353a4e2258e709d13356c2418d53068a39be6aa80530002113c2258665066f1b243748336849319e412448478cca1c76364873c8e031d1438e845a82f704bc0bd46798332353a1ecc0531d5e01c218ec023014d09266ac82491d26355c18e80010cba1d1436c83451aa600cc6b18305063e0eec2f28d5e863b0c746a7407780ee198c38586a307b10f266ae83951a550c7618e8d610002198c38586a307923524313c12700a20fbe25a8e6e8793355c000865d0e8a1b6418e8d610b9a12f42478c27184a04bc1e4825f1c3605ec1a28d53060a00cc74b831f1abe0ecc03c8d62839f13ac28940798c4e3a6c30281d7039e3a246ee82c6800301dc00080788793197433187450e161b64360829b04660f241a283051aa50f261a28d5300663a5c18f8d5f0766358c3028460863b355c1f78d4900a201dc32e86630e8a1c2c36c86a30d82353c18e867900a2049c14d815f0466114c1e443ef9a9e355c1f78001009e01e469e865d07be09ec3a286d91cf50fbe6ab848f00ee197433287450d921b64380867907de0ecc1a28d5300663a5c6af824f1ac519e624785d31ac6357c12783b3068a354c1828033063d189e74d8605036237bc23045bd837a144a127c5430c0a15ea124cd591ab63a4c1248d49049e353a1ecc15d07b207b46ae43d9872a07ac695424f80a2355c03b865d0cc61d1438586d90d46093c1ec82651d5a35821ecc12702be12d47558d60849f189c6ab805100ee19743a286d90cc61c2c351824f0d8216f469e83d904ca35841ef8e7a87b30144093815f108e0a6c25a8233068a35841ec8d528b7b355c02880770cba1d1436c86630e161a8c127865b0e8619e436082630b79189e6ab805100ee19743a286d90cc61c2c351824f0d82049c12f815f0536) (ReplayFast.packedGroup 6 0x4f634b8000819701846ed402f872e00bc06583451b3a0fa475b8ed4819734946cc8033005e032c1cb8eb7027a36fc1ca8dab1b3a01cc738865d089612dc70b869d1cb235c41b1836b034234a46b28d8b010a394c75581bd1a7600fc0534cfd9cca3ab267dc44b02b90e5e6df813d072e3492017c13d1b7e3494017839780a634ba017c13d1b7e34bc6928db5005600cc6cc802f1a7600b46948d611aca032c09e8dbf19fa33ec0d38063010a0c340968029019a038c769837d06f20e5c20c4db59b7212ac74a8eb71d9135866928db91ac236742558053006236d26e1c0311cca11fa6b0c13d072a36fa065c13d1b7e0e5469280cb1aca00c46df813d0e7235c40288eb71d5235846ce4db59d6e39826a2c4b90bca1382065cdbf027a032c697c3951b39032e69280cb1a7600bc6df813d0e7235c40288eb708f11d0e1e08db4819736fc6978d25027a1ce46b880511d6e1d0c0658d610cb6351403a4d7d84be35f26b0cdbf027a1ce47574d45806600b46cc8d29010a1bf2697c13d00c201946ce87439b7e04f439c8d711a8a3adc6b08d8a8e73018c3a14239895a1754727413d9b163494697804d027a35c411c8d4504c61ce211cc1050471370633280709b6700bc74442399a7634946c5813d1ae206340178d2f009a36cc225806f0cb61b4c6b14139847204e26d9cd251a7600bc09e8d711b160634697804d00de196c369865d1c2e37046dc8d63096e36746d98e89068a36626e0cd3b027a35c46928191005e34bc026831d8d3e015a09ece851b723494697804d027a36646c58199068a00041f48d9c827b3494697804d027a37046c58d2500660664764865d1c2e3a5c6d9413d9d0a36e46978d8b1b8606846b2813d1a4a00cc697804d1d0a36e4038865d1c2e1a746e181a11aca122c72c83631b1606647568d291ca606f411c8d3b063a00fc00e80a69b8736fc2488dc282a706840a9431d9d0a36e467e8cfb063a122c73d431d846634940198d2f009a3a146dc80710cba1a7470b8cfd19f60c7c72c83b306c636cc7448d3b007e0e4c6b281951ca606f418e80ee827b34940cc804d006201bc32e865b0d3a395c09e844b091636641a28ecc9b87370c3a44e798942012473c4ed7808a127c12881529dab0004692447f88fe3ab2769c4a100920cba768c02d1d9f01340394ecd9b1e3672765c3631cb13a762458e889cf735940208393834239ea1c7c38f072512c62588e9c9d8708ec7614dbf9b7e14e46d54ec980de3492763c3631d8b122c72c4ec3891204f2760c48b1a7912be257802d1ce13afe075825686b70d6c2794ddf9bbe196a6e1c5e51b853af60398e6702b93aee26581789d6f362c0cc8d249d6b1904759c667012d3abe6ef8d709d5b00dc0e18e529d5700ec11c813c9d4f089417d82809d430ff41f24e9f85be37da74cc0eb1bb13a4607d80d09d1b12540a844ef874e13ba327c03d09163a2411c86df0c9e04f2744c3bd063d3a162a08daa9cfb08ac1404e7b897e125473cc17b02f2054c36081509cdf12840a94e6989420542326c64d0dc90e2e256819102b90e161c284010715397e25b805f03da1a926fac03b1be91d0e0fc87429cb701746c74e4d8ab611da724c70d0885391622186ab0e1d38e611282529c5b08b46874e2b837211da70dc407081e0e7a705c40d082e0e6a1e5c3cb065d1c2e0c3870a8db7120c03e8039038e025c36d8e589c1312e46ffc48f09c137d61de831a9bd717946994de985fa0b1a6f0c6c50d01377e72b8c268e2b13ac38a4dc981ca03423a2c0390e8936d6243831e9afb057c307c60f1b1d358e0f5815c9ab3356405846a18d42056a6b0c2630ea9357e09780289abb08ac0684d5b889639626acc6710c91355e1e7840f0705355603e86449a9f126433f4d4986ba0222611cc211846106269ec36b1cb1015e02b81eb095a05723aacc270c1e34aa3a2c36b1ca1016602c87448d4b1a94613474b880e103c1cd4745984e12dc0f586a58dd21a940ae4743898a05e23a0c3fd0e8119de33b80128e8310041cd473b8846391239cc1891cdd1af602886bc8e5b017c19b472b825e38b2390c5fb1b911c7e0268e9e8e2f014472f4715861a3a32385c05f1ab11c262e18d7c824b049471c43f38be20fca383c5f51c991c162178dfe822b042408a41198216046208fc10b023d180e2f886028273049409c413d824a04f208bc109022d0446084811082270424089431b860a0c6a381c2871bc104860858120823b042c08e411b8216046a0adc12702b50576093815c8c3b17cc30e46238be6188a30fc5f30c3d1bce2f88dea8dab17c470445ff8be217fa300c5f10c0118862f98620849f177c12746938daa1a4a345c6d50d151ace38b86b28de31c5c38a46c98e2e1bca339c6c90ce5199636486648dcf1c2c37346ed8e5a1bc235bc7410d6d1aae3a586aa854f1d2c15346c58eaa1b1235cc7550d711bae395873a835f1ce40d746a98e8a1aa2111c7450445192e3a2864a8cd31d1433446418e861902246c7210919116e38f845a87f71c241fd46c58e060fea359c70707f51aae38283fa86af1bb41ab46a98dd60d5a153c6c5054d088e3598222835f1aac0d7464b8d5206ba009c64b0025192632480128c8319040094d338c0a125c74c424980b20922695c05f1d6d349e0968e849a1f17e473c413b890a))) (q (q (ReplayFast.packedGroup 6 0x32620bcc4b902f207940bd87390332071c15782bd17aa000461c807d0cbe1a5c14d86af04aa279c10c829513c119860d0846b8a7e01da14dc5c10332071c015825f0002197433086690d7e025c1b78c1d008e2f9c14d823d18721794619446388c6068460c446383920434087873918321bf45ec8c5f06de1b6a0e4c5330a7e33220e2c4371e6506961b789e2830303741e78a74827712fc0bc4037855e0b040ef810d021e00dc09d812d0dfa072401481a5038a071c0c041c5880a105c1c482c1056e2f2467a81c503fa31440f6880d012a1dc20e2c1a10a6e33820d2c2af0582077c09d810f021a101420b86fd07121fcc23582af0582077c2028417021e043409d86fd071204b40148135006e0adc7aa81fd038a069209dc037055e0b040ef810d056e043c09d80590fe6118c0fe812f00520c347ab830d08d72f247458c8a88c70164086810f0fce06940e28cf5185e07b4628812f005211ac0bc817f100907163f387f3082e0434206810f06da33241cc81ed061e357c62341a5979206062998bca80b301647a98bc88277105c202838680b3070c0e38c2e806f0abc16081df082e043415b8405021e1fa401b813b03f606040d2812d0dfa00a41c4830f038a2ee45da8059177d07160e384630fcd069615b82af0582077c3f4813b03f600dc20b810d080a043c0e281c7034a1f9c014830d0712118e3f9836f187e07ac5ed41c597722ed45db81eb038a1f9a0d2c037038e0abc16081df006e04ec15b87e903f606043df8417081a10141c3839b0fe606947ab41818fd206040e3820d0fcd0726086810f08c506060bf8180827700dc15782c103be1fa420b8405070e04ec0bf81c903032ee40c0818b176e3a345e241c9821a043c0e387f31eae0db437e8c47030201da09dc395021a043c7ae81c70fe63d5c1b686fd188e327403b84b700be04ec0e486949ebb14fc5e0446382a204b423180288feb0bac18147f3821a043c3f987f500513d5e7ab836d06d22ef27abcbc106de320201bc2af0582077c3f4810d021e2f246288f57005204b461781c303021efc7af8c8b034a32a425b8bc9025a30bc01b8f5c834b0d140d24f5f855e0b040ef812d185e2f240e18417080a0c541c48e8b0fe53d5e15782c103be1fa45e48417080a0c341c48c8b1ebe3d5c6174f5f98a20c3c65484b7061a322c01c846302a205fc7aece7117493d6626681a68fd3105c0868405021e04bc014830d061e118c1c487e91792322c65480391eb230bc0a8817f03422e946708f5b895639c27acc30d19163d5e0e187f51d170dac6624805861a322c2458039061e32a47ab8ba48fd3101420b830d07123d540e287f51eb21fa42028417061a0e240e287f51eb22ef401e830f177e121423182af09f22f4c40286191a8a05fc7298b7b0d36014c7454f59838a1214231830f061a0abc202803706de31ec29e8c8709f2326440286191a8a05fc5c78f5780a633f27aac463061a3d540e387f506de30740a881a10a7a321a7aacbb702a206843f4c53d17891f9e086810f0fd21f9c0144f53838a2eda383c43105c21c1a326c64d096539e6265806b1cf13d4604a81169e9f05840d34f4d81d6041a189c313061e0f8a7a5c499092e0f327a4c4211be21802367c6bb0d9d3d1e2fd8f4589e210627a1c131025e07ea7a0c4350be6042421186aa9e7f0e9c1e74f3d84a23ca279dc1b704013ce62b1857508ed3cde21a8d3f1c7a110a69fc2f31a7d3cd670984448813103c20483e49e67047c798c68d08853cbe3a98dd305f23c3c08f851901520e8a2c9c43b0b260e8a796c3a708760ce470a83e30b0e03c470e4f2b886a10dc4da4edd855a0aa40b18edc9e53127c0aa4f2782c6068a792c16703453c8e29681fe8407167421e862c83ff080c15a81fe9e4310ec07d83e49e3f167439b4f118b623c42090c0f10152048278ec1610dc207f278dc49502a93c6617f862e82ef13240bb4f1780c605d278acd5307393c4e28f8f0e9e2304041404f0f85f210e43104f0d86c20222757c0d31d5d3a8e2348ea29e1710a430046c78be6162c10e86c70c3d38be0548e2e9e13019c0ba414f8936053a783c59f0c5934fe21a8d3e87e710a41f94f058ad61852781c5190c413c061b080b501113bfe0b68e829dfb0bb430f4efb8ea2362a77cc2d70aaa17fa77bc13f044e094a778c09f1de13bd60d880bb0a5a0bfc1004ef38a3e1882778c09900513bbe05b81029ddb04fc0d14eeb844a095a774c58701e20a0a773c4391ac13b961e8840f070d1b2636483709dc703ac1e84ee182ae09ba6b2c4c502ed17662c5861f1aca176276fc7530c4103461d580d09dbb02dc0fd46fb8d161bea76dc2dd085a13d43004ed9827e3b3476ac60503b53b3609f82549d930e9c1f14eb7868211da757c54d04ad3aa60ac826e9d2b018c0144e85868603fc1f34e7b8146077a730c2f90c3e376e6e8811e9b7f022c27a81de9b731d5c6eb86d49b6b0aec0ed4dab874e0f326cec4250a9e17fa6ccc3f906e9362e2a78c249ae337f42ff4d658ca61d626b0c2f31a7f162c30f46c98d921d3a69dc1d91a5f06d42874d29892e15f4237850e9a2b03c42c382809a1b05840fd4d0b892a053a02ecd291a1a017c02e8d0a9a1b34a468a805b1a1934a6027805100a634fa23cc05108f134962458eac8d2f12446a243979d56) (ReplayFast.packedGroup 6 0x2fca239c30d055e0b0409a81d9006e0024037834b091e04340878325005204bc2388511053606540168c43196e01443028cfd091232ba235c00900de0d2c01b841705820abc2068405082611ac0ec8c2308fe014c01684af00e630c432d81cf1cae19a2235c06f021e04342e7431b806e0024037834b03860c6c2358c18863711cc32d8e570da619740e181bd005a00dc004806f0696066432f831b095e11ac61881cf0cd339543318c27182d198e186810d021e04bc192802888d706f420b810d081a101408786fd070611460e783988637385c0e181bd082e0434202810f18421bf41c18c7b039e0c1472c8cab08a2121c2588caf188611ac0d08bf311a6023418d465f80de043408780531842173e37e834888e701bc239805318c606640004473805a01c218dce170c8a035c18d434b978a2e7c652810d021e0a6c61586fd06950a6e029802d032a093e7498cfc80df0024037824e81db198c239406f821e0434187806f025e00a401b82c1055e123c07684eb053606840ec8513064a39521b7c55b0a950a6e247830f09d639ac20b8405057a104c6a983451c1216641c1854b0ab6143a076c0ed19a614e468240ed8cbe105c20283450706043c086830f00de04bc014802b006e104c1b78bbb177a2f0c0cc80010cba385c74b8bcf0bca181414d8d2901da0f3a1b7c65f068a00dc247810f021a0c3c037812f005200ac265836f1902319c65e81990002197470b869d1d2e11cc66680770bca0684270436f8cbe0d14087810d061e01bc097802906de14e4647436f86de0dac015853918e60664000865d1c2e3b046fa8c31008a2ffa2c8c4391cc10dbe29c8cdc80df0dbc2e78b9916f6164401b848f061e105c08684050826043c33484eb0d2a04b437e802907062e3c022851306d62dfc0a08b9d079e01ba34ac0370b2219a4275848f082e0b04157840503b20d141c185128cd3173c32fcb990a722e9a1b7c5cf06de2e1a2e7c4a70b2212f401b848f061e105c160810d055e101408785cf1772014432f8383099a2ef4039865d0cb6385c36984b1179613ac289850f03b22f0c0968e97005211dc5e781410ab63822330c69f0961173e2c884bd006e123c1878417058204341578405057a104c087865f0706173c27585130a1e0764096802908ee0504704855b0a96178c30a45cf805a0c3c086810f0cc204b401480450b9e0144039865d0cb6385c36984b11992323c5ff836b1bea3372330c02d0cc2311c61f8c171a4a198e36e8ec08cc300b402880730cba196c34e86d3096230c46928c8e8cbf0d142c845cf988e14e462a45918012093e6608539049e3392266c02d00662ef2253c189033230ea242c19508ff066460c447d83262e2a23dc031005a2eda239c1951a4911ae0228f3c87d30fa4039436f830e2e2a004c0090a8232f21a6c417081a0e62127c3950185002612784a7001215046404009806e0b0408682af021e1bf40ec800904a315045e0400989320024087810d0dfa150403b4009805a06740e1847f1b8614dc34c869b0012014c3358285012e0d8c2a0851308f613ac655424f806e09442ea8b8b033a00dc128824f0cc50c7e18f84c50982316218fcd0109923152127c5c90b9e197470b8537049e12ac256803308fa0c7c1d9836f061e39641b1847308d61d145e7424f8a6e00cc23e865d1c2e0c7c1d9824f0cb6395c13c8541069a0dba127cd011a0a093c67f434d898613ac18785370cb61b4c32e8e1708fa11cc38f805102ba07941ca852f17ca18945f1425184a20674242865d050a385c393834d1c9d1216331825088f72f046648ed1072a2f72128cb8b08fa04340cd848509a211ec39187271c2e1a74142800116f62dfc01c8d25063e3a5c5c183b31756011412880ee890b066c242865d0002129e2a08b98890b385c1a6c4ad0952129c23e84cd0a820d345cc84738066181c72c831f06c60ecc666846b892e11ac6808e9b1a1111ae24b8543049e341462e846389d639aa1b7ccb1196e093c657434d861a0c3c1a6429b8c0a0b041578d3308c207260a481d8834b043408784731d0104f60c6807480df0ef450c4059881a0e6a01bc06f174a01bc01b805919162f2409e8c2f008a06940cc8c6e834b000432e8e1717fa322c66c8e8b1be904f60ca813d1a4901660158049008e01646178ba517fa065400081950cba1a7409c8c6e83030abc15e818111d105e603e809680df01bc0bc418194ea03741298a4e82f314fc5cc406f9eba01bc29f853d198101be0e48037005605e424281951d5a1a6c1428591032a1214756869b050a1a6433581c7005601bc004804d012e0db45ee8395193905e60e3803700560abc16081df082e04342028413021e05e40d2817f03461bf40228495028a0e24231818106de317c61f805100de196c36983ef192a150c2f083cf0b0106060bf8a4f03022fac5f8805105350606474840508260602231c405082e0e2415784130c320f542318a4f11d229f453a855501ba3002231c36f18be32445f8823d09f2295214dc4831cc639620d2c17908d6072401b82af0582077c20b810d080a043c37e8045092a342c1c4829b038e30ec62f818903490a6e0e382af057a066414d4179838e072401b82af0582077c20b810d080a0af40878463033219840bc86fd008a125468583890537095c4f18d4506de)) (q (ReplayFast.packedGroup 6 0xcc039865d1c2e122c18e803f063e2fe214dc12503020924643812705360c3c257803f00822fe4615848b0002335c32e8e171b650a6e1248c870066049c01b810f194a014c1c58c2b03aa0104053836305350e2e0298249190e0c7401f8bf90916014c019812700e6197470b831f9d12335a18ec249190e122c0198127021e01cc23f865d037a385c76580a68493049c01b810d021e0c34021837f014e06f40ea8c2b00620c74626812f095e00a4652804b00c601cc5ef865d0cb61a7472b8e53049212cc2448ce519da0c7c266431d80620144039865d0cb61a743698e530962112c672871717be0e541a74125830200dc0878541024a00ac019803107161132092c54108d6060409285bd063a0c3c257804319010496092854108d616f418ecc4700a2049c1ca831d17b916f62a08662824b0604235830f095e00fc2a08bf5024e11ac18784af030201042a080370002197470b869d0cc21d0c33184eb00ee333409284970b79198e29b8cc88b9f069c242446b8302173c01580330062150423580368b9f15042e78c9c8cc30d8c728838a8b9f049c7ad44ad837a029a235c38b021e113605381d500ed0e2e1bf8c8084a300ac73841818012173c0318251095a049c00485cf00c6094423e844d071600b40c0438b8012012c09380730cb61b4c1c581ed0012049c031846a889b00240258bc5189a3394016866084a300242e7806308fa09446528bc5189a0f6601683d884a3049c22681270cc612ac738802d04a1198e093847d0b9e198c01b800900c2018c6218c0b1d0e32c426084d1196d198e0048063009607943318ca5188611341c546638012012c3318bc5189a00b425b8ebc8cc7002402585411782311c016869f0715197e32684d10c8d193620682b7057a104c2a586050c59173e23e8e0a89a313ac73a44cd8e2a33a2256cc4d0a6e3152253ce1f0c0111f619e8008824f00dc0bf8417081a11f42428009049e049c2534485808212b223ec48508fa2e0a256c49b03aa054201bc0371989057e2e584d0815f17343264057831207ac1318ecf1cce056a01bc0af17c22e94026815f185e00c40ca80730cb6395c01b8333195100de0af8c2f174a00c40ca80af17c20134039865b0da600dc5e484ad00860c342578c5100ae0d1467044af821a043c097806b005112b60af8c2f1916122c01e8405082e0e040578be1006e2f240878ba5009a12b4039847f0cba06f470b80a7007e2ff46d98cd8895b057c0ca8c2e88ff122c01e8e651ca5057e01b8bc9021a043c096804102be314423f86fd0052322c1878ca9174a00cc1ec447f974a057c628847f1952121e0c48eb088ff012c0af8c5100ca01a45d28be1182211fc645803303d60624039865b0da6056c1318c6e88ff0d142a08ce082bf105c206815f024f018c093431b833e00020afc037179201040968417021a10340878029061e0e6c057c03701822f2201bc08b015e2f840af8ba5015e2f84045803700a2055c03280610635057e6288063001102be5d280a9082e022c20680af0012049e035839a815f31440c4807d009a31440938c11005a3b4432d81eb015d049e628802d009a049c768865d0cb6385c72b8c271952121c369815f04be11fa243c44b095a33841a28d3d191511fe32d8e57009a04346138ca900d2040c1ef802f07de31ba093c18918a102be0938ddd0da605740ad80af08a603cc320447b8872047a239ccc90962311a235ccab08f23152228c42d05ba18021b5cdd506050d360358eba866f02e4061431b98a23044654833718dd093e004824f16fa01845c08063170e01945c98b8b0e161a8c37384b70096363a127c009049e2e4c0358069056e02a416081fb170e07ac18d8b81170e0adc15e8b8b04fa061c13189ec869719dc06f431b849e2e4c0bf800900d62e1c0348b7b00fa012c5c581eb1702098c350424f866202a470541818a6e2f2a076cc1703d62f52037c6330c29016620b833100b100e625b805f0d49002601c8b9900de32740298181178200241a58417081a0e641cd83d9188e1ce418d817f049e01da01cc037001201bc1a5841705820434157840d021e00e41b180ed03020e641cd81cf03b21bf418d834d06d631ec1ec8c3e869b2efc1ec8bb883030434087847b0dfa1332076c03906c60024037834b006e105c160810d055e10340878b7b06d62e3c37e81d908a100e601b800900de0d2c2478417021a1034202810f01da2dec5c9818117061bf41c18b8f00720d34275850f07362ebc3028bab090e396436b8e57184e2e1c18dc1a10e710606076847d0301070e05d80c283030abc160813503b203b45bd81c3006e0024037834b021a043c0c08b7f069a073c72a8663061a011c01481a30f7d06060378417081a0e6415782c1026a07645bd81c3006e0024037834b091e105c086810f09d6073c2888e55061a392c1928b9d00521fe41df8baf0c0a2eaa076c00900de0d2c086810f01da2efc0c081950b9e2eda0c0c053021a043c0c08bb70dfa13345de829b80e6197470b8e931cb10606029803705820abc09a803103b201cc32e865b1c2e395c7628bbd0a722f2c0e78663184e2ee2076c00900de0d2c01b841705820abc202802d08d604d40ca80ed03b206041c18c7b039e12bc6474181863611ac15782c1026a076403784730fe6011c19481810536) (ReplayFast.packedGroup 6 0x17ec0da82c697070b7c0a5856f04a92e063a3875116ff0f2c33147438b3e1d0a5bec55f04ad2dee0a5856f04b129f621686008cef19dc19a49e785ea047a1e4c0bf0791278608682271bcd1fe621682dd0ff20452406c4d90ade17aa402c14901ce09623fcce0318491fa63fc87e914591fe614c828d165d1fce1908f3e8fd30a3c504469b885e1a6a3f3c25909620f4a3e2c0f1020d1dc617482eb13091d1627581da8647142c1914743887e18b2395c28f13411c8e15d82ad04a91c7e0a381a88e2f08a42a5415184aa095c02281508e2b13ec53c470b885210b449b466d8b3a19b236ec35f09e51b6e11380288d7f0b7c6f38df9045211da32fc42f0642197c1e646978b5e1a5a357c40f07311aa66fc8e2b058d081610d82bb04de055c10246a585d60b9c4d046a180823a320f0c1e104b51a7e033872a8d370c841c046998a5211da34bc5a908ed1a561d483cc8cef167c39b466985ce37c2331c65706051986291835a8cbf103c1c0465b89f23c2a251c0eb07a50c8e19184a28cb30c841e9464f88ee168c0b7827e8c9b08942cd41e1857607822d1c5990b4611da325c13f0351190e21d839e8bb306c40ed45d186720f9a2e7c2f30bb10e862f983a08b970b447a4413d80a204f22e4c2f71de50e2e1ac838a8b870bf478845bd875e3c8211cc18f0471166e16f8ecc844704ac11145118252190a0d7c129035d1346094864a899b0c24354435786120d5a23fc2d908fd113621c844c834b0b840d240ed85ba03b2052c43f014912d62128ef882a712540a944b38ba2170c2e585c91afd015e24d8056808f127402344af861e12ba258c0491cd112b60248d2689170be46e987530872113408e858701e20f92244c41f074a111223fc42b1ea111f621583030d4e3d42239c4390e8e374c3a9846b823e07bc787444d85f2187a225c2dd085a1a0c6eb81151d5e309220bc2e101d615dc12b43e982c23a0a1e5c4391ba61d4c08e82670c3d0e5e21a84428717353c1c1434b9e3e0cd631f857e863f108c221431d856a0aa40ed429b80fa00d41a54251888638f430f424f85f63432124c3fd080e15c477141a58ad6184a0c0c2bb055604fc0ed415d83fa08040428e9482b70b7c6da8254824f0b7c09f8db51d9904961688d9c81db10b408b40a58a4e166c3144079822e1a2c3a8860080e716742f440698a4211da032c659023d01662cd807880af01040ea8154809b125c2314047808e0f2a025c42f06b213ba01bc10d021e0e2a018c32106a100ae2b48614804300840258057009a2e4c1878031006e04340878059005604b4032402b804201345c98031006e012c02b8b7d170e07ac02c8127067a0adc16081fb034600aa032c33d0051016620b840d014a0e7a02bc021173a00c41278037009a2e4c1a28b8f061e049c257831f007e2e0c5bf864f17150136025805880630084018404b80420304127403d8146143a018cb990a822e7a016c03d0916394a015c10d021e1f0c3e28028804300ac14d802080570084060830f005612bc0168051009a2f5a016c2b7061e00ac25782c103f6043c086833d005204b40d28021024a0d14093804b005a2f6c61f8c1d03d600c43e180730672137c32d8c990da60cd46b184b5192900b60968125068a0c3c01584af024e00cc039865d0cb6385c369802d00ae0d8c7628e5901da33ea02bc12700560c3c2578125068a04b4016803300e6196c36982b7058207ec25e810f014e06f423f833901da1f0c0ae815b09be12d412f85bb186d00b60878c17005a060423f404b809614e4640847300661a7a025c10f1862323c018847f00e606f432e80a71c2e3b1a016cc17187e00c47318ec4804311f4093802b063a002402b82510096007c0108037024a123c5df802d00e6196c3698e0b00c6310c2588cab09d612e4287824908ed015e0258021193a2f04257806900ca00b46238c0f17ba015c63342519caa0024025831d024a049c01b8345177e00b4039865b0da60e5c25c8e0b00c601846218c0b196e094475c8cb0872f14e4655431d824a049c01b833100a60c74016839700122f04000865b1cae12cc5e884bb0a722f2c1288bd2872f0cc414dc417081a0a6a18fc1a10909092612484eb055e101432686250c8d0c76029812707d10af632d8e5700a60cca124c417081a0924297429b81820e6a128c417081a1344124c0bf073506061b184ac814b12f400a800905820adc052839503f504e60608008814b006400d848f055e101427584770a5e197c28780a50a2100ae092801500120104021802b024e060412880010cba385c34e813918be3a7460c4139802a0024021803f00820abc15e8253082610141e7802b006e04e460e87431bea30cc1b18c390bca18146944139824e00dc12481391d8606f46488deb193109466428c2918d6122c1cb424989163aaa0c0c0150012010401f8be700862fc4245802b024a049c01b8417081a000432e8e170d3a3b147298363037a073c060839e824b049c092829b189a09246528181096e09420c0c125053631340288181006e0c742e78c2a8493049414d8c4d00a206041248c870066049c01b810f063e0054032831d17be01cc615865d0cb6075470b86d3014e358c1b18d5a863f0c3c0928181021a043c18f8c2b071704b40208028863f060414d8125189a049c0288249190e)))) (q (q (ReplayFast.packedGroup 6 0x3aa274ac9b707da26f2749c43705d63cca1d1c40f07453a2e37884469d1328f416d8abc97271d4c6e981b105f62e4a72bc4d51cad3a1e1ff854a84db0bd4085826c8adb15742b64e81886210fc72186111c3213fc15485270c5d160621885809a4f029421f8d270a02390a4ebc2ed05d6275a693cd091a4e0aa43164e719e0631ca6e1c43109fe185253ec2dd0d06375c0768a7d0116370a64cc553193139a62e48dfd0cb509b66e986b90d8604640f8826c9ccf0584732c0bb03f5398e6fe86009cc303f40b682829caf05a40d34dd1891e381a584cb091ba22c42584c5511611394e0b086e1049d0a261448a0914020a1c5094d5b9ab62c42728c2871621393e149829716a5393628485670c2538be21e8f18828b05140d14e2b8212042c4604ced81f233b270fc5711d7d385e1a083e69c1b153464c4cdd85f63372584c54f1611382610e8c98848b0b2c1224e018876122a6fccaa1050e2ab26fac34300d92e7e16886008a8b165c1d683e0898f131c2a243e985f6058417c843907d22e7c13f47158e2a2d9427e8a928e2b13e438a46cf843a0b9c66086cf04dd37ae171855b0c29379606784189bbb126c2874c9985aa32646644dbf85fa10fc6df85210c61376e2ce8e8e9bab167c3184dd18aa62daa6e1c4f503b936fe21f84770d2e149c3184db98b623a3a2a4ccb70d9908c62a483af046134a61438cc0965f2cbc57d8d2915d92cbe6dc8d29165d36e65a9828b163936d6116827e9b6705846c7c2fb17bd2e9e1768ba69aff0ec42a54d698cc618826b1cdd30ea62e4a018c4df006134f61658d3c9abf0ce41a74cff9bca30940698cfe9ab70a1c5984d4f85ae196a6a6ccc91c0612d2331c2dd0eae1d7464e86629a8b16942f6402b886200aa64cc0dd193134f61768d35852a0c0a699c0f10b0e1c0a694c287051e2c3a597c295165d349e02c8d0d88663432692c5690bd134562a185b69a1b141c2b3861097a30bf45e84d098866185c30a85010a0e3932682c4bd08ed090e2a682428b0315a4308446f8c2611bc22f84310b01340626f81a699f733ec1274cff8a9a376267ec995050e26823a1c2fd0e8533ee15d83e899eb0a1c5994c9d85ba3272676c22b07d133a62c38ee099cb05b40fd4ce184560b1a66ecdd30ea62e6415d8b92848704d4121457d8b4a04041eb834d07cd11a624884e108d215f266cc5310c01335e633840f1c95334e0808ccd88763a3a273c4e7035d332616a842701ba0452662c6cd19830b9c1814cb785ba10b43418dd7196d2e4e17c8b92997b1d1c36a4cb781da38043004cb1885a36e47734caf8aa23642655c4bb0b7d32a63418114994b08fc69a46b7809239ba120c6b7048132763418dd71bca08f4612428985122bb41498b1c85130a241468afa99333834122456d8ada11da64ac041007e094a595cb2b16e6162c5b74c4398861b2a34cc5230d31054617081510c31324612b804504a92ebe0a28bae87970bcc1e58680991f10e417c811c99170b842bb84310c31321e17c83ca88f70be423d418f831e3462640c33917af10ec5eb4c7b8a3202a40ff4c739e2a07fa637c46f08ce16ea635c3a718cf0c8471044c9899216ea5d3cba70c41318e0db8f0c98bf04c409781fc89df0d7c277452b9e1e0be421c8dda8a4b1494295847698bb0e9c2178321079930663a98c190be60bc40858dd30ea611ec13480a90d8606ac100426985e610e42268269023901be170856b00dd31661d7841898ab161c2eb4875873e0e741af8eb690e321c443a8028973310e417c8dd30ea62e62628c2fd1e0d3136129849f04ad311e2c383ea8c0710a427c860282a3095424d815098871d4c2264bb581ce2ed261fc59f050130ee6f18c24987310bc1c04c37844a170a619c41108060f3a618c6a70605308e2908c22985f0ce41f14c2b81fa3bfa021c32f1da6010c0ec44c5898a14ba614c43f0c5e18b429086969847149c79c4c2185be15d42848612973f161c0788b9e983b06640ce81891ad1306628c8f0e982f0b746f2433b86760e72608c3ad0b2e157c38b41af835e19225cec2f908722e747874bdf85f22f7a607c39507cd2e3e16e8b8e9817089413e4be381162f8a03cc2dd085a01e2600cb8d03362e8a5ffc3fd08020e8a5fec57b04a92fe619c8bf588760e62357c43b0d5d2fce0ac8d6c97e30b746f2868b1df501a621f80a500d218ba123c247058d2fae0da86dc97cf034c0834be59ada34640cb8d4c97c719540764b8b85ba2e2a5f0c5870c452f7e0d881fb1c0a02a428c847b1ba23c3a35fc2ff0d7d2f761df85fe97b70eec6ba4b839aca2e0a5ecc42906da18025ebc74b07c505d60bb871d02ea019c1f34b838e3a3c5c1ce464f844a2e0c36085f90c9d2f562178ee497a70b442ff4bd18b6218c25e7c15703fd2f2e16782cd11dd2f2607885d08c9f089436082fb0bf6193a5e2c571178703ac12c4bc1827e07725dfc6330afd1afe29485230d7d2ef619d83488d5f1abc1f14bbb86be14842794bb986720d225dbc2e11db10c461888646976b051412c46598aee19625d7c0e704a52eae26f85ee974f198c3ae4ba586720e725cfc44d173b374408e4b99889a345408e46db82661b6a5c0c2ed17012e4e7878e2f08f52e3e6eb8683085a03b4300808b09ea3a7a5c5cdd70d060b7c216844b01da180415d8dbe970f) (q (ReplayFast.packedGroup 6 0x17c3e983310bf617e42058411025a0d1c24a847709760f8450d405d97ee2fbc1988033025a017424a834680bb0cc42fd85f90816104402e83e1180a17343eb8a2b02ff393423b405d98660cc42fd85f9081610440bf83e304f62fb402e8c2717f61b9c393823880bb17ec2fc84bb08ee01743ea85e10776300a0bfc7d708ee12ec1a340af893e05fa005c00b015d05fe01985f90bea3b5c619857a80eb17ec2fa850e80bf00cc20a8403070612141c040538072017a007c72f0e621c6c335800f012d00e6096849504c500ce0298033193e00e40d08053025a01d424d8cc30a7a331a03ac5fb0bf20c3c78640538a7e15040198039034217e46538ce30a720c3c24d846319cd00ce0198039034204f45d1403382fe0f6c01986e3094a09e2019c05303da00e40d08c8900660af40bf807483db12ac029817f1ce504f62a08b9a80bf1b8c2618ce70a72330a01cc039034d01762fc85f70b6e097c3aa403989ae04b424a826300be07b402e85fb0bf21b8c23b803918fe00cc0bf85f90bee04f413285e3197504f66228cb50c4e1a8c142813c807309ac01c84df02fe18dc2fb827f057e22ac2e68c4a857f102c208858b07c2224213fc2bf057209fc205841107c220fa01cc17f18b600e472f8d0284d7137c2fc85f704cb16d408085b680bf3d640f6812d174612541318b9704ca2e2425b805f02fe12ec5d6860f07dd09961318b97171209945d684b700be05fc2fc85f704d635f42db426b8bc62eca132cb97171205fc31b42638bf617e41878d0483db069c0f68c65187a05fc13184b904c9098e61e817f04c6099672f8c7484c705fc01cc5fb0bee14bc0f2803883db17ec2fc812d061e3d6463684951a09017615f82b904fa05fc2058411025a069c24a831304c6129425c84bd07d601745d68c7918b630543968cb480bb017415c82bf04fa09ac23c82c3057207f46228cad04ca07b223cc2c3057207f42fb8479180e315c1338aab0a3e2cb223cc3ef04ca1a8c3738e5b03da304a135c2c3057207f415f827d187a302463a826b03d9098e09682bf057209f40d38495062617ec2fc86e308ee0c3c15f82b904fa05fc1318b8d187a319423c8c6084c7102c208830f07d6098c6038c5b04ce20fa131c30f081610441f58263182a18dc606426384c620fa23cc03308f10c4e2fd85f9081617dc25d85bf062611da0f6c1ed15551b9629b8cca8dc717ec2fc812d061a128423b46df8dea1a2c23f46bf874a13e4253460785da10847ad44878a3e0e82199c5f70d7d060e36686d100f71a0c6eb86f100a31cec612404f851e3302002cbe5031a060c68840038f921f2c14387c68003178c68e85e300f6350c0288d77009e181c69683330dc61b9437486710cfa19940388001000600140bf80b101ee121c0f2825f02ee35b2303c5e31af601446bb84df090e35b439c85391b1901461a2805080f701442f1807b068a35da03dc5e31c7a35b42f18ddf0312014c082807b1a6d01462f18d751b0617846c88d1d0c0e1b7c332803300a235b4038804f1a8638f626f827a80a3014472e4d798caa372a5edcbdb1b21348621a8eb11df9065e21b84451c7a113203bc0771a42065c6bc4401881e10041e64f5d885e0f327adc2d1072e307438787191bae195c5e985c706053afe1128ebe9eaf15ac77f4d278c66349a7aace8b0da118ae17f862a9ea7149c21f83989c9b134c1a3435b8a020d6a6bfc2cb1a69318e16a81148cb303ac32c4c5f85c63932330c1b90cc11c2e210870a817b02f4631422f845e35fa160c2c1004213d415781de82bb317c0ae4f2f88723cba363c2f30d8d129e21084a698630b3c618447385d211ca76fc4351dbe110a7a8c2d9022d3d2608086d8803b007400a80a69e7f29cc79b8a569e7b11fc52b4c319862045a6c0c0e11b01033606681069e67108c20f88d29e6310d421b89d09e43102c1cd4f199c060fca78bc68301da022c16f81df0576112a6e7c44b01da0aec6e7473f85d61cfa128c43705f2094278ac70f08893c4621d83e28747101c1d1468d8d1a1112786c4cb08ed3c2e13d83e09e0f103c20083d09e070b6408a4eff85c21862758ceb10eb53b7e76f870c9df710d477e4ef985660aa412a4ee3825a3b8a779c2ed074137262058415073130061d58dc88acb08a42b2447d85b211f20cecc01033206746364ee5859e045a771c13103b53a4620f841d158136061d78e909acf04046054d418b162d3268dcd411b0209ac6b349338846107c20e89329a2f162c48d49c3939e0fb44e14d1385c23ce430c4c1d886a09420c5cc1d1a2e062c0cd8d129a2f307468b81871a353b860be83e09db303c47614ecb825a3b2a768c0a100513b3e11282fd04f937261138dc89d23089c7484d0f8842108c20f893a8acb159468749418842108c20e89409d9b2cec537847f12593b2e09781a29d531a0c23f4e979d2e3aa44af828f12ad3b1e17e85a91b693b1616782cd05a223ca346c68d02393b0e21b8f31023937a62fb82251bd13b0615d82ad04b53af60a5849102b53aee5a683ed16810186030806318153ae62108bd29d6f108420f8b3c9d631bc42224bfd825a04cc23a846517f93abe09282d11be13ab621b811e9d5710dc17580649d530a6414689a29d3b0b9c1374e9b92aa0a344bd4e9792b226c4148899c823710dc08d42ef85de) (ReplayFast.packedGroup 6 0x12a62ce855b039a0d9a01bc1b11c4607ec6fb803703b10c4e167831309750f563418dd719fd0ef66e9844887730f541b84367887a18a20e9c42701ba0ef20e6c5270a4211da065c1cd03a60b1a042c74b1c2900fe042803f01950d5e1718deb18be3864281847684c3130470c84eb0951088e27584c308ed03260648261044619ec07b4083886e0b442128bd301061a04386873a810710945e982d10c020bac21b85f10216374c08f811d00aa05e41df83b51b961b14341808309ca1c3c2228365016219cc1ab4179884a2f4c16886010be2110c38786831b9603b406b83b901b601f4722864106ce199c0bc45bb883a110a2a1c7470e9e374c32a811f0537305c14d80ec81fb03e407e85be873f150c2ef85ba849b10fc1af8521073d010602081d1049a3ca20bfc5bb1bd216d2065c17f01951bee0bf8d128db705fc36d46f582fe370a374c17f1a4d1b9e0bf8e808adb05fc2b646e582fe36fa371c17f1a1114960bf85248d3305fc34c46d782fe308a369c17f10e901a60bf80688d7b05fc61443c982fe0f22199c17f06651aa60bf86a88c9f05fc327469782fe1a5a0aec17f02b901660bf805888c705fc231404d82fe01322d1c17f0b451ade0bf8e248d4705fc79c468d82fe3bc2335c17f1ced191e0bf8e6a89ff05fc27f44a982fe191a23bc17f08ed00a60bf802882bf12a40af4637887a1674314400f801e156220ac421086a1052313c10507c908ee630823b192506560058195171a064c5c24195801606540cc8c1a847f002c11f8c1b186a08f45f4423f98ee08ec11f8bee80c305fc17d81b1044a1b044f0810f05823254014806119c9183e1a085928bc30aec15682528bab01242588e9f1cdd16fe0bf809b1da100de0bf849b08c500260bf8037001116de14f83028af70bac761453b8cae14de167804e898f18f438342b99ba61d4c22482b91df90e5e709839689770b3c0f644b7886a1722243c2f7090d12ae1f68f36894736a429b8da4882b194430042c3858610521f9cdfd07e50bce17983a0893f398c78744858152120e04580c288f302a423d44158016076a208c2f91dbd044e069808b0225102e1708f0488070b640e3811687df002c16182b103b50f8e1d283a087b70b4432d43d98c661d0a1eac6ed0e250f1e1bb830287833aa438743bd99921bec1e343bb9bc61fd21c0c56b06d30b8412b4347844a0bf461f433188620f3a189c6a702290c3e09f8258861b11fc7098446857f0bdc76f42bd85da307215cc0f10b0e0f9a13fc571094509ee15a81d884f33a2c3a7426b886e0bc4346413d827a305a132cf1908fd098e094812b054d08e621686c908a107b6176830282ff0c341878348827b380c22840af8a9a034c3fc4075811601e202fc3bb077a1fe202ec45d08ce144a01cc5771d7d00ce16d84fb0842180200dc049001612bc73c400b825a17e42fd803300160c3425086b70dc608cc00d805d18d200e4661805f1cd61b9202fc30d0bf61054162840b0806312402f84c717361af4668405f9892066c64f86370a6e33442608cca807300e4005405d803632fc00586e318d217342ea8cd10976330a029c5a107c100ee16e8df108a1006e00d800b0dc615040298ca7097214e4656401b866217ec005830d0bf212840f6800b0dc6006c09e8539174612e45d4401b8a7e00cc2a0853900ba33dc62b801b090a0f6401d405d80161b8c01984b919c6313c24283d9178d00ee72f8bcc80731b8c01c805c8037062462b400b803614fc005401b80360d2401c8ce30a82002a00dc05f04c9002e2fd85f500be05fc0058c9f007209e2005c3311b92006c005833100661054205839b0e7231240c38c68803700ec005805f066200cc2fd84150bf2102c2fb812d015e08e424a84b908ee006c74680750a5e0e6c39c826318a6061c6384263857217dc1b4887d17be1eaa01dc03b015f0cc46e4403b807600cc39c8c410016061c630403b86621054790400b8076002c057403b8016017c2fd85f5092a00ec2878c8c815f320c2a08c8880bb12e46e4403b801614fc641400b80be0c1c01985fb0bf217d42fb812d00ba00ec057848304c61254005836914421f4c3e68a231cb211dc36b84a509a612e425d8a1f0a6213dc68185890e35002e1318495015e0174069805f006604b41358c330bf217d42bd85830b8217841198cbf19a231a41de800a84d7034c2fd85f9080617d420883d5199e0f0413d84f91449098e057805d01a6017c01984030bea1044131849f07aa09fc29d8ccf078209aa13fccc319d60da41e08a1884c702bc241805d0076017c18380330bf617e42fa85f7025a098c661836914421f4c3e68a231cb213dc23b86d70a6212943698ce70e3639ac2608c4f19e2163469542638a7a02ba0bfcddd198d02be02e80d300be0cc401985fb0bf204b46198263093e02bc13f83bd0faa05fa13fc5fb0bea143c66d426380ba034c619805f06620d1c132826283db39ac6e4405d8066100c208805d1dae0f340f6427b94421f4c50c84770a9e134c50f42798a7a330a0f6c1ed00ba017c1328cc700663b5c66785f5197e0eec135ca2509f22862132c5fb0bea37720f6c03300ba3b5c02f85fb0bea07b41b48239092a143c131c495006617ec2fc812d19f2098c23b84bf0972314c72f8cf684c71f541dd8cda84730cc41a341ed8066))) (q (q (ReplayFast.packedGroup 6 0x10dc3b08a0705fa167c3b4844901e20a04116859f0f9e1b9426c832706a11da63478dd31bae1c343b3cb9f0a7e11123b0c75f144200f43b0844904d61a3c6eb853f173d1d8607885b514351d7e09682e3042a278a01ecf33083a108c01e88d48b8f14640eb4471859611c2065c00b019508ee11d85c68e3f04046dc46d385f6399a367c4dd0e3d0e4e00583928d7b10c43eb403985c200e22e3c00b183d150e0058b848a1f002c61644758016306a188c5f506210816159820488e30a1c367446588761b4a1f8c48f1d79016e17e86bc807b00f4211805b0d96374c1f888d680b70bac23288db00b61bdc2bb8d7f11990fc617583f1023e108c01e85f50ece02a41f144658ad21bdc02d43e38096382c087810d068616fc014832d1ca90f1e21e8e3b06b6177a0ebc3590c8504ce21e85df0c5904c6116854a825f0e9c261412d8c6600aa08dccdd0d95016e464821511a100f6210842311b9009e5e284b104fd00961e38442803f0b8c2868e7a8007000c00f820f042e3b2c3e1401f8006202c1068ecb0f95000e2a1812f026204b4001801f014607641548e64803f00942388465026204b4426801f02621dec215802509ea008409781330116075c03c88650bea0b1c17282ff10d203040ff885b0a320f8a012c12d02621dec77181dd1b9a0b8c04580a310ca03b434587511041000e2a18217178e085c01e8003026204bc17d81fb025a3b2c3f082e3003303040ec4003826604b402d8019051e000c76587df05be09542b587e080332e5c167801910fa227c5cd87b8803311c42328131025a006404581dd003f0764171850e80332e5c00c40039d96000a00cc019003e009c0128c3108da108c438405b9d961f2201ec12d0262085c09785fd14fa00f434782a905be07ec02d80a90b8e046c5cb8474823704bc0998ecb1d061e643ed80f10235171e16788748b0710a45cf45438fe23b2c10b87be89cf1da43fa403d88e21194098812d03b200f477144758f463ab4421446d885630c2122c287043a0912212c6170c32179431e42bd8e1e122213ec3a7185d021619c8084838f0b3c215811483270b741468302824714e4222405b80b6109441688330246064c09783d71051064e40d827d05ce108c1678bb3198200ec618854d0d9a13d404586831b96034c0c98bd51049064e167812d04ca20fc3f541239066109441881230eee206c17381c68247109402d83b3105a20cc418812308461ed417582bd0ba6064c76c846c857b20b4212805b076620cc09187b505d6071a0c9c8310266171c2e982bd0b8620da091c75f02461fe475c87471ba61e7c1758437023e112402a80ef818e150a02dc05b112203bc41688331062209c75c874f0de22e8c21b879e81df016c013801901de10940c98789113d064e448846508ea160c3c08193110e1b543d6419381ba0fb469c405b88ca11d42c18425059e04bc3c6805b110e20cc66486830d9a224c3c28303050e0f5c424405b804e0064077805b104e064c3cf427d851a3b2c3e34193859e04bc09682eb086e060c1818ecb0f8e061c0c98211051a352c69887eb10360efc13e405b804e00640778d4d00b6327434787ad03831f14224405b9a9a0b3c3c887951a9a17c416781090d961b343418dd71b9603b475c845101b2035411b8dd30ec2048c3d682eb086e2f7c08f86c300b607c403e81c109cd1e563fa87ac8f2304bc0968d47194a35aa3c6c425113e20b43c4cd4d11011e1617587b88f0322944188d4d1109071e21682cf025a0c0c5d9803b18621b340e38a7d0fa51dde14a828f10351dce12a80af04a51db60698ca88ed31b2c3b1cdd30ea62ea2212c78d11561ddc3c882d1084a04b45e28773050e1e245e382e7025e082c3b68763086e0dac18180f10d961e146e987530b6a2ea43ca466985a219a42ff44258f221e04099812d084a15342aa87730ed20952212c7910f021094455877705ce1e4416885ff0ea2195c18188ab0eee0a345e3478d91561ddc173878d051e2e243c687910ec62f5c3c688ab0eee1e4409680eb04b215345e6878897bf10dc1b54bcd85a23ae43a88657009d22ae3c88bcd0f1a1d8c3c2810111562f5e3b986d50f1122ae0978133025a302c15488aa8dab10841ddc2d1052a0eec36a476985be1da213ec42105d604bc09984431d861c3c0788dd704fa2e7c15484f51dc52f3609783d70f091da63b48211178f3b2c3b34bb398760c0a5d6c2cf17352ea623d8c7b1e1d2e8e1f685ba973710dc211830318621b2c0458dd316592e5e17582e70f452e36210844297131e047578790965b047c05480c2945710d43104a25988612ea0f4c7530d8607a431047b58f6a15443cf48ab84a603ac5fe4891912222944198553110d224644888270a9e20c2448c5510aaa221243ec50d05c63b8a410c8211a9e213243ac287107f29f4662480389be17aa3ffc0f1191d0f5e08083d68faf15a46ec45b5887a376a236c46d025e11d4099827d05060bf42da47d58c7a38623e9c7ff0fd6154440147ab8b621cda3aac5ad06cd1d0e1438e088e7305040d147318aee3a62397c1610dfd1cb6100846303f50b0e11280610bf2002c161804d04a91c9e2d28e528e3710ec19c851686d70dac08e435b83720d6a389cbd7073a03c428c8b9c8ce70c545dc45df8b5a169c23b44e58d1212ea261c3391e21) (ReplayFast.packedGroup 6 0x102432148278c4a098240dc81b0f5d209643083ed10a520861a18f1087730c14184841f074a0ee42444401864210041c1427d81e209f240dc3ed0f6d202e44783ed10fd0f16182830b083a0f123fdc5b110162f423f0c2150ff6083c3f0480b871a0faa3f8c28f052a20f401c882a8fd718fc31647e19dea2042364c3a50d911e76107879c8fbf0c2c184810b086e39123edc21510111dae319886a80971e1c3c5876b083e1074210877f0f061e4c2fa804a87c702ec1f147c78a3202ec0eb476b8f161dac21a87c70ec91dae3be8797042a1dac77a87d7841e1dba3e9c63319bd1f1e2f987c68fa315a437b82150ed51f3e14a882e8f9b08543fd47c786160c240858e44859b0b2c16687750f8e1daa3e4cc17085a3782025c7c900951f2e11283e8879f1244014832d079d1f26086810f060a0c1c6508c8506860cb401447c78aee1bda3e1c04b07c602e409c47bf88721b123dcc5391e1d1b2618283090d911ed628185de8d930b4421486c883a7154c0e946c989f21b2432d46e38f6e1ef43d781251a9a1d443d086570a6e30dc3d2407586421b8c2a6865f080213d403a8e4a8d2b0c8434d840d0a0e1a541114371860a0c24299853906e11eb6085830b06120fec349811c8f470b443fa479f991e0474175886a8f33167470a47959ba61a44365875b0fea173477e479185a217c4085830b06121b1436587470fea174c5e9478d81e230ba3c4c5b107cd1e161d38305060e0ce46518ec91942365420c80ff01f60ca41b080288f030ce43c3471389f2114237dc3391b351bd619c8712831b3624691818d1add1ba617d816103fa1b9e15d83e88dcb2db45bc894f1a9a2c4a1b4c22506d106fe184830b0d5506be09481bf035d129e16e84a68dc710bc3fc8c2501a61d3c5f18d568db310bc2b48401079a30e41d48501056d157e5848b0f16d215545ba415b89aa04fc6e683f102b606d42af82b68daf0bec78e46b785da0b443038421060617342e98d711df51ac621a843713951ab61598dfa8d470bfc702469d9de614cc25346998a663bca077c49709da0ada001c00301dd0136001804c8267000c09943c780060f1a1f1c00307c500fe001803e81fb000c07e42238006088a0e6c0030399177e00185de84c3000c130435780060d5a254c0030951018600180608b7f000c2df469780061bea346c0030de9193e00186e88c8f000c373456d800615b2320c0030dc9176600186e28a4b000c29245a380061a622c1c0030dad1196001846480d3000c034405b8006016a1e4c0030791150e001864e8a1f000c34b431180060c4202cc00300b113fe00185a28923000c35b447780061a8a23ac0030d19103600184fe856f000c23b40298052000e15b821300050ade76587cb056e08543df42b7837a000a0c2c2b7081a18ba002c0051ada35440c28d1c86371d4c6e98439063604721f7c0f1188d0e4e6e98753191e0c6e774844c8587050c2ec42b18682014a05fc163017e07fa142cd531e1509ce219861882ef35940bb8628847f09dc13982c68477031c02a86408433015403e8d58833b01ac1c941798b3208b414041118922123c308408383a2072c13a404d821a1a34160403d85da10d46b4403781860bec7a181b103f605b40bc802d0d1a043416382c90146022c711808301de093c01e8961115e00dc4ad403d809a00f45108a0311ba10ac08b868105d60bec2368cdd052a28dc51980f9187d00f6026811109f200f450e4111809a0bec03c88d3119a196c3a3875119ba195c46f87f5052a03e461f88da809b285450788d1006f13e403c402d87de17ec17d8e23036207ec2fc8647091e067417d8f43056217e401b81b107de13d4077824f005a022c4b08079115d00b615882fb0bf200dc04583ef0bf6388c0d881fb0c8e142c24c848f009a13d42fb8f43010605b40bc851901de093c0168219059608fc06981050502161c0888a3700f2237a088c2eb0872188c3ab86831bae0444469858311b908665018079119900b60de81e513fa08ec10c86ad0d621a74142802d08ea143c18d854282f30bec155822b045a1a3401b40ef85f606c40fd816d0bea0b8c077868d021a3382077c2e30bea0bec0d882c11c6e00da041c2df058500f617580ef143205e41f68a1f143608544f1803d13fe0b2c4698b9b050e281c08083390db100f60778a190f9a1f4401e8437037a234c3c08a210ed21124078820f020e020c0698d790e9d1e060778a1902f20bac01e88d3059e0b7c50d8d8107da287c3e785f50ad620141078b9b13de018450387810d02045c04583c9018505e63c289ff02f2083c4f74785807a10dc221870f0d0603bc50c8cc911a505e601e843708861c340bc8a210f0a1e04503821513c60b8c2fa87cf00c11e16175803d086e009416788d28f030a3c6438a1f1436288c3bdc43d0b3a18cc17f862c82f30bac01e8437088608543878dd71d86071402a80ef14321f343e8810b02f2234a38fc43d0e3d03be3af8a1f07661f343e8803d05d610dc3c08a2105a21b5410a87690ef627fc4f1811f08920a3c07582df00aa281c77588d30a9a2f4c07787f88f031d7c50f84310f021dec16589ff0e62286a3c0c295051e27fc01c8a068ef70bac21b87f506d61b2c0788a1b0eef374c08f80a919011d862d28cd28ebf1d7c5118f2d14351d7e3af8a21007a)) (q (ReplayFast.packedGroup 6 0x34c08a819b1e690d161ee834505d61394090815f0862091421b87830e6220e414a836b04fb10ec13e43dd868a0bac272812102be0f742328dd30d9634d4027871f07bd119612284370096108c1ee84e5087a0bac09083a70862112408f80f101523a3c31285a70b62155c2328d348aaf0e9c218804b048a108c1ef853708cb1b34341811501a60f442b9846487bf10c4398881c87bb139421e8633024217d412284370096108c1ee8445041e3aac3868815042a02a46e982ff1002112471180f10c4a3a3a1eec245074a1f0c43b434589ca04842fa8245068a0f741d287c3109d0f7627281210e3e20ec21e82450096108c13e826a868b1e0c435419b8f0609141d287c310f5057e02582cf05aa10c439888228243012c12284230aae066c09082a1059e057a0cdc5570096091421182a305d6057e3b587de8243155c2728245086e012c2118305060e1e1c090815f01e20f7c1ee87ad18fa0d3c2f184930c86177c3128dc682bf0914025842302be2f9c08a415f848a10dc27287770d01048602585570f0e1dac122843708460424185830903361a043418dd30d8a1b3408e830301e204840af419b848a012c21185570f0e1dac08a80d317361f140cd415f860a325c02582450846041c06981150d06057c78a419b8aae1e1c025876b048a10dc3c1842308ae0c14006800708a611243d68dd30e1a11140af8c970b9a163c39e8dc11721057e3c18457001a001c229830702be0d146598b950b9a01c4423858e82bf057c2a08cee82bf1e0c22b800d000e114c22785cd0b1e1cf437586650e4a01c45d0819b02bd04863c184570022003422985cd04ce04842c7476b8f0609143b588248f0f012c1228423086e110c3878683022a034c3bac7c51d851a4e39a81148aaf091402584230aae337c3ef4557848a10dc025842302120c2c184855707f61a4c3458775048a012c3bfc78b08911dd60258245084604240df870f088a1e0c43587751049155e18385571971190e3c182450efe22a22abc33909cb190c12284e510161e1c319855719aa09144058787074a193c43645578aae091421b804b08460424185830907f61a4c0e0885686d315ac1b445578c860914272880b0f0e18cc0258557059e215a2abc0d3048a10dc025842302120c2c18481150d021a0c362870f088a0c141838c9b197215041a28cf289cb13944478245086e1e0c025842302120c2c184855707f61a4c34582c910d61e7c3c5cdcb0e6b03c45f342c98ad210c40258245084618cc096858105520b2408a80d307a60f4424c84070c5a18bc27580588aaf13942b48245086e1e0c2ab886b0f1621ec37b80310e691e2e3c18245077213f427a880905c6391a39ac7e3042220222abc569076617f422b800d000e113c3198d070aae1cd433280711761190e27282450f06012c21187df112e1f4c44744e5848a10dc0258423060a0c2c2e0864310161f7c22182a10e1e1c6434185850cae045406984e510ae21fc02783c3107a15341b447878f06225a321c2450096215c16782eb0fe22e6a201cf0f08f6323c22685190c8508f62b88c5c801f08f4201800e8f071e0c122804b06160c247a0868f0eae1e9c787847b191e113428c88570c8702a407885870c851e0e12284350096108c18583091e821c3c222875705da1e0629c86208eff0fb4445477989523a1c0e64775848a0e94327884e8ddf08b41b744e590fe20ac1e2c2450096332406e86850df20f121f4c5a10b2e0ada1b8c0d30d790916025885d048a226c1b8887307d2109c2168883114215a43ba446b874e38021f4c7b310ba0fa43bc88a300960424184830b0be61acc3ad8efd0b0e0fec34986c50d9612ec235879f08f620440788267015221147298ea70fba0a4c417437190ba012c1f4830906161de445185f3021210ac36282ed0d661d6c31086ef06e10fa63bc83e9114509163bc88a3048a0fa621c87b2848b1ecc42e83e90fba0a643bc88a300960b3c176836b097603c43658753048a3bf42138587111a333444143e980960fa440887b308d6109c216842b1106228443985f50f862232235c04b10ba1de445182ed0be6042418583090d660fec3ad869308d50fa627288450f66058442e87791146012c16783e909ce08943e744e590ba1de4451804b051e162c2728efc8efb012c084830b06121f223bcc7e110b91dd637b87cc8edf0d6472544ed885602541758c3086230eb438b41858bee18bc0c282a9062210642768e188ecb08741458c9883c30b8c2d685df08ee14240a581e08d570d7c28187208c1730445bd82b68b8b17142ff45c986720d645fa404b80961e2a166c43f0fd5048630580f680a710ec1a0805307ce04841d1424582160c2c18485f30f7d012e025841d0f0610843c98245083e1dfc3e8877c848b012c2108793083a1e0c20f877f08361e3c3c387f30cb2317406987750a9a1df416682950b921c7c3bc8cc11bda09122e4c04b083a1e0c20f877f06420c14183863d0f02365a025c04b0b921e5c2fb87650efa1f5c3c783ed0d561e0c3c380a90f861dbc75547d78efa17243cb87871e3e1f5a3b7c3a50efd1aae02583ed0f061e1c19c80850b4e2ee41ce8327039917263c384350be60c2c184876502160be435587570e1e18842e4876f0f8e12243bf403f874e1c6c1ac8c67007e392a414c0a90c87) (ReplayFast.packedGroup 6 0x108c49746c98846107449346ab96922c0466489308c4b0b8c21883a70876169c2d6862508a61aac20686188c930eb4229410d821a31622f2c2e309a617942298618813b192404e80288d67124c197419b86722fe45dc819b069d1aa627c8b9e80cb10dc03246998e960faa33ec43d0ff519d655d83ed156904964c08989024a261a332c2ed0e1a2dfc38c450b87fe3a82282c50b0a0a0ada324c6490051063e0c7818c8cbb15ac37b42478016091a326c4d309b20ada195c3a70ada0fa41958f5c8c9319ac6a445a18b42385a322c3ad0a95190e1d18f108c57374c3a98c8f089a03c42c383e71aa62ea2308c1011d4d17e609f8f26898703ec2614595841e261a2c7c2cb1a51161638c86571afd03ee07f80fa896b2cf459a84b515e915ce0d881d88ab326ac1f689b081f703ec014448f83b207742478d2e8aaf0fb40e245478bc23b5412c4545827e37bc0ee86050e4513b60b4831a89cb12e40ff44c982c236d2253c16f0d5100ae171802a88cb317c02c445b87da2a0222cc0590c55004e07b867d0025115e31982a488ab108c20f893488a7142428182b6889f15ac3264441988614da1efcb511a822c6a1eec2d1193a1fd213ac2750a8e13221eac2d5022d0f2e3418dce833f251468b8948831f067c0c743b98ab21ccc1dc43c58bf238da0d7c14b056d001e00381ae8477001c11d4219800e086214dc00705350f0600386488027001c00943bf800e1c021dcc00708b50e66003864486db386c1d583c886cf14645d3435785ae1afa185c423128d0c26112844a80d310fc03443078c66317c034c62d0b2a01a2182c6cd0a6d0b2616f813f044a1dca13cc65b074a09e215ecd9d1c222e8a157c699094d0a9605283568543015405582698d06375c13442718d961c343a38303171a174c75c4269800e0b742168c17022e196c06380351d69091617c85f30216374c3a982690d8506fe0f382a6830b0b44090cd610d12013a06fc3c1091101c621582f908da0f2c772404b856a2e62008c0070aa201546f987f90e9e031c06c865501ee03b46aa867a801f022c618400d8d021c343a380ed17b21112003c00f0f62048400787a70f061ef4122804b000e00343db81851035003600781be800f003c3d3804b048a1b343418dcb0d961ae43c187bd087a0484211810900220034003830b060e0c2415087b710360fb41d3871f1c2a0ce43d285871d920b9c14780f104e21c0c15280df0d8a19d4220865d00e2347a150c00f0f4e012c12286831b9604843c187bd060e167415087bb059218cc3d78367014a0ce406e83bf0a421e8423b8d9e8543003c3d3804b048a1a0c6e58dd702420b3c61286c9077e1ea43d7842f07a90486025800f0f4e0b3c3c187bd048a108c3d881210f760a8436686d10d06375c3788ee50c02111c04584f517b21ea41ac867f1c6a0ffc3cc86e28543003c02587b102421e9c3c187bd05421edc29b87a505470bf42d882cc8543003c3d881bf8f4e1e0c3de8f1f0f3904863c1800f0f7a10f409084310f09061629b871f0f49048600787a70f061ef4025824508460c1418587af078a1e8417081210c661edc0c284470e1e1c6434185850cae372c1e1853701a6153477587a4830b003c3c187bd0f5e0f143d082e1048a0e943d4815f867217241ac871b08663d4c41385210b0603041c58311056d048618386fa801f012c1228423001e1f7c150843708861c3c341811501a60a8c3ba400f848a10dc025842302120c2c1848185024217c416e83fb0d6606fc345874f0e1e3094300873b001e214a090c18502be0484122888907da229c44a82618b3a10f419c8bb90cf20d3c2a283990337124c0e6418582be04841228437030a17c415182a1112a0e9c21e819b0f1a04720cdc121048a10dc02584230d1e374c341870d022e045404580d319ae066a0c2c12100960424184830b048a108c21b86b30e9e09840c2854d184a22541d381bf0e1e319c0cd426180960424122843708460c2418583fb0d160484069877d18c603ac41a4185809609142118437030a0a743e287ac830b0f4c025810906120c2c1228423086e1acc3a78121030a13d42288261064221e2130c04b021209142118437037e0af20c2c04b048a108c21b8309061604241fd868b022e022c78381bf0e1e1acc3a783b3024238d40c284510337122443c418580960914211843706120c2c08483fb0d16045c0df870f088a04841b68879109e003e025810906120c2c1228423086e1acc3a78c25037e1c3c22283fb0d16045c1b681150cae116422b800708a6113c22a82eb06061e44007415f8242091421b87830096108c084830b061222b42f882dd0efa0fec35981bf01a61a2c3a7870f022e3094300844501162f642a6873b09ea21ec5ea888a8243139409083a70862057c0cd843d068a3d2c15786150ac209841b3875503090986130822307c10abe21e82a9055e18bc7a38132868b10f41d384310bea184470c857305520abc0998f450c5d066e090815f0e0e10c42728245086e1e0c0258839033622a41a280d30fe621ec1dc8e1910d60b8c14a84ed10110ee612284f507710d1602587830e0e20e416a8245084604241858309022a1a0434186c50d9a0a8c69a886a83371e0c090802b10d60b8c3ed415f824213942fa8245086e1e0c025842302be0f741a288a90d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x126c15485e7039e184a1cfc39f16ae1eac3b98ab9104a149c53688370b6204042e182830456059c23a86e0873f0e7c3948842873f0e7c080843b0a960b8c1f0884707ae3d242d2857d02ce0d04405c3e50b7a202a423c3e10c7a1c7c61b8815841e1bae56f8985159e2a8414a8cc90d4e1cfa370c5b105fa0b8c37085c302ce08b40a6454b8a961bac306c2151529152e31e87ab08af209440a439f929e1eac40e4307873e211c5a541dd842e28c2052cc5f05c6029418384570566152c72181dd0c25152e1ff850308a61834232854a908f2dcc2bf88329087085454a83e11037083c571475d842a2a542bf8814873f0e7c3198b72873f0e7c5a5411385c6044a1cfc75d073e20d431e439f969618f4421881b0e6e14b405d82ff0d4a1c8c2368b2f0fd20b8479182011e7602fc0b282bb073e2ebc12b80e10051210e421884594da025449548438e460254544483f841e27d241ec21711b120ee1078aa090733bd440e475d8c7a1d7441a8b4a906f083450948359dea20ce1078ad690630a64500482f825204ac361481d841e240a3aec63d103a206c3ed875d105a29b4548897113ca0bac14c846c905b0854415c2131425206e40d88258412085455c481d8c7a20743ed875d012a29b4411c21713c920763ae8095103729b440ac20f14891d764958723842a23ba363c51f093d19062cf86408bc30bec0b084ff1b6915262a487a283eb1d4c6e98d6319ba2ea40fa8c728b6f10e4175858b051e164477e80a90eb21d740ff86bb0cae055c2db826e815f04fc6f78723015e17821f9c3f31dcd151616a86c6822715140898546902310ac77240ad991e11ec22680c7015a162c009480b875a0532220c58b08812026292833a85870b8c28482c2900305a477647fb816a00a23f9c789182d125e16f813f1bde2f0439e82bb092d1fc6063829a8aa3154414a84a88fd7323c3c4847a8fc710a41688b810d511f862108b9e8fbf10d434086830d161d4c38787511e1e336422247d7842a258a30cc3a50fae037a121c1db048618623eec6bf14e11f6e05d81611e451f5e27e8d988fa71afc48347b7836e1eda3e8c2bb055a095a3e7c56b0a851ade0d886d28c0f375c1688eb90c02153427a81271e2e233a2a1c13f0e46044c12c42c58a860b1403045c585a20bb421a86070d6e09c436687531bae171477d46898d12013a3e6cdd7006500466f987471ba6323c008847a8f9314b43dfce3b19d207fa36ec1b10ea611342c38f0f0a32374c23d80a9191e03c41f7860f1aa6114c36e82c3056d0dbe1d6836e8f7b036406a82188f7702ec37a47b785f639b23d9c0b700511ec610a88e48f5f10d424447ad842a238a3d4c21711911e9e2c788b68acf159c49847a581762e922bccd5307dd0f8605d8002801b0b7420f800c879b358c65e419188760ce41d383e10b4e2e940c881cd064e15e41e647a186720fba3cfc51917491e76061806d08e907762ad82b6829b11d422981df03ba06d4335814d056d1e5e38683ef8ea6374c21d8f2f191e113420783ee8a7b10dc06f4401885e1002041c00b0105088e7518222849714fc29e42478496091a232c63308c9132617d84c88ddf0b7c77b4307887e0c1a16bc2cb05ad15be175856e8b33166437747938362093a0cec4af03391cbe17d872e89530b3c5d9436b85d60daa15cc4350571060e16e818283270b9c0c9406185be018224dc633095102165d2849b09820212174c2e905da0bac4c546898d1234fa3c8c2d1059e24ea012c423059e0092201c7570d1e100a1f5c2f907d51a6621d869887d70ce421d8dd30ea6047c08e80a901e22e943a5851917c20faa3c7c2e108ee18522b3c47f14e512a62b384a88f1b108c20f88fc8cf30ce470586788f17024c3c4c0c704310a9631982a48f0f08344ac47858ad61c8a3c1cf3d122d14ee29d87188efb23e42c788f68ef311d46f7418f8672063a111ce7f04451dd636e84768bf71c742fd8f108797375c1e54199896636ba0c4c2dd0d7d061e0c38d6d031234720c3c199030d05de21e872902ed175e26785d687973b6c1e5440b883e102a15fc51f057d17ee38e8ee089df17ec27747458e8a131224dc3391c16126a370cdb50dc21dd224dc33908762e940c8874b093514be25f8452897313ac25c852e892f125c12d4231868208c23a2c1b50e891dde08087888eeb114c0ef4331874e0cc23b9c43d17a11dae1a7834909261d223aac0fb1be91d0609f85e11bdd19f621d8bd10b62303a2d5c10710421242140c2bb036a0a042d582b68a8f04fc2a34679887606441ce839b0e960fac33e85b30935064619c8740831f10ec1ce839b0cf20d7c2608e74831b06340c78d1d032235b2028c68f1ba61a0c6eb870d00a1128e251853d8a6614f46d3473d9a760772391c13f0e4637ba24dcf470a5d061e0c38d1883b3077c24d81d88e77108420f8ac884630eb41188b87056d0b5e16b82d5125d0a9610182b30c6e167415247038a4e1d52152cc5f0ef20a9203dc2dd00f5102e1d284868563102c38183ff07fa0ac203dc75700f61d6a398c4310e611cce28584531ead02765d7809c8e4b03ac635470388a60692357c3390d5d15be17682e7134d13661fb8ba28647052c2b784d906451c06219869686ef0ddc24446fb8b460f1a375c43d0c663142371c9ab131e332445c46d18842) (q (ReplayFast.packedGroup 6 0x9ec0de81e51c560c1421c82cf08560bb42f981170d021a1c6e987530dda323c08f8f0f00aa147428d85330a720dcc1ba8355016219bc33884d10d86088410f83bf062e0f02182c0bb09050c0621c82cf08560bb425d8c3106d60c4c3658093018e374c160c219023d09ee35b88c1123a250c118891105960a1c0f342319b0203020f3c43b05c60bb427383030d96122c1d686dc82331adc0d882ed1c56186c2f9863d03be10ac095811913a626840f3858b0a6e30c4365808b0ea637bc30e89950a3211c405d8bce82570b3c094812b113221041538304823302ec35b81e50462046459782b3027e17e406082530047008c0ec423188720b3c21582ed186234b4189878b06d5077e35b88c11296247421c85b70b160a3c28c8efd174e1d6414f82cb0d763a74488815782ae3bb20a9c1db02a602ec0908723085608542d8807101162a2405e81df14a615ac6c08bb501f600a40b18df483bf2a242c782870d960c4c23580dd1505054e0a981db842a25c20a9cbcb08720854548812114be16dc147836682431b9c369404b8056048422b814305c6186c10789851206012c556830100e2022c56b82c102a61e145504153887608cc2c786cb07de08c4245404b920626140a18e57089e34040b3804b08a609ec2cc83ff1bd5012e55082e31c8e2b3c66486810ea63c3c28c85390096077c0ed809f02a6128a025c2bb009509ee2278aa105c6140c229860509fe08b41178e2d08ea2b3c0d98cc900521a040a0827b1731048630d863d0242115a152ceed1002059c1584121824209b61078984824310e4107890315be0b3c1368121155909b656f890305c609b40b381690562013415242b185c604fc112859b04a6158c070814c854b1bac56b843109de1a32136c2ed06363bb43658d3d1541050e26d81430351057617181b103b637dc17f85f713c2052c0ae85290a460ccc2028696814b18cc05241b5836a2eea12bc95d051a2682121c2fd1ba9056e0ad864a840b393c14a8a2c83cf1cac4e941e385c6090a060c1b10181076607080e7005104e631981a50ad6140c23285e8823306c459787e913c203062fc877880cf06c417f82e30006030405b81391bee07641e284530b4605bc351402b8056019c0f1811916ad05de16e85551992380c301411983ce38ac4d7892b1dea2ae41028b1d16961c0c5aa82dd0cb61d3c32a8c1701a605dc08c863715f61484305417792562d5416e865b0e9e195460b80d309f201e4045874703ce26bc77a8ab9040a2c745a587030be22d4c12b8afb092e05dc50984cf02b235bc6ff8d7284af0874145876504da09f45a142058e522d2a0f3cef5157210fc4958b5505ba13e44d78e2b0c7e196c03c874f011619540d98c1701a6081458e8b4b0b3a046457d82df18222dec0e686310566094c0a480fb020d046616e865b0e8e374c5a582f50be208746a686c3168616d407881e7023108161028b4a83c700ac03381e304ae2de44eb84f9007601e410b820f011628c457180af01761e4c67a8b1284af3bd441a82050d4a083c57084f900f200ec0458df9015e16b2102cef5020219f433c41e39072253a033c06702d72d54495826514d9019e22b860d06960854544402b860e10ec1cf802b16ae24ac58e8067054a2d4c0b58703068a2d0c3b2825715f505ae03382a516a62c74495816b16861d9457d81e31dea10ec24d864b1dda0fc434f86a70d5d078e0338ef503c320dc55c416b88760e9c31286270409019e5368209157214b43d2402b860e0e7c352854b02d6019c59981e100562c4c0f18c110561078e5bb828f0a6e11b4366808b0d06071c069874103b900ae17181e318be00ac5b687430a9a184c28183e90bd1078e171843b16ee1d9429b8b6d0d9610c435c8e190a061a341a081e31a663b220f0c63d03c22c4c608856b100a11f41468a31027e049c0d4852f1dd911f6167846d0606022c36681b30d0603ec1afcbe7038d07862c786cd0d06071c66480d30d7a2db2033cef5054a0d7c381806703c1095e61086a70c52169c2ef84531c85019e59787e9027e068c71480b900ce32020f0c6a51dea0a94381834508fa095c167846d0606022c3668683038e034c24e81770bce30840f086a78a42160c0e685df06210786381843b03c218a22f3caa117e6280224ec0d30e823bd441d447d846620521a2c2e3068a140c346435f9dea0d7c23e849d0b5b085c41f41b383663c020f0c5a703c2114c5f5449d854a3bd4215820f15be2a8429b86a7022511f61af8ef50b1e1b3434181c71992034c102820f159d0d7e77a8257841e2ab2102c43b08620e9c312833107a2078c24e86050ac20d040e6835f056d05ae2a58307073e1d7430686a508fa18cc2d8843b042a2a44529828f0a6e3604170846d0d961b3404586b90d06071c41182050a4e16b41a0863105660ad45d78f01005203ec05c816b00d908160698633040a14b47528583062209640a381cc840b034c04582e11b0218cc548828f0d4a10ec12b86310b0e083c52280bb1e46058c05e82050b872ebc014425785c20acc15a82570c0a1dd22d8c21514bd11f631982cf087608cc597847d0606297c54886cd0eca1a0c54181c708620e9c069833107a212743028561039a0d7c15b85df0682078a1afc35f0e41152e4a788390e45126e15a82b3176d080e101859d0c6e) (ReplayFast.packedGroup 6 0x68c26d84d503e204ac5a18d250b0214041958b4a8257087421c82f91992109c340812b1ba6047423d80a904021464311858704ce38342f441f1855a0aa4155892b040a2d5c30485e318322d2c340864519920adc5a1835b0d7a07e40f8422f82a600ac0d58b1d125608145ab843315f608bc09ac135095a2d2c1208b430ad236aa120c21d01ba33243408685190e0902117c02b125608145ab84331e4e06a426d84d5084a176430285010bc60adc1178b4b0c8a0eb415982bb18321a046648b430d7a0f3c05981f0835710cc0b08f4f1cae068c26d84ad02aa02840d5835b09d613c41c441ab8bc20ada090c153135e0c5c0a985f500562bec5a9892b024206ac58e41218242054c41541218056054c142812116ad0a160b081a3034e1254763830f0b461984142431782a6082455c41ab8eca2d0c3e18b4a82a708540a98a5f08ae06ac53c8433179625c40ef8a9508722a243e38ba7050e0a3c1468a53152227940f3856b182214042838311856e0fa426a85ea82a7115c10a897106222a540908152862308540d58a7903be115a13dc32d0705079e1708f570fa90546219822504f63bfc0a881e70e5d09ee17082ff0aea09ea187c50703ce053c26485a30dad0c1e06380db04310c0605485c68587386c1ce871709960ada153c43916e50a9615285010a0e1bec2ef856306210a962198eff0cc21c042ba8529078d004e06b801282bf0b840af427b8ac609ec2d186ff06b605bc23b42858a1e1b5a13dc433104e0d6c28741df887e02ec0ef420585fe18cc68682050bb20aac13d85a306b60ada13dc6330ab63902102c4670a5211620f8c0e3092216fc6a441eb840a20c458741e78a02141c28741e38a0e1c020efc52d0c6906ae1b1802a82371ad415381ab03c5032615980c5857608a4396408182360c0a025c5f302161d4c361844d0b120322015c02b02d626ec59c8b65009603145b381df164a020458282df126e083c5628b5f03ce1522040c1df164a10e40de80811671077e59c820f03be2b12040c21d050e0bac08582d10be221bc2c7836b126e1b2c36680f51ba61b0c1348081023d077e35b8217143905ae01589bb00562ce40b58b67126e0b3c1078ac5042a29e41f08b2516be077c0f3c287051a2c141188a1c83bf2d7c10781e7158905ae01580c5818a2ce477a820f15890316015804b9672085453c402b818a26bc015861b009603145aa81df0cb61d1c3a984f9085218ec21c849f1cd2146455c844d0176161c0b58e2303fe0aa417d8b1d1dce2d2c5a985bd02d202fc2f684750342123a0b5c0c5009605aa0efc2dd1255076e05c8028818b00ac176804b018a275446084f903b600ec03c808b042e083c4ae89850d6e02bc67e40c58056012c0f581f103ca031441e842b017a077c5c98c87042e28220efc7470d52085c51740c583e206c40f2843905da36cc0ef814304f602f414287570d1e11347878c8f023e2ea413385190152058c2998b311082388c03c82a90116024c39e81b3043205040628028850b0b3c21586831bae045c354808b166237bc728427b929a1f8c48e41df9b6607940ef80bd165e088606080e10ddd07c6391842b042a2a4c35487e30e8e337452f41eb8056012c40e842b08720bb41078ae1101e13e435480790e8e1d3c0498dd30caa323c3f9811e82d3354c1d1843b050a190a05ec10b043d012e015804b135e24ac05e8169142607ac0f8842b07c22d2c315868104422bec6c0827b0eb61a4464780f118220b8c2d0814d08a620841ff8f5684f73c3c137c5190f4908866648c6306e22d0a0f8c21314d907ae4d78169142610e430d863d16a6133c0f582e303620f8458e82910b16173c226854d0eb218543098653086214242ee8b4300862f6a0f5c82d14d905a6495842b02d207ac0118afb025607c45a5412b8eae1d6c34186910ffe04aa0f8c0bb05c63c3c22685190b0e388c05f81ff0b7a0acc0b2836f029907ae35b8b1d16a6162c2c8844d169602a43ab82310d062bec0dfc48307a905a6495842b14da21147a886810176374c64780f119022d2a05ec04b125610ac0158ab9041229b40f08ab90a3e24ac4d78f13173a1d5c0788683017a04ac3e78afa82572f9c63140bd935e10e417c8ab91e261d6c348811f01521d6435d87570d06147c5ce80f105c624ac715861b0c7a2d4c05e8b1d169604ac5978eed0c96150c38e84bf1a2a1a62095cab90a3e186c0958afb1dda04fc3a28d8c8257162c2a2821d03e209ba05ec61b0c7a26bc55c843905f23c4c3ad8691023e1d5c28f892b1c5617cc05e812b054a2bea095c68318c60b5411a81be817b0b8c6c681eb1cfe3a8c6b6816702d2131423182b108de3862025c02b009616b441e80bd042e257205ec1e51c56054c171812b07c2087c144856b100a085c5048071011628a46fb8c1108a602f407d85a0843f0b3c17685f309761b341318300825707940a982ed0be60f843f4812b0601054e10a8822823320443c581c6809700ac02581530d6e0b8c2fa811904f610ac011821f132a2684143831301a603744e286bd1399087e011827b05860b8c0f28e2b043e01c40458df70ae602f4281814104422c2c21d80fb07d2168432483e484430b3c17685f30b1e0a1c10e86cd060204a4153421f80461adc10f8aec804715ac2fc80c100460c3a10fc6b71082))) (q (q (ReplayFast.packedGroup 6 0x2e4135c3250051062e4c4800715b6241c2118c11186e1674558812315920e94135821701e227dc1f3871d1dd9048e1ac819a80a70b7c2b581390546014c0758e1f0e0e10c401c830f0452179408385eb01e23c242c3818b1c3a27e2029c1390cba1e342b582a3086e014c1588901055a0ad41b480d31b961a0434187530e1e048c78742b5886e0ad42448ac2856b0b3c3328aaa856319742b58805056108ee224811f0476372a158c33917721acc1a742ad886e2b2c244870f042e1a0c2a189f880a710dc32e8ab3074a12243868dd3055a2afc17c8c8f032e0e8407885870a322adc60880530e650ab62b5863300e62ada151c65d0f1a15ac4be88b312fe04e44c584350912085c38782b512a9023e0038125011e0c7211dc3071dc9023e11d82a3013a0c5c04782ad0ad60b841128f490b4a0f5c6488255033a17aa156c2cf086e085451f8a3b14961994244408f8ad60b8413985070a0230441f485eb056e135425e808f07ce03c42248dd30d960c4418b873f051a08544ef42a38ad618cc039809c847715ac1708437068209cc2838501156e304410fc3e9056e134c2f541258fae25f2046c4430f9a1c3a003c0070842023421b812515760bac16882150ed21afc523811f158e06ae054835482d701543f88114824b001c0468437084204941f6816b05d61da408e811f01e202a47a68c81159905ae33a88fb05ba01d435f8ab2824b10dc21084430e1e1c646eb8657024a0b7c0b582d11d721f8410b804f0a9a13d4303812707963afc156416b91f61c4c6c58451184a2acc55a84f50a9a197a092c4370842110c3878dd700661a0c2fe832b11c21f941688e930af6045c02a807d04d102364be89871166023421085c5131604944bd8c371305049621085c5131617dc14782e70b9613e44bf87c3130502362fe8987084225f42e2898b024a1d4432b8983054614dc4bd4025886e374c6438449023e30c418980f30659004e16c8f51011a045401a8012800f001c4c1802515b610dc55b8ad907da2b34480865900722b0c555853b09110096003898315b60b8421b8ab705d605ac3c684430e1e1c643418657013a2b6448080251b9614dc09f80d31c722aaa0b5c2eb086e027428680a31782009656c890113e60a64012409d842a290a003c16b086e001c5728abd013a0fb45698725159212243868dd3089203c47a6409d957a10dc6c0809d15921cec244870f0d060c7410b82df13ee241c09f864b1dca022c247409d85d610dc4838423004a3a4c1478299042a02a455889f714920894776816705be0272003c7310356001c33a823b1d22087c5638ae7074a3aac77980a90f3d087e748810b07da2b5456088ff074a087c2e6819684771cc433a824106660fb408cc2151481023e08085b30506132c1f34007847610dc3988e9108861c3c341870d1ba6001c4098abb158e241474981190891001e0d5823b086e1cc474884430e32195c38786830e1a374c003808f1d26112410b80a900aa0ac46e58ee50a6e034c063808b006a01f407b87410cf61f041cc42b192121e7c208408f886e110c3868dd3157e0be479b8c1d0822323c23d8aa50b0e146407880a907de0a0c307834305620d32003c4371d22110c38786830e1a374c1a082eb1d26112418b821500aa0b3c0128dcb1dca292c51f8a410096031c06d808f082213a40034341956623ec18fc0df147908ee0d5863d0e620b8421982410c2e18542808477068a0ccc175843704761c3438c8657042a085c1a08a4b09da277a11dc31f04750d163648abf05f20c020d5c731086e30dc0af8e9103560d1455d8aaf158e24141d2848904d61c3c078868306bd06ae398815f086e3a44221870d1ba60e0c74983710891044e08985431dda192c0d585630a5d0e0e3988c3702be3a44552837585e20dce0e28ec306e302a41b3c0f119010d5605180c2868b0fb455a8aa911fe0bac1478bac86830c4429b831686670854523416b9b0225f44c3898905c21cc44c083ed066625fc1d284470e32195c10b8955068225ec1128c37175e18f410a8963184204fc0b58f250ef10d0629b88b2866725f40af82410fad0cb601a821886572af4210865106350c7655e821514910c6e0198a3c86230c44552430188220c040e24317842a2382188c21514750c3e38380eb05be151a15ac6830a850ab646d854f11a900fe01f812e85570a3c575423b8b8208ec5d184c711fd0a1616f822a81cb300407280cf1c7d0a061d28f550a6d0906219850d03cd08ee483890908421712117c423083e24e2115c5711c3e3afc2f785e9045232aa0fcc0fd01a216fa0f8c0f91cf9018e031839c802b005c00a810283c3157c6c841ab984204fc1718e190c26060418e83fd080a158c5c3862f0c5a130415b404d8bea000c36080b7009905ce2d681e082d70ad40808d811ace0a040b9866a82a7059c23a402b805604ac0b5413584763aca095c0a30a1a10cc33f412181663cea068c22b01c60342015c15314da00ac0a989ae805704840a98317105600ac2198153025615ac7ab85010a0e2d2c6088310825700ac219815316a604ac5ab863d03ce1f2c2808b1d0f1e162c0b28591034e02a4272412b854a2d2a090c153135e048418b815315f60b4c4158153005624ac1028b5708662bec0d58b1d045e04d476e82ad055208145ab892b0352) (ReplayFast.packedGroup 6 0x10bc1ac80b9016a16fc13d802884ff137c0d44279899e3152133c8e511e212ac47542419bae100a0c8c7df022906262fb87c280a30b74028413b81161dba09cc42108462312089c97307da25b2039c423083a22f202fc05f0226001c03981830272083c21b8b37125206245a74139841e115459b83a50412121c535813916a101ce02f8113000e060c107807281cb1084185407385ea01cc5a78929023229ac05181b302762d045e2827f0ae2039419b86fc82770bd4210811914d6028c16e843700f612dc5a88323033617fc300854d09ea06d433f805907fe17ac38b864c823310dc0cd803280e719740c8405f800e083c089800700be097c0398eb7023218ec09d4239967e06245ae413b85ea0ce4042834f015202e426f813b00ca061c1d28a0e80e715ac3988073067202141a480b9016a3b4c0ec82588233304408c419b8e8e1d3c6e98655023a1cd460b419389f60b6c36341198f32103c0cd40738c6601ca02fc8b9023226cc16e819313520e9427c86bf0e260fe43a782390de20c54223827f00be26aa0c9c119136622e41048969014602bc3c341199172108c08c89a9074a08242438969027226d20afc92d07da249a08cc1930249044e003811902be083c21b8b4d1252044c5a782dd057a1afc5a0822b80ea2cda106c42305ea10dc76181c508860154055870f1bae0902089c42305ea10dc0898ebb08621c1c2bb8c8b0cb218f40758b3707a20f4c1d280df07520c9c0328a6b039a02a419d84528227108c17a8437038a02a421184430e1e1a0c15f8b5104562cdc06f8a6b02260834508422b887e18d42c186f703230824535415f800e04640af820f086e08ac0c8825f04d20fb4133826b874e10ec19c83490652130c1b080b5073509a659d818916b1099e59a8189168d097e6c0824986721c6c1a480b9016a09aa0c8c92d07da249c1d38f2d067224c41a48191065202d4261422b800e0bd4115842306e50906379826884570bd4497842106e5057e0af81e7841e001a0afc00702320bd40af87310d92079c19c834f0692124c12083ed16760e940328487015208ac5ad42418e620bd459a83a500ca121c0548b4904571a9c5d241e7800e1cc436482f506e5057e219815f03ce172419c84b9069d046600381190307083c4d64119800e046410789b1117226cc16e81830ab203ac1d38c6713520e9427c86bf07f219cc11c418385ba060c13c89a88307108c15f89b50bee0b743e189ab057a36742a783f70e9a1be433983c28233001c10780070e6222e43648559057e26d408c818313520e94223870f0d06044c3c341838e621b242ac82bf0305064e0af82408307057c4da4125841e04661048968800f00040038a9c813b14fc2284007800e00044bc843711ee0b3c04e8aa30d7e2a7c05182eb084603d63b48b2c813b000400388f712f210dc0958a9f0912023e386870f1ba61a0c3bf4053886e08ec5d1400780022a740008215147100060038053013a023c08c82e9024a00040c1843705a20b7c21085fd0c76064c07a822b15aa08f6157818b8a7214fc24f40f583562aa411e86bf154d00060038053013a023c08c82e9024a060c21b82d10002062c151400180a6001c04e808f0232049417481930bfa18ec0c182d117023ae43f0854d09ea17a42f7815b0b0e000470e8591051a321c07980f50f821a0414d418b95aa1afc11e8aca8307060c21b82df084217f431d818b032601ec184870f088a06ac3dc8adc8357351426f857c832710dc16884210bfa1f4c3b488fd0356047a0c1c249086e0b7c03d81830f46064c1e5868f0892099c30f89f909be192a124c43705a2108448481ed8cca2e043b34125811e001c029809d02320ba416882df084217043cd898b086a04944c080eb178a15c470f8f0716f604fc75f82bb045225ec74d85cb0cd207b45d384f509c61204365851909e61d4c15b8efb094a16341dc4125886a0b44459807b03063bec0f689830b0e36047428475015e15f474d411992fa3cac55f8119156a092455b823d074e23ec559848b0019046655f88fb00f63c3c28c844d0b0e0b7c55b83cb0d1e323c23d80f11051023e0038053013a0464047812504be0a8e21b84210ed211240788f4d1599097e003859d00a6027408c808f024a097c21b84210ed2112407885b507ce1c74776821713e1049612f81250315097e21b8421068e03c43b4844883170b4421b88f90d7e2a9c10b80a3015e27b2092c437024a0b4448086bf03062b0c0c980a3015e27ca092c59d1822097c17582d1086e108435f87690892047c07880a907ce1c7477681250306064c1aa89ee824b23f40518124811f046455b843711f60b7435f808e824b102428583e7070e0cfc282411992fa260c6c0859d11663a1423a80af042e255204ec053000e027408c8bc504fe15c425885fd0c762eaa08cc125000e014c04e818b0842046421b831700f6085452587b9055d062e55f831b1bae100c55b412382fa3d3204ec12502460274091859d086e10843b48bc90891048e21b85fd1d121afc55b808f956630440914053800e023c0298abd120e108c4c482eb102e0b7c003818b15d20a8c5e285711d7e04fc55889f7051a12ec01286ca85472b4c4838437102e08ec56d8d81054508ee21182eb086e1c343878dd30d0608ea151c4891592028c0428bb90366)) (q (ReplayFast.packedGroup 6 0x68477c8118809710dc009800911d616ec38c86570e1a1ae420e88f1009623d447388ed1d2602a41758c37087a2394027828f053e1f22025c01311d6107417c8c1d04ce161c30888ec801310dc21184430e1a1c3c6e986830efe004c535807b001202340378423002629cc52b82f11d8603c460e85870ba1002621b842308861c3c341801300f60b8409b8e931b9602a4069804b00aa08946158eeb1c7231342b1800880ab004c0f280550fda296c0298a6080ab1c6432b8537150a1ff411d404b859e10dc21184430e32195c3fa870f0d06372c77280351d2601f43868dd30892031c02a82eb0466069407b867b073204a4403804b0ff9069616787190cae14dc3328a98826f004c21b842308861c3409b8a6f1e7e089417d8b9914e504de0098a6b0026108c61b837514ad004e0098325042a04dc009807b034a05444d641a580f6004c09b806f1e56037c4d44137842a004c2ac801300e601ec09b81a5136a10d4221870f0d0611fc17d82e10c7a26a430b84330a021e3c0b78d67135906960098073026e26d44d88f37133904de07981df135103ce1d2830c81631d4c22685f300aa042c12280f30b1a06b4058866f099a0e641df83fb063204dc1da848c832332044a4408d85c217d40878368804b108c175802502520912009c2150026023449880bb0dea24a208cc7531ba6358c5d481b7037205940b1847703b21f42009c08d00f6004c08c843701be2cd40f180bb1682304429281d68233046421b80df1d760aec59a4119884610dc0f284430e1a1c3c6e986831ea23c0c0488b4910a21faa009c07b011a004c2b58423086e0b8406f81190f762cdc0f18273017614040c886810ea61d8c787844d0a32161c161419189063d420a8cc110ad60b840f182730a02087a08cc56b05c22cfc5a881e304e6304428082b70c9a0ab2009c01307da10dc06f825f1675004e211843708861c3c3418f0301ae3d44048870d1ba602340f2801316b6217c1874013884610dc221870d011a01ec17080130232080411282fb17322d4208cc4370846110c17881188027108c21b84430e1e1a0c78180d30e22194c0f2815100260b9417c8b23063618447758a170b0e15342eb4013886e108c221870f0d060b6408581c51d860154009824110cd0546211843708861c3c3418f0301ae3d44048870d0ea60bc469f81c51d86219c10c408d842a0234493808d00f601bc0af8929083a30dc1ba8916811b085403d806f011a0542037c2ff0c6615ac0378205034a0ff431781cf0bdd054621b81511d76037c1528b3482a3108c21b84430e1e1a0c23f8b35054a2d02046c07b177e01ec2118437011a110c5d18ebb01be0a9459d408d80f60234387868308fe04641788b3702a22c6a08cc70d1ba610dc08e811f08461c3c3418f0301ae3d4404881e510aa0862046c4230e1e1a0c78180d71ea2024423f870d1ba610dc0f28c37054a2c5c42582f10582047203dc941011a04644b68969116225d40c88977086a0bb4157807b0f0106461a5896e82330c7408c8437011a25040c888f511ce3b1410b88c90f9607b44724191863a046421b808d1282079411982dd0322098c195823d150d0cae175843712820caa0c8c11905ba0c7421b808d1282079453987ef14d21f7c0c88051022e036c199c0d7061d0c7608c8437011a0c744738ec50d7e077c474431d823210dc046894103ca08cc16e831d04c60ccc35f81df14e90cce175843706570c8c38784450a7e066c228432385ba1a0c6eb8bdd0229098e17582dd0be210dc08584431d263b0c387868304c608ec0b5431d82320b7421b808d0fba077c5334119811a046454d80bb0dea2a3208cc08d066a0c74546408d811a0c9416c808d02320c8c1328215135213ec20a81df13690c8e0468322857b24b415e8926848317cc131408d811a090410a892e8483023408c8941065610dc221870f0d063c0c06b8f5101221c346e981e5048208545ae8863061d090621b84430e1e1a0c23f821503be2cf2046c119128210dc046411982320904192c2151171090608c8241064708544d94241823209941208323042a26b2191cc110f4a0ce41918bb88483270c15d8e9482330c9408c824112a21eec4a34241864a046410a8929048224c2192c119066a085478f892884bf097c75d411992820464192432b842a2d1a192c43701be085459e82bb169d0466195823305b2046437982150e8e1d3c5a488511ba61954192432d82d6323a08cc5f1086e042c05d86f3042a1d1c3a786551e060edc3628353065a046417c8b50865b10ec19c839a865710dc195834b03be037c5b0432b84ca0d2c0ef8215166d0c96647816b08f50c8e1a784930a490c76608859d0cda20342d1431b82c2359a18ac1d904a50c4e19a88c686230cd44bb430f991e086423d430b91d60fb447843098842108c479430794b60fb453042e78a9a1f9a128ca2707da28d2100cb19164610741ef8250821f0894615810f03b100262d182ff0bee002425381fe821f043c3db4059840207ec29181a100b217aa15fca6907da29ba072c03f01c9064621082dd032109061208032811306dc059835d0136022215dc0bb0e35078e22e845f03c50ad61ac869a80db058c03642b199521c3a0d2c63303490ab619f834e85470b6421181148537059426b81a6839306c416f81c884f7) (ReplayFast.packedGroup 6 0x24638d8b40811b0244044836303ca004c364800907da029c06b843703be1c6c57c8a6b16a221545a682d31992353434086830d162d3c6e987530e1e10cc23d8c8f1e1e113422280f10a32147428d85350a62161c1ad833b01622c6c17d8179011a0adc050838a81af0aec4d640a7857624a2048c1e500261b2400480a7018a10dc221870d0e1e374c34180d715ee214453483d518c6024406a80f681af004c3648009018a10dc221870f0d061c346e980a703ca3324526881f05463d4406b80db01ef0c3c0ef86aa818b26ac37181290d063cac38785ba814f004c36488b903be24c417c830112510096167858f004a1b2a009c013014e24cc03980c5042a0b3c21b80f714ea1fdc24483a50e1a1c3c755820f1ba61a0c089844881ef10dc66486810d06374c366870f041e085c224858f091228fc4f180f119f62962062c2cf086e002410a8a4f018a1222039c43701ee085447484890e1a1c646e98657042e11242c78072814f004c053810f042a04640908a8703be05461078a4082430b3c21181210d02120c08b412185d610dc3a986210a32075c5404119859e108c6648d4d00b21a043418dd30ea61b3438784490fea163c0788293086e111410785391e1e04640ef8a490c9e291a08cc9eb14ca33ec5254113822a1ef408b410f8012085438d8a50818b1c343878dd30d061a4c22440a7842a1c6c476407381e20312009c0730012043c0538013024204646648d4d0d061b342c78215022625d41ec896682430484358896d01be26da090ccc90d061c3c10a896b0f5e25da087c12100e701cc092810f02a2046466486830d9a163c10a8217022625bc4b3872712a5043e004871b132501ce0878073024b04943eb41518e3622fa039c07303be004c10a896d12ee0e5c6644147827229a40a2ccc9149904e623f82a3166a037457a40f3917225a407989a88243043c0098121088e08541d2896a826f082447d41299172263c4d58d4d00b226cc32789b082431c3c3418cc9023308544b6410f8012029a07bc0090f59031602980c519f61ec2062c215119102ce2418ee4814f08544b2408d9cc20bec0f8802880d318cc2b4864700d212641e9407b80ea2a6a02ec5690cbe0c845de85070db1016666486830e1e0fb426c81d280ab0a1c14a891e80a7083c18b401d874a26fa00ac015003a389c053404f841e26aa019c23300bd009e019892e801308cc004805e8027085445840098012009c0098009009e014c4618055027223142e2831280ab1cc445f405380a60854027405380a6013c211801312ea25cc2e2831080a70024009804f0e6208544b7404f802600244b488b9009e26cc13289a90e4a26b2027c7311359004e0048013004f009c0298f4d00fa2f140a380eb0ae21f44135804f0206089c70f82a9175618ec05d805880a703ac2b887d1016e058c76e81fb0566387a027cc8b07020acc1138eef0189012e3a3874f1ba6195407b40138012012c009804f00a600e410a87a906123b141758437046603ac1d987e70a9a2a342ff80b3021e1d1a029c04f042a013c119800900ba3b141758013009610dc1d9830900aa014c224811f016623b41758437011a05ac13887fc80bb004c025800901d617d421882e10aee1c1c645863d05fe0f4c1e884b10932101c20983a91d82096c2d1863118de09d428986ad01121c1405b86da809f004c0048a6b1252013c5a782650455013e00487070c7a322c2bb82e10862004c02580eb07a60f4432c84b108260ea402e8ec102fe1cda009c0090e62013c009821500f5043e04683bc816703ac345875105ce3ae203dc43700a609f42244055842e27a2027c0eb009d004e0048731086e03ac1d9801300aa0b6c01987470e9e195411986d1086e374c35f807b016603de046811c81670be41788335164502366e985f10216047c417816a80f70aec4924055925e037c6358b3c802710dc4738a7105ba1f74009404b801203ac025805500fa01ec10a843700a6070203ec22502c233b46158145005202cc0db824e80f710dc535810701e22d3c01987471ba604741788b1a80df00cc5a7405581d615dc3838c8b082e09745e187d10c7a0acc1148227028e168c39681210f65014e6e986cb06121da44798a970a6e298a025c26b0011004e6358a6680130024009804b12ee22c403d806f12e6044c4b4896f186e0a944b3828112d5012e009800900e601ec025808d12ce25bc0a8896b074a09bc179404b886a004c004896d00e601ec17085f512e6044c5d18f370e22259c329810f1dd615344b782fb0636184413c8952801301ec004806f001210dc009807b009623d4476815111d20ce4473848905721c32025c07b0012023400981e50846012c53582cf151e29740128681060a3b92025c07b001210dc009804b011e1eec0a8848914fd012e21b8a7302a2299c24483390f2d00260048437002601ec029830b009630dc1528307057e01f453d8055091101f61f6853706ee29d2025c01300120c2c025805388b62a2a025c07b05c217d4025810f009f0404083404b8026002421b81e5060e012c0d2804f0882122415d8a7a809f2a1c40380531531012e00982bf001310dc009807b001223ac20e85bb0e1a374c025856b00de023447a88e505f2307476f8c8f08f6321c2c3851901e202a447683ef0c1e0d0c68d85eb02f6)))) (q (q (ReplayFast.packedGroup 6 0x2420f83a51d5602a4001843709121c34171810d0042008c04c81110bf204fc0ec86db04a5044621b84890e1a1d4c6e983a5083e03240cb8ba90af2067a011c00900423aac054800303621d4c6e9856b0046032477981971ac62ea428c85870566354c1c0809917fe0e8c0ec8eff0e2e05c422940c9842e237a053c009025624340198009126a08c410b88d2800322d4053820f0001029e00480a7118a0b4406488bb0d7e10d4087cef5118d03260d880a31bde085c45740a7801206c400f8021009a22ec05388c7116e0e9469082f30b16146405d88c3117e07fc0118168804317dc17f810d13c205741e484f50a1203240108de6816f10b4191406d816e01b2086c09f039103fe21b82a681fb165c1b740f9800e2a8207bc1bd001100061198000813302640d940df88460aba06bc4390f29004665880108167107406e84370562110a058cd631c910246149828712ad01ce210818a80d32d1c02c8b5880a72d745a48d4d160101465a4805916b5004e57b8b0115fa0be42ab40098026014c0398051001202ec0588437015201a417a811f0d1e1a0c0a3842300ca0e940794069863e2aca028c01300a601cc0348091001202340288a4d14e235345344051815202ec21b805101ae33246a68681157a374c4f34051886e2bdc57f800700a2279a046c98f135635344d94069802602440398053002602a4004806912d229345348cc900b21a045378dd30c9e11ec53940698012004c0298073084602a404680bb016610fc3278129086e01a434086831ba61c3c08f844305ea19d2034c4330bea33240348b4081a310dc2118065088a0bd43878683014102ce79580b10166047c347868304120282059c2f905ea2afa046c0bb011902860038cc91569024605a80b904f6124419083ab1c4101ce02988e7002602ec09b406986b20434124405380a6004c0548073012202ec21b82eb023e1a3c6e986cb042a1a0c2118eab03ce0f746648d7f0142034403483a514f501a63418dcb01a601a405940d1874a29d2048c21501760bac21b80a9023e374c365868f03ce0f746bf80a10122083c52340a1841e2922048c43701520bac08f868f0d0602ec0f38cc91b96034c0a8827b0756028203bc0f901a101ce00980bb024901be32b87a680a7004c05d8052807f3c3c28c86e8804b343c49d893d0b8a24e2009c06f007e01dc0128013012201cc1358a6a80d304b4154806880e710dc06f8209156501be01f801300e601ba06dc0ab0269017670d82230e9500fe048842300ee10dc0128013001200fc02e80f714ce2934244835705aa1c343878a710d721a0c21880db022a3b340698a6b074e10f438f833107a21e0c193856105e2087414585a30f7d03de21b80df01e709ac59b405d886e01745338a7309121c342358a6a80bb10dc06f8b3f1e5a2cda01fc091004a004c0ef800900ba00fc03a8b4e80bb10bc2fa805d0c7a1f0c079832106a22ef408884e119f603f406140f395f216e458d8b4d07be0a2c6c940db8ef629aa050c5691c7d026e6e9810b012b17cc17c882f061d0246012801304d624a2044c0ff104101de0128013117225a4211807713521b7c04a407780ee25f404d8423096e02443ab4077811210bc1ac832100ea1dbc15a8bbd069226cc050850100ee1a541b6409b936a06244d640918d0604ec7a8406f86421dbc15a83490136088c70d8076804b009406d801300a608540378031012102ce21b80910912083c3868a4b08d6290a048c20f147d01ce2178359087e093428b86350a4e0c84048406f86420d243b7833d013616fc1d58076804b036c009802500de01ca03dc585091101be10a826b14ee00c62118437091202cc387402583ca036c009803101e6077c10a800901ee01ec012832100ea1dbc1a4806f14c503de03a8a5481e7085421182eb001217d41f18a5100ba2a2c14a813b186100c606d8013001203cc10a88e311e61b5447880310f5103ce00985f5042a0f8c47640db80260854135896e81671a0c05940a78846107c45d4091856a0d4434a8dd080ef319c19e849080df0cf40fc402795f20fac58040138026009c03780b1086e01dc4938a6901be2cd203bc013004e01bc0588437001202441f68077014e1a0c345870f0ea200242448b37096a2cec0c78203010901de009802700ed02c64b4820912f90246037802700261b2400480f3086e110c3878683014e01da037c0270026024405883ed018a002406d86810d161d4c3a8871b14d62adc5a6806f096e193c5a840db99921c6c57c40c58e3624a2058c6c9001203140588a6901af082455a40b1886e110c3878683001201dc6648a4d011b08240034077826e239a013c013011a009c03b89ab124e29a429e8b3480ef1b2400483ed00ee029c34086870d061bb43878095086e122459b8b3b07d63c7c59f409592d226a404a861880ef002448588b902be2494494843706ae1224497870f0ef61a0c37a8566804f023400986c9001203cc21b84430e1e1a0c0138927027229a2013c0130d920234079843708861c44329870f1bae1a0c00480a71216239c492802700ee1cdc2bf85870c6624b42a982130bb6234414587db0f0501de00983a511ce13f4364843708861c3c6eb802700121a0c38687530ace11342c38da31b4218f4302880311a2053c03b40a782720512046c013011a) (q (ReplayFast.packedGroup 6 0x1661758bad051e0a6414d89fa80a3002401181b1003e00040108059009e019c59a805105f20492033c00900460b8c218863d1c32185428485030ac21a3405d880880bf06c417d86b702de38c43b581fc804300240118ef500020024011802113620b3c4ed82ed00be019c4cb807b00321b344e780c50605019e010805f13b226c44ed843500020b3c6a689c700ea1afc4de405f8012008c01089db0362007c4de802100460e9406440218012008c77a80090046019c01089b300be263c16f8001136a01bc4ce8d3f196e1d5a037c6b712b2065403040218012008c02f8067131e00840268f2b136a267469f875b0de2131c5d189aa80cf00240118ef500ce000402f80090046108c08782df00de006616f81b100c2002c00c802c80cf00240118ef500020b3c02f80090046108c1f080a70132003c74b85f900ce0302053c99b0d122632037c06f0a6e269c2e289a480df1b2c3668753196e01bc69f89a480bf000402f80a70466023402f826b1359029e00480231dea017c00080a700b226aa053c0090046017c4da8f2b0362007c4d482e3086218f470c85090a061a34244870d0ea634fc4ce82fb0d6e05bc4ac81fd0e920632032ce2f0a4604ca02fc02300123bd402f800100b2002401181b10846019405382fb025301dc05d80c303f605b423a40a785aa15bc2a889dd0d122692032c9cb0b8a272202fc00900463bd40048023052a0004211800f81760f84061856f001d008e05384370002008c004812d00ca2d6416e86bf1676028c3b78b451a9a017c57e4065825a008c053812905ea10dc0008423001204ac59d8489074a1c340328dd3015204740788c81169904b6107812881670b545a280b319923aec3d086808253029c00080230012001c0948ac702422aea094c0a302561dbc5728d4d15a104861758124814f008c053410d81f63202011c033021a008c00382f50002108c1078af904d62bdc1f68372821b0434011c02302420bd40008059086e108c004804f022637cc09280f301461dbc0958b46824b10dc21183a50912019438780a90d0606fa090c121009e0002090c00100b22ad41358ab682271d1c3a78dd30caa047c24283d4809f0bac089402380020164085804f00020164085826b0305005e00b802282370e944bf40f381e62cd2086c007041e043208cc9d104d6272a008c00900223cb45dc840300d23b4c53e4011969e21540084113852a2eb2087c9990b8a266a086c033131d042e4c0826b130503f617882eb163d0396107898081bf0a5405e40b1886a108c05840c9886a00042118009088a1c6432b870f0d0626c406f8ee51b9612ec4ec82170116034c1f0895f13461d041438996818b08c474b40a78b2a26c203dc9d9171e265a037c9dd171e266a033c1d90ddd015617b85f303d1009604c81da80470ebc2614001800222e421b8023004a015449782d706ae2494494826103120af202ac025000222e421b80091dea23ec17a812b124a107c1d2848900ca1c340548dd3023a03c46408928804b008c00088b9086e00244988025125e0d5c49280a3038623ec25b875b0d2211e406240259262002401288fb081604ac492402580120b8c49882f9086e06c400f8925083e0e9424481970742019438685870a3202a46e98b931ac6323c48b82b3125203c42c583ef0c1e24b41a1806e80470004004890b00463bd401940238012000448588b9086e24c40128023124a12243868b93125208c431540238002008c012c0331215008e0888008800300240008023004a015468780a30ede250202ac001004600940048055083e04ac053405580120b8c20f83f508360bac21b810b059606c400f893300f624f40968067045e015448c8d7f06d6087436680f108aa046c21e8e8f0a121ed203dc0090362007c499841f07c224642c7845508d61b2a012c0c9004a01ec10789070daa241413089008193009403d8ef5001101ee03d820f120e01cc484407b801201ec1d280bb0186028c49d8073127901ee21b8eab088a02a410b87190cae163c01b892100e6248a012c2eb086e00240128ef5014a04ac10788fd00f62412012c00905c60bac21b8233004a04ac05383a50912083c3868719042e24246e98657119634f40cb811d0efa24142c380f11cae0e4c0b389010876202a053c20f11f9009600482e3086e0b2c0d8801f07c200941d284890e1a1c6410b8dd30ea6195c3fa858f00aa248c46781971ac62ea40b281630b0e0acc48d806f8b7a03f40a64025927a24642c789350f421b2a011c0010046083c459402380120b2c01188c5021e10d435f81111175008e08781b1003e22ec21a84890e320f840374001800210dc011802509121c3c6eb83db1226079c21b84890e1e375c1ed870d083e0e940048ef500121d4c6e98eab015225447798b93175214644a3823102d1009601180010012009448981e7022601ce1688421086e01cc34e4025804600040f38009014e3bd400481110049029e00482c50192029c4a080e51a1d03260048ef50176026408680c9022224ec3c88072822302ec1aa40c9832203ec4a440a780123bd421b8445014e3bcc28c80c90f22199448c40c9817606c40518def18e5029e4a482310191008e0f3800105d610dc05384890e1a107c1d28eab0152008c08841139dea2452088cdd3121e10dc1b3811c8047) (ReplayFast.packedGroup 6 0x10dc0008423001203dc0088363000600640078445000e0bd40518b2d0d1e375c04e4007800e353455a401980260024008812b0132005c5a7400f85ba17c421b81090e1a1c3c6e986830142305c07682f5006a20bc08e80db023d000e00480110146003c00140118026003421b80010006004400e8019003e09840108489166d0086000800300220034009801d0032007c13081090e1a1c3c0108683169e02842f882dd016e0bd4417820c803f00cc029401d802200240018013001a00040528019167e0e9406880a9010a2d4200cc01100260034000801d00321a041d28b35199200cc57a40198ea61e8400c401d886e108c222870d0f420072008c0030026003421b8001084600241d9826b00220084222801f05ba10dc35f80f280431c3c6eb8b4f0e2603ca00fc3a51679007621b8423088a1c343a980199e262ada009c00d0012007405d801306aa002400180bb0002108c061808b00323b943408dd3089203c46408031042e286a009c009003a00340098009000602ec04c8001086e108c061808b011e3b943408dd3089203c40838491067a01b424482170ebd00760048099001a0bac000843708460074051812b002e03d41078ada802f005c124401d80020034001801d0042007c0118073007a09840218d4d00662c0a021c20f158100861358021041e2b0a01ec20f1595008e1078ac88043003400fc3a5000210dc211808f0889007600e801f00060004175800900322eb41d2820f000e0a4c4f7401f8012000c008c2e31c8e140c0528099002203a40718491004a0cf4082839d098a1e7200ec0030012029400082cf086e108c75584450e1a1c3c6e9868308923b946e580c7006a374c224820f0136206410c4019828609fc7078141065d00461718e470ad210c41e983d106520eac012805c801f0c842008e4b070a2ef42ae80ee801b002400681110012003477a800f1e5626d405d8001084626a4061808b09121c3438787530d0603b41ea81171366263c14e83e1044239c2007c009001a02ec1aa8019001a02ec0048ef50132030c04f800f021a3cc2007c001084602ec061808b1dca1a2c3a886830e1e1b341678009036204242228443001e00742f88c25173e00446a683b509ea00841fd8dcd06ca3b4c5dc89b8801f0004211844500123bd41f0800f003e163c1468021044212244ad401f874a267a00cc009002600240068ef50766006421a811880330024001800d000202ec77a842304d6030c0458ee50d061c3c22280190c76007403c801f050a00862448990803f0e94298803d1381006600084230176030c0458ee50d021d4c0048ef500060b8c1f0800f1c8e15bc0ea8bc504fe31cc04885191456266a006c009000200340958019004200cc04640198012003401080010256007c00c402180120034009c0a30edd00360018001001a25f44d4801313661c4c3a38753096e26d413089ac8027002400180a5081626d2006c001001a004c00fc0e51a9a079a009c3b3041e042a006c0190012000c052800d086a083c4c5400d8012004c00180a5001a083c4bf400d8002083c1d2800d000d004e0098019841e2622009c0030002002421180a50ad210c41358f3100321a0c38780128033108c7728dcb0116034c06183d307a20ca41d5802480271114107811a80231afc4db400d85d20b3c2118109088a1c3438787190d06195c6e58cc9060626044e5823500a9000e00084230012008c01084370006003477a80bb0186022c051801100320884639851904d23b9434087531e1e007a008c009004602ec06180a300060084000801101fa004c59d812515f9004e00080210006002401180bb0186028c0458ef500220144135801301fa2eb41438b0c8023002401180bb0186027c77a8099000600840d8800105f607ec0b6802900ee00440278afc8023002404c80230176030c04f81b105f607ec0b6802900ee022c77a800d0006000401084231dca1a0401b8b9300222c5200fc217146900460088b591a9a2d12008c2eb05262eb2006c00900463bd40068009004606c400f82e300060084000863d0176030c045801100a23084110804300990146009805115fa2c1c0388b1480a3108c1ea86830d9a163c027c0b316b5004e58f8b2702422bba008c2e30862386430a85090a061584404840c801b00241f08022800700240118ef50006008421b80010012008c028804f0176030c05182390012008c008822100a202ec63985190186028c16f8003009e0004010800d173a1d5c0788cb719022d3a008c00300a2013c01084370002002401184230176030c05180130022017a027c00100420024011842305d6013c5d6828f053201641108a0b00e62832006cd3f086e2c8458b8b1b0c56003202fcb5d164637cc178811280b32bc42e28af280a3000c00080210012008c0d882fb0d6e0064028812900a6016457b83ed0161016621183cd00d1014621182eb009e2eb414c8a050b8a280a001c00900463bd400480230362007c171805100b218f400180131842010c11080bb009b31cc3a483508027000401080230176004c58086f515f1004e1758bad00620aaa001c05900a2008421b80010012008c21186b7009a000c0548013059e0bac5d68e93023e0a6406b825080b3014400482e3000200840118431098e18f470c85030d1a017c02c826b15f1))) (q (q (ReplayFast.packedGroup 6 0x10e40c2812905a211cc0b78d9d00fd0026001801700320074004812d010a03f404682d10cb6083c5c08069058a04a2004c01d0006005c00c800900ba04cc029820f026e02f411082c5012a0a3408d4009803a05340018017006a00cc07b800909f20884162815d007500d600e8003041e057c110804e8067083c00182df002e01c4069817116f61c2c1198147006613d4051815b01760b142928c72806710e42f882cf173e01e43a3804b006a374c4178332803b051c00b801901de023c01580e300b20b742f882f9087213e473481128007000c00c801d0056083c09b401d802e000c00e80e3041e01b200ec0170e16000c004801f087613e400e8063011e034416e817702f2044438f83a70bf6058c04c873901f603fa00ec00107b61d3c3a8820f0caa195c03480f919921e8c2a8810f02861d8402f4009806603ba001c147002e00640de8ef50176000c01e800900ba03bc07e80e901e605342a8400983ca0024015812d00a604d406f80c880131c2c00480c700b1002627c811c8007006477a80bb03ca005c0de8003007a13e402e802b025a014c064816b003a02f406e80090ec2043201ec147003203dc0718133010a035c3c8805505f2010c3318287007a0492001c0191dea07940a38017011203dc0718133010a035c3c8805508a204f403c874701b20354001408980323bd40a380170112053c073811d005604b408680c901ba05aa08ec2f9087217cc0f2870b0226023c1688b9f17021d1c66e812882270b74389813d00f21d1c01a8dd3105e04743c4811e81cf017407e80f302ee044a044cef5002e0264044826b01cd03fe1d385aa81cf007407f80ee8113079400c80e7003a05341d387610112124408380f102ca01740968053001202f20b2c70b173e1d1c3a88dd30cae04740b240e7803203bc047802b00b21c4c17c819a81c3092c25185390a8236da051c4f900d9005e07080a30132005c061801d02e5038605180c3017603843a0816281c3039c0708025018505e6363805882e702d400b802682e308a45be40c7818e0eec028416f81d60b7c71c813f041601ca0b6c28f053204a403e807280e305ac00c8c17027a1a0c34581450d9a1d441ed8217041e01c403686b7044204942c780d682d700640968133042a071c06086830d9a1cfc10b820f012a04dc35b8221001105a60e3813282cb085c10a809b017e088435b80f30b1e03d2000c0010ee1058e000817282bf00040ee415d8002095a0a8c0010abd053e00086e4829b00044eb4147800238aa0a2c0010e29050e0008df8828300043f4413b8002227209cc001148904de0008ae0826b00045ba413380022d92096c001129904ae0008b628253000448e412580022c92090c0011639046e0008b3082330004599411380022712088c0011685043e0008ace821b00045b5410b80022dc207ec001118103de00089ba81eb00044d040f380022652077c001135d03a600089d281cb000442c40e380022ce206dc00116a5035e0008b0481a3000457d40c980022c42063c001162503160008a5e8183000454940bf800225c205bc00114f102ce0008a6c8163000454840a780021f62052c001145102860008a00813f00044fa409d8002279204dc00112b9025e0008a12812b00045174091800223ba047c00112550236000894e810b000449b407f800224fa03dc001129501d60008a3080e7000446c407180022872037c001145901b60008ac480d30004481406780022b5a031c0011571017e0008ade80bb00044ea405980022d5a02ac00116cd014e0008b7880a300045bb404f80022b8a026c001152900ae0008b54804f00045a5401f80022d2c00ec00100562dc40008b0b0002007c715801d004e008c77a80010d4a013414385b0809b000410a804312e1009e000801f004e207400081bd0d4a38ac0198043041e37e2021c42d008500ce000826c803f000400e801f042a083c5298ef501f1007e000801d003e00ac33b8027103a000421f82430a4e148401586770ee2167c71580331a9a0134149820f159e27d42b68e2d02861902026c42d037a010e16885f10e7e30c4254803b0d961b3427b84f90d06305c06c82370d8601fc04b8667041e1442019c001005619dc13640278002115a00ec00100562dc400e8001003e275c01980230cc6353410a8037017600c407f80271e1e146401f80991c460aa42a48cb705120a1c34780bf1652047424887c4807f00045444037800220ca019c00113ae0b44015863b0066253c460820f120602ec0408293006e1c8a019c00113ae0b443318215006602ec018803d152a1adc0ee403d8002020401f8293006e2792019c00113ae00c407f881b0c3e161c2f4854d03363092018c0011399009e0008b72804700044a1402184ca081c572401f80022dbc000801d00320a544a18b711be61d4432b873f139900760008b0a803300040154013802606642598d850b9a36ea009c54d0e1212cc6d885d31b0d0046000846103c1003e00081eb16a62bec14b8a12801b1c740318e28801300046ad400780022caa001cdd301290006004800301760d54004800301763bd404c80130186022c04f810d16a2003c00682f90006002477a81b1002610dc0008423088a0e8438680070a3208840fa400f874a2cda003c43708461c34387868307aa009a001c013001a) (ReplayFast.packedGroup 6 0x4408340058002001400e400f82c63bb400e4005800e00940078ef5000a009c01f40059dea003400b86cf092a0014004400f804a0034003801f002e137424a8005001d00960038261004a009e10a8026804b001c77a8261007d008e04d80a7013e00b403a401785fe0192007c06f001a006404a80a1001e11a46574007800200940038023002e085405f80b1018a01342208012802f006c09080db00b203bc07183f30165001e01280190c72000401080070b7236b400b854109ba36f2012c001004209fc0158d01003218ec0128187014900ae000800303421a840e18b82804b000401084df1abd008e00082bb0039005e00385b9003214e429f80231c0e00ba008c1a3034e011478d400b801618ec0d58101020e034c09780130032004400b80db02222fc40154011802600c40088025026a0a5406440298002008200dc0190056000410a80c0802f0854009801b085a00540a68001059e02fc02680170d021d1c60b80ed184a1804069808b0a9a13d412c8145003a0e143e585d4802f005402680bf0026374c3a9847b1e1e02a428c81d7002e02da00dc0150002030402e805300361f2c10880948037081c09b40158032000433b801c8027004c000809080070d3c001835080270854047400b86721dda001c049094201ac01a80150e3a030c01b832f000601dc23a4003802a1c7425682250942012401b832f003600d400584af018601ac0ce80771e9a00e4014827702fa06ec1638e330082004c0014037801601242578035018601ac0ce85bf06fe038401b83910a29006e0058049095e00d425084cb0186005438e806b033a0adc00d803b0b7e0df41d8841907220dfc070403b80921284197803b095a048c2b2403b8942012419783a90016072c04181d1026208fc02381068037132c25082b7009212bc01a80c3002a1c74035819d081e0de40438029071a03842508049065e015c00d817d1801006e11684a100920cbc0988565008e05546ae8277019500562508049006a00ec01e801b0186015c0ea833901860cbc0b080151e9900f61bf80c280771284024803b0002055201dc00b009212bc00d819d006a058407081f703e601ac3258247020e030c19c801506fa0e441c68de5020500d601d800b009206742578ed3006a00f4035838f016a0334014403d86f60e54070403580763b4c0058049095e067401e8395006a0dec070403d809201ac3fd403b81760124035871d00ee1fea01bc0cf019900d6067838e805b10b40c9802c806706346858004806317f40a887f8804b034404781111a9a00aa00bc2dd004a005a016c51f1e262e7429582a10ead005e21c85f3002d009621c8e68804716e40038dc48043002410b82130165007600e80b3041e04e200ec209042a018a00bc10909f2044a006c0190c7d002604b82150139000e09580db00f60084058400180123bd40008261006e009a000c0091dea000c04c8019001a000400b812d00f6007408281d901d601fc757828f053204a403981671d9d00760068019002e04b40048ef500f60004001801d02520a3c757807f04d6008a00ec2df0061005e0048ef5001a000400182df002e0064167801d0e9e1d4432a865706060094069802d006338e40a58030805b3bd400182df028204fc776864b0e3a0fc425f8e290172094c11481cd0739009660b8168803b002477a800d0002000c00e8033004a30942a6802c804b00cc00e800d059e002477a800100060b7c00b8099003204cc09a811b021610ac29b828f1b021b34618868301160454069874104a605d40a480250eaa00a2019c01d001a002477a80030032086c15982cd0b0e00cc09a8137023614dc14786cb0d720bbc74e8157012900ce0048003003a00341678ef500023094228854d09ea049c0a08033060500b616782df08961b342cd81410605007600682cf0012000c16f80170132006411282fd059a16a42d7801d026604d4018805d005a10ac626876d0d9900c631f805a803b0b7c61284510a9a13d412a81b5035d00360048003001a30dc013400d8006023c00b801900560b7438580091dea018c06d8121004e00343a78655022e045404580d30e82025c0ba829102b218fc6b6400d803200ac0478d8b04d60442004c00305be08cc00b80990032002400680e501de023c015805901b61c2c16e8439003a04846b0858b0eae1d6c2c886831bae1a446c5832c803b089422587570d1e11347878c8f08f6161c28c802701e202a430882830b2636041a6806b0b8500360048003002e026400c801d059e003409d805d0266014c09a842b0882046c01686cb0d9a374c3a98b930d0611ec09b8117038e02ac04980ac805b089416f80190fea0a6401d8094801b000c004801d059e053416f800d01d200d407a822508961b3418180310532360404d8eed02a602ba006c0030012007416f8099005a00340278051006a0464112820b00ea00ee09f8eed02ce0c5201ac53700672e2c366400d8012000c00e802d059e053416f80990066089400681410606289436587a1000d0036112864b1dda060425f84b9001900ce22587570d1e1b342268f0f191e11ec3d185870a3203c405481ef00be0a64033809f1b02164c1a185c2805b000c16f80bb044215240a0802d00c100760a68019025a01ec07e808d05a210e40c28129003a01a40b68080803b)) (q (ReplayFast.packedGroup 2 0x14005801f0036058c164801c800b001c00281610051001e00380090afe0024003800d0bc61cda004c0010039001600780050032005431d818709be005400d8013001201d40118d8f0135003e000800d000a004400f8005001a005c03e800e802f061c00440118032002c17d8d67002200cc00440118202) (ReplayFast.packedGroup 0 0x5000200840d380030351001600380190026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26711 : (runProg 6 (evenMask 217) (s26711,get4 s26711 0) p26711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h43 h56 h64 h72 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u76 (R u72 Z185 72) 76) 100)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u100 (R u72 Z2063 72) 100) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),(R Z5347 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z4654 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1409 u92 92),(R Z5488 u43 43),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2527 49),(R Z6538 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R u76 Z548 76),(R (R Z5109 u43 43) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5607 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2768,Z6694,Z2768,Z2768⟩,Z3732⟩,⟨⟨(R u24 Z990 24),(R Z5228 u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1971 u104 104),(R Z5966 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2996,(R (R Z7716 u92 92) u108 108),Z2996,Z2996⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4426 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1261 29),Z5388,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u72 Z286 72),(R Z4703 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1472 29),(R Z5516 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2558 113),(R Z6574 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3501⟩,⟨⟨Z750,(R Z5136 u78 78),Z750,Z750⟩,⟨(R u100 Z1749 100),(R Z5661 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u103 Z2827 103),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3783⟩,⟨⟨Z1019,(R (R Z5253 u79 79) u112 112),Z1019,Z1019⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6007 u68 68),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3033,(R (R Z7798 u104 104) u108 108),Z3033,Z3033⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4493 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1328,Z5424,Z1328,Z1328⟩,⟨Z2440,Z6412,Z2440,Z2440⟩,Z3317⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1496 93),Z5552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2612 113),(R Z6606 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3586⟩,⟨⟨Z921,(R Z5176 u78 78),Z921,Z921⟩,⟨(R u103 Z1808 103),(R (R Z5732 u43 43) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7346 u92 92) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3861⟩,⟨⟨Z1105,(R Z5284 u79 79),Z1105,Z1105⟩,⟨Z2156,(R Z6070 u104 104),Z2156,Z2156⟩,⟨Z3052,Z7846,Z3052,Z3052⟩,Z4257⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4543 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1363,Z5451,Z1363,Z1363⟩,⟨(R u113 Z2508 113),(R Z6496 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3355⟩,⟨⟨(R u76 Z488 76),(R Z5088 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),(R Z5579 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2676 u120 120),Z6654,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3642⟩,⟨⟨Z967,(R Z5206 u79 79),Z967,Z967⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5805 u43 43),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2978,(R Z7544 u104 104),Z2978,Z2978⟩,Z3947⟩,⟨⟨Z1146,Z5314,Z1146,Z1146⟩,⟨(R Z2236 u108 108),Z6150,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3080,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4367,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5358 u112 112),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2319 109),(R Z6252 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3197⟩,⟨⟨Z244,Z4667,Z244,Z244⟩,⟨Z1415,(R (R Z5494 u43 43) u112 112),Z1415,Z1415⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5114 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5633 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,(R Z6710 u64 64),Z2778,Z2778⟩,Z3741⟩,⟨⟨(R u24 Z995 24),(R Z5233 u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1975,(R Z5980 u68 68),Z1975,Z1975⟩,⟨Z3000,(R (R Z7722 u64 64) u92 92),Z3000,Z3000⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4446 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),(R (R Z5403 u43 43) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2337 45),(R Z6374 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3258⟩,⟨⟨Z300,Z4727,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5525,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),Z6582,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5142 u43 43) u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1753 100),(R Z5688 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2831,Z7029,Z2831,Z2831⟩,Z3800⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R Z5259 u79 79) u96 96),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2115 109),(R Z6016 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3038,(R Z7808 u104 104),Z3038,Z3038⟩,(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,Z5429,Z1343,Z1343⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6420 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3321⟩,⟨⟨(R u1 Z420 1),(R Z5073 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨(R u113 Z2616 113),(R Z6614 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨Z926,(R (R Z5182 u43 43) u78 78),Z926,Z926⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R Z5737 u96 96),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩,⟨(R u113 Z2939 113),(R Z7493 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3874⟩,⟨⟨Z1114,(R Z5296 u79 79),Z1114,Z1114⟩,⟨Z2181,Z6082,Z2181,Z2181⟩,Z3060,Z4266⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4550 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,(R Z5457 u96 96),Z1376,Z1376⟩,⟨(R u113 Z2512 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u76 Z500 76),(R Z5093 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1555 29),Z5586,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2694 49),Z6662,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3651⟩,⟨⟨Z971,(R (R Z5211 u79 79) u96 96),Z971,Z971⟩,⟨Z1936,(R Z5844 u112 112),Z1936,Z1936⟩,⟨Z2984,(R Z7582 u92 92),Z2984,Z2984⟩,(R Z4130 u78 78)⟩,⟨⟨(R u24 Z1152 24),Z5325,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2240 u108 108),Z6180,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3101 u92 92) u108 108),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4403 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1212 24),(R (R Z5367 u43 43) u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2323 109),Z6274,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3205⟩,⟨⟨Z264,(R Z4684 u43 43),Z264,Z264⟩,⟨Z1422,(R Z5500 u112 112),Z1422,Z1422⟩,⟨(R u113 Z2550 113),Z6558,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩,⟨⟨(R Z692 u16 16),(R (R Z5122 u78 78) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u120 120),(R (R Z6805 u64 64) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3760⟩,⟨⟨Z999,(R Z5238 u79 79),Z999,Z999⟩,⟨(R u103 Z2020 103),(R Z5991 u68 68),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z3021,(R (R Z7731 u64 64) u92 92),Z3021,Z3021⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R Z5411 u112 112),Z1304,Z1304⟩,⟨(R u109 Z2361 109),Z6386,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5058 u78 78) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),Z5530,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5147 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5700 u112 112),Z1765,Z1765⟩,⟨(R u56 Z2843 56),Z7202,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3845⟩,⟨⟨(R u93 Z1070 93),(R (R Z5265 u79 79) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),(R (R Z6027 u64 64) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3044,(R Z7821 u108 108),Z3044,Z3044⟩,(R (R Z4231 u43 43) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4525 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,(R Z5437 u43 43),Z1353,Z1353⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3331⟩,⟨⟨Z455,(R (R Z5077 u78 78) u96 96),Z455,Z455⟩,⟨(R u29 Z1504 29),Z5569,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2652 u36 36),(R Z6624 u104 104),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3618⟩,⟨⟨Z932,(R Z5192 u78 78),Z932,Z932⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R Z5742 u43 43) u96 96),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩,⟨Z2959,(R (R Z7521 u64 64) u92 92),Z2959,Z2959⟩,Z3879⟩,⟨⟨Z1138,(R (R Z5302 u43 43) u79 79),Z1138,Z1138⟩,⟨(R Z2185 u108 108),Z6094,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3067,Z4279⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z4602 u112 112),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1383,(R Z5462 u96 96),Z1383,Z1383⟩,⟨(R u113 Z2517 113),(R Z6516 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3385⟩,⟨⟨Z512,(R Z5099 u78 78),Z512,Z512⟩,⟨(R u29 Z1565 29),Z5596,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2719 113),Z6668,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3675⟩,⟨⟨Z981,(R (R Z5217 u79 79) u112 112),Z981,Z981⟩,⟨Z1945,(R (R Z5855 u43 43) u112 112),Z1945,Z1945⟩,⟨Z2988,Z7625,Z2988,Z2988⟩,(R Z4136 u78 78)⟩,⟨⟨Z1160,Z5333,Z1160,Z1160⟩,⟨(R u45 Z2297 45),Z6194,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5383,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 Z2328 109),(R Z6358 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨(R u72 Z276 72),(R Z4697 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1431,Z5507,Z1431,Z1431⟩,⟨(R u113 Z2554 113),(R Z6566 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3491⟩,⟨⟨(R Z745 u16 16),(R Z5129 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1732,(R Z5656 u96 96),Z1732,Z1732⟩,⟨Z2787,(R (R Z6817 u64 64) u68 68),Z2787,Z2787⟩,Z3764⟩,⟨⟨(R u24 Z1006 24),(R Z5245 u79 79),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5998 u68 68) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3029,Z7761,Z3029,Z3029⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z5418,Z1321,Z1321⟩,⟨(R u45 Z2398 45),(R Z6398 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R (R Z5062 u78 78) u79 79) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1492 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2602 113),(R Z6599 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩,⟨⟨Z904,(R Z5162 u78 78),Z904,Z904⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5720 u96 96) u112 112),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7275 u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3854⟩,⟨⟨(R u93 Z1083 93),(R (R Z5279 u43 43) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2146,Z6050,Z2146,Z2146⟩,⟨Z3048,Z7835,Z3048,Z3048⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4533 u96 96) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u92 92),Z5445,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2504 49),Z6442,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3341⟩,⟨⟨Z476,(R (R Z5083 u78 78) u112 112),Z476,Z476⟩,⟨(R u29 Z1508 29),(R Z5574 u43 43),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u100 Z2668 100),(R Z6634 u108 108),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3633⟩,⟨⟨Z941,(R (R Z5197 u79 79) u96 96),Z941,Z941⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5750 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2970,(R Z7540 u104 104),Z2970,Z2970⟩,Z3883⟩,⟨⟨(R Z1142 u88 88),(R Z5310 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2229,(R Z6126 u92 92),Z2229,Z2229⟩,(R Z3074 u64 64),(R Z4293 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z4615,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1404,(R Z5476 u112 112),Z1404,Z1404⟩,⟨Z2522,(R Z6528 u92 92),Z2522,Z2522⟩,Z3422⟩,⟨⟨(R u76 Z541 76),(R Z5103 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),(R (R Z5602 u43 43) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u56 Z2748 56),Z6680,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3710⟩,⟨⟨Z985,(R Z5222 u79 79),Z985,Z985⟩,⟨Z1957,(R Z5868 u112 112),Z1957,Z1957⟩,⟨Z2992,(R (R (R Z7705 u92 92) u104 104) u108 108),Z2992,Z2992⟩,(R Z4143 u78 78)⟩,⟨⟨Z1193,Z5339,Z1193,Z1193⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3150 93) 109),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4362,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1199 u88 88),Z5350,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3183⟩,⟨⟨(R u1 Z207 1),(R Z4655 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1410 u92 92),(R Z5489 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2528 49),(R Z6540 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R Z564 u79 79),(R (R Z5110 u78 78) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5619 u43 43),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2769,Z6696,Z2769,Z2769⟩,Z3733⟩,⟨⟨Z991,(R (R Z5229 u43 43) u79 79),Z991,Z991⟩,⟨(R Z1972 u104 104),(R Z5974 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2997,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2997,Z2997⟩,(R Z4163 u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4427 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1278,Z5389,Z1278,Z1278⟩,⟨(R u45 Z2333 45),Z6368,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3237⟩,⟨⟨(R u72 Z289 72),(R Z4707 u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1476 29),Z5519,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2574,(R Z6576 u108 108),Z2574,Z2574⟩,Z3505⟩,⟨⟨Z830,(R Z5137 u78 78),Z830,Z830⟩,⟨(R u100 Z1750 100),(R Z5662 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2828,(R (R Z6873 u64 64) u68 68),Z2828,Z2828⟩,Z3794⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5255 u79 79),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u103 Z2029 103),(R Z6008 u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3034,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3034,Z3034⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4494 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1329,(R Z5425 u43 43),Z1329,Z1329⟩,⟨(R (R Z2458 u16 16) u64 64),Z6414,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3318⟩,⟨⟨(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R (R Z5070 u78 78) u79 79),(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),(R Z5553 u43 43),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩,⟨⟨Z922,(R (R (R Z5178 u43 43) u78 78) u112 112),Z922,Z922⟩,⟨(R u103 Z1809 103),(R (R Z5733 u96 96) u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2921 113),(R (R Z7352 u64 64) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩,⟨⟨(R u24 Z1107 24),(R (R Z5292 u43 43) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2157,(R Z6074 u108 108),Z2157,Z2157⟩,⟨Z3054,(R Z7848 u64 64),Z3054,Z3054⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4545 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z5452,Z1368,Z1368⟩,⟨(R u113 Z2509 113),(R Z6498 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨(R u76 Z489 76),(R Z5089 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1535 93),(R Z5580 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2682 49),Z6656,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩,⟨⟨Z968,(R Z5208 u79 79),Z968,Z968⟩,⟨Z1924,(R Z5808 u112 112),Z1924,Z1924⟩,⟨Z2979,(R (R Z7545 u64 64) u104 104),Z2979,Z2979⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R Z1147 u88 88),Z5318,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2237 u108 108),Z6162,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3083,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4378 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1206 24),Z5361,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2320 109),Z6258,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3199⟩,⟨⟨Z247,Z4671,Z247,Z247⟩,⟨Z1417,(R Z5496 u43 43),Z1417,Z1417⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5116 u78 78) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5638 u43 43) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2779,(R Z6766 u68 68),Z2779,Z2779⟩,Z3756⟩,⟨⟨(R u24 Z996 24),(R Z5234 u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1976 u104 104),(R (R Z5986 u68 68) u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3006,(R Z7725 u92 92),Z3006,Z3006⟩,(R (R Z4171 u78 78) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4447 u43 43),Z35,Z35⟩,⟨(R u93 Z1292 93),(R Z5405 u43 43),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3259⟩,⟨⟨Z314,Z4728,Z314,Z314⟩,⟨(R u93 Z1485 93),(R Z5526 u43 43),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5693 u43 43) u112 112),Z1755,Z1755⟩,⟨(R u103 Z2832 103),(R Z7087 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3823⟩,⟨⟨Z1042,(R (R Z5261 u79 79) u96 96),Z1042,Z1042⟩,⟨(R u109 Z2116 109),(R Z6018 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z7810 u104 104),Z3041,Z3041⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4517 u96 96),Z88,Z88⟩,⟨Z1350,Z5430,Z1350,Z1350⟩,⟨(R u49 Z2490 49),(R Z6424 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3323⟩,⟨⟨(R u65 Z434 65),(R Z5074 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z5558,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2617 113),(R Z6616 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩,⟨⟨Z927,(R (R Z5184 u78 78) u112 112),Z927,Z927⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R (R Z5738 u43 43) u96 96) u112 112),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2942,Z7498,Z2942,Z2942⟩,Z3875⟩,⟨⟨Z1127,(R Z5297 u79 79),Z1127,Z1127⟩,⟨Z2182,Z6086,Z2182,Z2182⟩,Z3061,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4551 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R (R Z5458 u43 43) u96 96),Z1380,Z1380⟩,⟨(R u113 Z2513 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨(R u76 Z501 76),(R Z5095 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1556 29),Z5589,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3663⟩,⟨⟨Z972,(R Z5213 u79 79),Z972,Z972⟩,⟨Z1937,(R Z5845 u112 112),Z1937,Z1937⟩,⟨Z2985,(R Z7585 u92 92),Z2985,Z2985⟩,(R Z4131 u78 78)⟩,⟨⟨(R u24 Z1154 24),Z5326,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,(R (R Z3102 u92 92) u108 108),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4409,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5368 u96 96) u112 112),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2324 109),Z6280,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3206⟩,⟨⟨Z265,(R Z4686 u43 43),Z265,Z265⟩,⟨Z1424,(R Z5501 u112 112),Z1424,Z1424⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3467⟩,⟨⟨(R Z693 u16 16),(R Z5125 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2783 u120 120),(R (R Z6807 u68 68) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3761⟩,⟨⟨(R u24 Z1000 24),(R (R Z5241 u43 43) u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z2021 103),(R Z5994 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z3023 u43 43),(R (R Z7732 u64 64) u92 92),(R Z3023 u43 43),(R Z3023 u43 43)⟩,(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5415,Z1307,Z1307⟩,⟨(R u109 Z2363 109),Z6390,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3291⟩,⟨⟨(R u72 Z329 72),(R (R Z5059 u78 78) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1489 93),(R Z5533 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2589 49),Z6595,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5158 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),(R Z5701 u112 112),(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7207 u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3847⟩,⟨⟨(R u93 Z1076 93),(R (R Z5266 u79 79) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z6028 u64 64) u68 68),Z2136,Z2136⟩,⟨Z3045,(R Z7825 u108 108),Z3045,Z3045⟩,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4527 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u92 92),(R Z5438 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2497 49),Z6432,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3333⟩,⟨⟨Z459,(R Z5079 u78 78),Z459,Z459⟩,⟨(R u29 Z1505 29),Z5570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u100 Z2662 100),(R (R Z6626 u64 64) u104 104),(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3619⟩,⟨⟨Z933,(R Z5193 u79 79),Z933,Z933⟩,⟨Z1871,(R (R Z5744 u96 96) u112 112),Z1871,Z1871⟩,⟨Z2962,(R Z7523 u104 104),Z2962,Z2962⟩,Z3880⟩,⟨⟨Z1139,(R (R Z5304 u79 79) u112 112),Z1139,Z1139⟩,⟨(R Z2186 u108 108),(R Z6098 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3068,Z4280⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4603 u112 112),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1400,(R Z5463 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2518 113),(R Z6518 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3390⟩,⟨⟨Z524,(R Z5100 u78 78),Z524,Z524⟩,⟨(R u29 Z1566 29),Z5597,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2731,(R Z6671 u64 64),Z2731,Z2731⟩,Z3677⟩,⟨⟨Z982,(R Z5219 u79 79),Z982,Z982⟩,⟨Z1947,(R (R Z5856 u43 43) u112 112),Z1947,Z1947⟩,⟨Z2989,(R Z7626 u64 64),Z2989,Z2989⟩,(R Z4138 u78 78)⟩,⟨⟨Z1187,(R Z5334 u43 43),Z1187,Z1187⟩,⟨(R u45 Z2299 45),Z6198,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3121 29) 45),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,(R Z5384 u43 43),Z1254,Z1254⟩,⟨Z2329,(R Z6360 u92 92),Z2329,Z2329⟩,Z3211⟩,⟨⟨(R u72 Z277 72),(R Z4699 u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1437 u12 12),Z5508,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2555 113),(R Z6567 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨(R Z746 u16 16),(R (R Z5132 u43 43) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1734 u36 36),(R (R Z5657 u43 43) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u56 Z2789 56),(R (R Z6833 u68 68) u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3765⟩,⟨⟨(R u24 Z1007 24),(R Z5246 u79 79),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6000 u68 68) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3030,(R (R Z7781 u64 64) u108 108),Z3030,Z3030⟩,(R Z4197 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4471 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1322,Z5419,Z1322,Z1322⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6406 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5064 u78 78) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1493 93),(R Z5539 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2603 113),(R Z6600 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨Z906,(R Z5163 u78 78),Z906,Z906⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z5722 u96 96),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u56 Z2852 56),Z7285,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3855⟩,⟨⟨(R u93 Z1088 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2150,(R Z6058 u92 92),Z2150,Z2150⟩,⟨Z3049,Z7840,Z3049,Z3049⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4534 u96 96) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨Z477,(R Z5085 u78 78),Z477,Z477⟩,⟨(R u29 Z1509 29),(R Z5575 u43 43),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2669,(R Z6636 u108 108),Z2669,Z2669⟩,Z3635⟩,⟨⟨Z957,(R Z5199 u79 79),Z957,Z957⟩,⟨(R u109 Z1905 109),(R Z5751 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2973,(R Z7541 u104 104),Z2973,Z2973⟩,Z3885⟩,⟨⟨(R Z1143 u88 88),(R Z5311 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,(R Z3075 u64 64),(R Z4294 u112 112)⟩⟩,⟨⟨⟨Z194,Z4619,Z194,Z194⟩,⟨Z1406,Z5478,Z1406,Z1406⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨(R u76 Z542 76),(R (R Z5104 u78 78) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1590 93),(R (R Z5603 u96 96) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2749 56),Z6682,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3715⟩,⟨⟨Z986,(R Z5223 u79 79),Z986,Z986⟩,⟨Z1967,(R Z5954 u68 68),Z1967,Z1967⟩,⟨Z2993,(R (R (R Z7711 u64 64) u92 92) u104 104),Z2993,Z2993⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R Z1195 u88 88),Z5340,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2312 45),Z6212,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4351 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,Z5351,Z1200,Z1200⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3195⟩,⟨⟨(R u65 Z221 65),Z4662,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1411 u92 92),Z5491,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2529 49),(R Z6542 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5112 u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5620 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2770,(R Z6698 u64 64),Z2770,Z2770⟩,Z3735⟩,⟨⟨Z992,(R (R Z5230 u79 79) u112 112),Z992,Z992⟩,⟨(R Z1973 u104 104),(R Z5976 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2998,(R Z7720 u92 92),Z2998,Z2998⟩,(R (R Z4166 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4434,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z5401,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2335 45),(R Z6370 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3242⟩,⟨⟨Z292,Z4722,Z292,Z292⟩,⟨(R u29 Z1479 29),(R Z5521 u96 96),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2575,Z6578,Z2575,Z2575⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5139 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1751 100),(R Z5675 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u103 Z2829 103),(R Z6876 u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3797⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5256 u79 79),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u56 Z2044 56),(R Z6010 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3035,(R Z7803 u104 104),Z3035,Z3035⟩,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4495 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R Z5426 u112 112),Z1330,Z1330⟩,⟨(R (R Z2459 u16 16) u64 64),Z6416,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3319⟩,⟨⟨Z406,(R (R Z5071 u78 78) u79 79),Z406,Z406⟩,⟨(R u93 Z1498 93),(R Z5554 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2614 113),(R Z6610 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩,⟨⟨Z923,(R (R Z5180 u43 43) u78 78),Z923,Z923⟩,⟨(R u100 Z1847 100),(R Z5735 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2933 113),Z7390,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3868⟩,⟨⟨(R u24 Z1108 24),(R (R Z5293 u79 79) u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨Z3055,(R Z7851 u64 64),Z3055,Z3055⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4546 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z5453,Z1369,Z1369⟩,⟨(R u113 Z2510 113),(R Z6500 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨Z495,(R Z5090 u78 78),Z495,Z495⟩,⟨Z1553,Z5584,Z1553,Z1553⟩,⟨(R u49 Z2687 49),Z6658,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3647⟩,⟨⟨Z969,(R Z5209 u79 79),Z969,Z969⟩,⟨Z1927,(R Z5809 u112 112),Z1927,Z1927⟩,⟨Z2982,Z7559,Z2982,Z2982⟩,(R (R Z4123 u78 78) u79 79)⟩,⟨⟨Z1148,(R Z5322 u112 112),Z1148,Z1148⟩,⟨(R Z2238 u108 108),(R Z6166 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3089,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5362,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2321 109),Z6260,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3201⟩,⟨⟨Z255,(R (R Z4675 u43 43) u112 112),Z255,Z255⟩,⟨Z1418,(R Z5497 u43 43),Z1418,Z1418⟩,⟨Z2548,Z6552,Z2548,Z2548⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5118 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5640 u43 43),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2780,(R Z6770 u68 68),Z2780,Z2780⟩,Z3758⟩,⟨⟨Z997,(R Z5235 u79 79),Z997,Z997⟩,⟨(R u103 Z2015 103),(R (R Z5988 u68 68) u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3012,(R (R Z7729 u64 64) u92 92),Z3012,Z3012⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4450 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R Z5409 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2339 45),Z6380,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3260⟩,⟨⟨Z317,Z4731,Z317,Z317⟩,⟨(R u93 Z1486 93),(R Z5527 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5145 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z5697 u43 43),Z1756,Z1756⟩,⟨(R u103 Z2833 103),(R (R Z7127 u64 64) u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3830⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5262 u43 43) u79 79) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2121 109),(R Z6024 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,(R (R Z7817 u64 64) u104 104),Z3042,Z3042⟩,(R Z4226 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4518 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,(R Z5432 u96 96),Z1351,Z1351⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3324⟩,⟨⟨(R u65 Z441 65),(R Z5075 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z5566 u43 43),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2628,(R Z6618 u104 104),Z2628,Z2628⟩,Z3615⟩,⟨⟨Z928,(R (R Z5185 u78 78) u112 112),Z928,Z928⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R Z5740 u43 43) u96 96),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2946,(R Z7500 u64 64),Z2946,Z2946⟩,Z3876⟩,⟨⟨Z1128,(R (R (R Z5298 u43 43) u79 79) u112 112),Z1128,Z1128⟩,⟨(R Z2183 u108 108),Z6088,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3062,Z4277⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4599 u43 43),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1381,(R (R Z5459 u96 96) u112 112),Z1381,Z1381⟩,⟨(R u113 Z2514 113),(R Z6512 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3382⟩,⟨⟨Z505,(R (R Z5096 u43 43) u78 78),Z505,Z505⟩,⟨(R u29 Z1557 29),(R Z5593 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2713 113),Z6666,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3670⟩,⟨⟨Z979,(R Z5215 u79 79),Z979,Z979⟩,⟨Z1940,(R Z5846 u112 112),Z1940,Z1940⟩,⟨Z2986,(R (R Z7587 u64 64) u92 92),Z2986,Z2986⟩,(R Z4134 u78 78)⟩,⟨⟨(R u24 Z1155 24),Z5328,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2254,Z6184,Z2254,Z2254⟩,(R (R Z3103 u92 92) u108 108),Z4321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4411,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5371 u96 96),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3207⟩,⟨⟨Z267,(R Z4687 u43 43),Z267,Z267⟩,⟨Z1426,(R Z5502 u112 112),Z1426,Z1426⟩,⟨(R u113 Z2552 113),Z6562,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩,⟨⟨(R Z694 u16 16),(R Z5126 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1712,Z5651,Z1712,Z1712⟩,⟨(R Z2784 u120 120),(R Z6809 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3762⟩,⟨⟨(R u24 Z1001 24),(R (R Z5242 u79 79) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2022 103),(R Z5995 u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3026,(R Z7734 u108 108),Z3026,Z3026⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1310,Z5416,Z1310,Z1310⟩,⟨(R u45 Z2385 45),Z6392,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5060 u78 78) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1490 93),(R Z5535 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2590 49),Z6596,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3564⟩,⟨⟨Z883,(R (R Z5159 u43 43) u78 78),Z883,Z883⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5718 u96 96),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2846 56),(R Z7216 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3849⟩,⟨⟨(R u93 Z1077 93),(R (R Z5267 u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2139,Z6030,Z2139,Z2139⟩,⟨Z3046,(R Z7830 u108 108),Z3046,Z3046⟩,(R Z4242 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4529 u43 43) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1355 u92 92),Z5441,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2500 49),Z6434,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3337⟩,⟨⟨Z465,(R Z5081 u78 78),Z465,Z465⟩,⟨(R u29 Z1506 29),Z5571,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2663,(R (R Z6627 u64 64) u104 104),Z2663,Z2663⟩,Z3620⟩,⟨⟨Z934,(R Z5194 u79 79),Z934,Z934⟩,⟨(R u45 Z1880 45),(R (R Z5745 u96 96) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2965,(R Z7531 u104 104),Z2965,Z2965⟩,Z3881⟩,⟨⟨Z1140,(R (R Z5305 u79 79) u112 112),Z1140,Z1140⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,Z3072,Z4288⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4604 u112 112),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1401,Z5474,Z1401,Z1401⟩,⟨(R u113 Z2519 113),(R Z6520 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩,⟨⟨Z529,(R Z5101 u78 78),Z529,Z529⟩,⟨(R u29 Z1567 29),(R Z5599 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2734,Z6674,Z2734,Z2734⟩,Z3679⟩,⟨⟨Z983,(R Z5220 u79 79),Z983,Z983⟩,⟨Z1948,(R Z5866 u112 112),Z1948,Z1948⟩,⟨Z2990,(R (R Z7696 u64 64) u92 92),Z2990,Z2990⟩,(R Z4139 u78 78)⟩,⟨⟨Z1191,(R Z5335 u112 112),Z1191,Z1191⟩,⟨(R u45 Z2300 45),(R Z6202 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3141 93) 109),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4423,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),(R Z5385 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z283,(R Z4701 u112 112),Z283,Z283⟩,⟨(R u29 Z1468 29),(R Z5510 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2556 113),(R Z6570 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩,⟨⟨(R Z747 u16 16),(R (R Z5133 u78 78) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u36 36),(R (R Z5658 u96 96) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u56 Z2792 56),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3767⟩,⟨⟨(R u24 Z1008 24),(R (R Z5247 u79 79) u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6002 u68 68) u108 108),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z3031,Z7789,Z3031,Z3031⟩,(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4491 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1323,(R Z5420 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2420 109),(R Z6408 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u103 Z342 103),(R (R Z5066 u78 78) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1494 93),(R Z5540 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2604 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩,⟨⟨Z907,(R Z5164 u78 78),Z907,Z907⟩,⟨(R u103 (R u100 Z1798 100) 103),(R Z5723 u96 96),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7312 u104 104),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3857⟩,⟨⟨Z1095,(R Z5282 u79 79),Z1095,Z1095⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨Z3050,(R Z7842 u64 64),Z3050,Z3050⟩,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4535 u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1359 u92 92),(R Z5448 u43 43),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2506 113),(R Z6446 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨Z478,(R Z5086 u78 78),Z478,Z478⟩,⟨(R u29 Z1510 29),(R Z5576 u43 43),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u100 Z2670 100),(R Z6638 u108 108),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3639⟩,⟨⟨Z959,(R (R Z5203 u79 79) u112 112),Z959,Z959⟩,⟨(R u109 Z1906 109),(R Z5752 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2975,(R Z7542 u104 104),Z2975,Z2975⟩,Z3886⟩,⟨⟨(R Z1144 u88 88),(R Z5312 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2234,(R Z6138 u104 104),Z2234,Z2234⟩,(R Z3077 u64 64),(R Z4295 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1407 u92 92),Z5479,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2525 49),Z6535,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3427⟩,⟨⟨(R u76 Z546 76),(R Z5106 u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1592 93),(R Z5605 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2750 56),Z6684,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3726⟩,⟨⟨Z988,(R (R Z5224 u79 79) u96 96),Z988,Z988⟩,⟨Z1968,(R Z5958 u68 68),Z1968,Z1968⟩,⟨Z2994,(R (R Z7712 u92 92) u108 108),Z2994,Z2994⟩,(R (R Z4147 u78 78) u96 96)⟩,⟨⟨(R Z1196 u88 88),(R Z5341 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158,Z4357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4365,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1203 24),Z5354,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3196⟩,⟨⟨(R u65 Z227 65),Z4666,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1414,Z5493,Z1414,Z1414⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R Z5113 u78 78),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5622,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2777,(R Z6707 u64 64),Z2777,Z2777⟩,Z3739⟩,⟨⟨(R u24 Z994 24),(R Z5232 u79 79),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1974 u104 104),(R Z5978 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2999,(R Z7721 u92 92),Z2999,Z2999⟩,(R (R Z4167 u43 43) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),Z5402,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2336 45),(R Z6372 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3244⟩,⟨⟨(R Z298 u78 78),Z4723,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1483 29),Z5523,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5141 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1752 100),Z5677,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u103 Z2830 103),(R Z6951 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3799⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z5257 u79 79),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R Z6014 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,(R Z7804 u104 104),Z3037,Z3037⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4503,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6418 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u1 Z408 1),(R (R Z5072 u78 78) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z5556,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2615 113),(R Z6612 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3596⟩,⟨⟨Z924,(R (R Z5181 u43 43) u78 78),Z924,Z924⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5736 u96 96),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2934 113),(R Z7490 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3873⟩,⟨⟨(R u24 Z1111 24),(R Z5295 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,Z3056,Z4262⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4549 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z5455 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2511 113),(R (R Z6502 u92 92) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨(R u76 Z499 76),(R (R Z5091 u78 78) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1554 29),Z5585,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2688 49),Z6660,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3649⟩,⟨⟨Z970,(R Z5210 u79 79),Z970,Z970⟩,⟨Z1934,(R Z5810 u112 112),Z1934,Z1934⟩,⟨Z2983,(R (R Z7581 u92 92) u108 108),Z2983,Z2983⟩,(R Z4126 u78 78)⟩,⟨⟨(R u24 Z1151 24),Z5324,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2239 u108 108),Z6178,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3099 u108 108),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4401 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5364 u96 96),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2322 109),(R Z6262 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3202⟩,⟨⟨Z256,(R Z4683 u43 43),Z256,Z256⟩,⟨Z1420,(R Z5498 u43 43),Z1420,Z1420⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5121 u43 43) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5644 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2781 u120 120),(R (R Z6798 u68 68) u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3759⟩,⟨⟨Z998,(R (R Z5236 u79 79) u96 96),Z998,Z998⟩,⟨(R u103 Z2016 103),(R Z5990 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3020 u43 43),(R Z7730 u92 92),(R Z3020 u43 43),(R Z3020 u43 43)⟩,(R Z4179 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),(R Z5410 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2360 109),Z6382,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3261⟩,⟨⟨(R Z321 u8 8),(R (R Z5057 u78 78) u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),Z5529,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2587 49),Z6590,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5146 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R Z5699 u112 112),Z1763,Z1763⟩,⟨(R Z2835 u120 120),Z7165,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3842⟩,⟨⟨Z1065,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1065,Z1065⟩,⟨(R u109 Z2122 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3043,(R Z7820 u108 108),Z3043,Z3043⟩,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4519 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1352,Z5434,Z1352,Z1352⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3328⟩,⟨⟨(R u65 Z447 65),(R Z5076 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),(R Z5567 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u56 Z2646 56),(R Z6620 u104 104),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3616⟩,⟨⟨Z931,(R (R Z5186 u78 78) u112 112),Z931,Z931⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R Z5741 u43 43) u96 96),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩,⟨Z2958,(R (R Z7514 u92 92) u104 104),Z2958,Z2958⟩,Z3878⟩,⟨⟨Z1131,(R (R Z5300 u43 43) u79 79),Z1131,Z1131⟩,⟨(R Z2184 u108 108),Z6090,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3066,Z4278⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4601 u112 112),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1382,(R Z5461 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2515 113),(R Z6514 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3384⟩,⟨⟨(R Z510 u78 78),(R (R Z5097 u78 78) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1564 29),Z5595,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2714 113),Z6667,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3671⟩,⟨⟨Z980,(R (R Z5216 u43 43) u79 79),Z980,Z980⟩,⟨Z1943,(R (R Z5854 u43 43) u112 112),Z1943,Z1943⟩,⟨Z2987,(R Z7622 u64 64),Z2987,Z2987⟩,(R Z4135 u78 78)⟩,⟨⟨(R u24 Z1158 24),Z5331,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u43 43),(R Z6192 u92 92),(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R (R Z2266 u12 12) u36 36) u43 43)⟩,(R (R Z3104 u92 92) u108 108),(R Z4325 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5372 u96 96),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3208⟩,⟨⟨(R Z270 u8 8),(R Z4691 u43 43),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1428,Z5506,Z1428,Z1428⟩,⟨(R u113 Z2553 113),Z6563,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩,⟨⟨(R Z695 u16 16),(R (R Z5127 u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,(R Z5654 u96 96),Z1731,Z1731⟩,⟨(R Z2786 u120 120),(R Z6812 u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3763⟩,⟨⟨Z1003,(R Z5244 u79 79),Z1003,Z1003⟩,⟨(R u103 Z2023 103),(R Z5996 u68 68),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3028,(R Z7740 u64 64),Z3028,Z3028⟩,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R u45 Z2386 45),Z6394,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u72 Z332 72),(R (R Z5061 u78 78) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1491 93),(R (R Z5536 u43 43) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2591 49),(R Z6598 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3566⟩,⟨⟨Z902,(R (R Z5160 u78 78) u112 112),Z902,Z902⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5719 u43 43) u96 96),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7247 u64 64) u92 92),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3850⟩,⟨⟨(R u93 Z1082 93),(R Z5278 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2140,Z6046,Z2140,Z2140⟩,⟨Z3047,Z7833,Z3047,Z3047⟩,(R Z4243 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4531 u43 43) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u92 92),(R Z5443 u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2502 49),Z6436,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3339⟩,⟨⟨Z466,(R (R Z5082 u43 43) u78 78),Z466,Z466⟩,⟨(R u29 Z1507 29),(R (R Z5572 u43 43) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u100 Z2664 100),(R Z6630 u108 108),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3632⟩,⟨⟨Z936,(R Z5196 u79 79),Z936,Z936⟩,⟨(R Z1894 u39 39),(R (R Z5746 u96 96) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2967,(R (R Z7539 u104 104) u108 108),Z2967,Z2967⟩,Z3882⟩,⟨⟨Z1141,(R (R Z5306 u79 79) u112 112),Z1141,Z1141⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3073 u64 64),(R Z4292 u43 43)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z4611,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1403,(R Z5475 u43 43),Z1403,Z1403⟩,⟨(R u113 Z2521 113),(R Z6524 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩,⟨⟨(R (R Z536 u12 12) u43 43),(R Z5102 u78 78),(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u29 Z1568 29),(R Z5601 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u56 Z2736 56),Z6676,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3708⟩,⟨⟨Z984,(R Z5221 u79 79),Z984,Z984⟩,⟨Z1950,(R Z5867 u112 112),Z1950,Z1950⟩,⟨Z2991,(R (R Z7704 u64 64) u92 92),Z2991,Z2991⟩,(R Z4142 u78 78)⟩,⟨⟨Z1192,Z5338,Z1192,Z1192⟩,⟨(R u45 Z2302 45),(R Z6208 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3147 93) 109),Z4341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4425 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1260 29),Z5387,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2331 45),Z6364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z285 72),(R Z4702 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1469 29),Z5512,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2557 113),(R Z6572 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩,⟨⟨(R Z748 u16 16),(R Z5135 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1736 u36 36),(R Z5660 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u56 Z2796 56),(R (R Z6848 u68 68) u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3771⟩,⟨⟨Z1009,(R Z5249 u79 79),Z1009,Z1009⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6006 u68 68),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3032,(R Z7795 u64 64),Z3032,Z3032⟩,(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4492 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,Z5422,Z1327,Z1327⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6410,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u103 Z345 103),(R (R (R Z5067 u43 43) u78 78) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),(R Z5541 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2605 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3585⟩,⟨⟨Z920,(R (R Z5173 u78 78) u112 112),Z920,Z920⟩,⟨(R u100 Z1799 100),(R Z5724 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7323,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3860⟩,⟨⟨(R u24 Z1098 24),(R Z5283 u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2152,Z6066,Z2152,Z2152⟩,⟨Z3051,Z7844,Z3051,Z3051⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4541 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z5449 u112 112),Z1360,Z1360⟩,⟨(R u113 Z2507 113),(R Z6494 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩,⟨⟨(R Z483 u12 12),(R Z5087 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5578 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u100 Z2674 100),(R (R Z6651 u64 64) u108 108),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3641⟩,⟨⟨Z960,(R Z5205 u79 79),Z960,Z960⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5802 u43 43) u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2976,(R Z7543 u104 104),Z2976,Z2976⟩,Z3923⟩,⟨⟨(R Z1145 u88 88),Z5313,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,Z3079,Z4302⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4651 u43 43),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1408 u92 92),Z5480,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3430⟩,⟨⟨(R u76 Z547 76),(R Z5108 u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1594 93),(R Z5606 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2754,Z6690,Z2754,Z2754⟩,Z3729⟩,⟨⟨Z989,(R Z5226 u79 79),Z989,Z989⟩,⟨Z1969,(R Z5962 u68 68),Z1969,Z1969⟩,⟨Z2995,(R (R Z7715 u92 92) u108 108),Z2995,Z2995⟩,(R Z4155 u78 78)⟩,⟨⟨(R Z1197 u88 88),Z5343,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3181 u64 64),Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26711 ok26711)
