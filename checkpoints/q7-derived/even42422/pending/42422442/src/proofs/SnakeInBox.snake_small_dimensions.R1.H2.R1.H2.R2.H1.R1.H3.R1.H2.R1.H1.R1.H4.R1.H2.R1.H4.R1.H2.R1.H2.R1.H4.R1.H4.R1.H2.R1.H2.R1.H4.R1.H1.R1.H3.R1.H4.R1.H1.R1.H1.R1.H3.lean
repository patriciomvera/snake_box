import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s17811 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8855446054063609479208) (lf 548869) (lf 548869)) (node (lf 4362575917) (lf 127550328799240) (lf 4362575917) (lf 4362575917)) (lf 9224444023324234301610) (lf 963859941058854942)) (node (node (lf 1237015) (lf 9371810776238875213870) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 1153052357497307172) (lf 57729259987013) (lf 57729259987013)) (lf 138554908639412) (lf 13690830883)) (node (node (lf 99517413499013) (lf 8265060179407863906358) (lf 99517413499013) (lf 99517413499013)) (lf 135804250415255) (lf 3547567) (lf 864776895999770652)) (node (node (lf 1581231) (lf 9298239989218691383372) (lf 1581231) (lf 1581231)) (lf 2089183) (lf 3490139) (lf 7527091324072197799966))) (node (node (node (lf 2483101701) (lf 8264952087519248678956) (lf 2483101701) (lf 2483101701)) (node (lf 16980091037) (lf 140748628738060) (lf 16980091037) (lf 16980091037)) (lf 139104396091565) (lf 1008898686447255592)) (node (node (lf 963870385950048390) (lf 123156980039726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729796874249) (lf 1153051260133146692) (lf 57729796874249) (lf 57729796874249)) (lf 1024123) (lf 17046683715)) (node (node (lf 8486322024707362447522) (lf 7896125303430559924288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 778333) (lf 3473693) (lf 10469670940)) (node (node (lf 16308936883) (lf 131955757547606) (lf 16308936883) (lf 16308936883)) (lf 1925349) (lf 3482023) (lf 8265060166213724373022))) (node (node (node (lf 4899282953) (lf 963864884029325356) (lf 4899282953) (lf 4899282953)) (node (lf 17114325175) (lf 140753326931982) (lf 17114325175) (lf 17114325175)) (lf 16175194343) (lf 1008901984982138926)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 42336231399437) (lf 9445872513899808129212) (lf 6641584557038233780252)) (node (node (lf 1400875) (lf 9371909865326282195008) (lf 1400875) (lf 1400875)) (lf 1728715) (lf 3457325) (lf 756691604454309918)) (node (node (lf 135801968320663) (lf 107756837699611) (lf 135801968320663) (lf 135801968320663)) (lf 16443613413) (lf 3383707) (lf 9371954882630858309662))) (node (node (node (lf 14161191059) (lf 7896017207143898185774) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 8560036937906308562980) (lf 1614019) (lf 1614019)) (lf 16175194345) (lf 918839888039215168)) (node (node (lf 15101075613) (lf 9298122882434240004148) (lf 15101075613) (lf 15101075613)) (lf 15973728458) (lf 141304358904033) (lf 95667980976156)) (node (node (lf 130303739125925) (lf 131954818023496) (lf 130303739125925) (lf 130303739125925)) (lf 16980386013) (lf 3227975) (lf 7527055295275178770462)) (node (node (lf 1007677) (lf 90165322481672) (lf 1007677) (lf 1007677)) (lf 16577781927) (lf 1008895937198424092) (lf 8264961092519480180776)))) (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (node (lf 4094074909) (lf 1062977062656868360) (lf 4094074909) (lf 4094074909)) (lf 68727060930637) (lf 10603487262)) (node (node (lf 5838921751) (lf 112161863598126) (lf 5838921751) (lf 5838921751)) (node (lf 44535120453641) (lf 1153051258119880742) (lf 44535120453641) (lf 44535120453641)) (lf 69826975031351) (lf 123151745450051)) (node (node (lf 8412526040113556504708) (lf 8265105215404137693238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1108007568553951382) (lf 3227913) (lf 9298023790048298139676)) (node (node (lf 16174653609) (lf 1080981565829988436) (lf 16174653609) (lf 16174653609)) (lf 12986944728738600517712) (lf 3408225) (lf 9297978755151535980574))) (node (node (node (lf 11074183301) (lf 9371756731943835041836) (lf 11074183301) (lf 11074183301)) (node (lf 4362592287) (lf 17180524556) (lf 4362592287) (lf 4362592287)) (lf 139104127393965) (lf 1144006675268616232)) (node (node (lf 188425) (lf 9372026949020989390894) (lf 188425) (lf 188425)) (node (lf 15570903236) (lf 1044953867785797702) (lf 15570903236) (lf 15570903236)) (lf 2089211) (lf 6420178592157042720796)) (node (node (lf 2751782949) (lf 9298077853035035983936) (lf 2751782949) (lf 2751782949)) (lf 778315) (lf 3408159) (lf 8855401011470265925660)) (node (node (lf 64324987297813) (lf 139652339056726) (lf 64324987297813) (lf 64324987297813)) (lf 1990887) (lf 3342711) (lf 1080950779504394270))) (node (node (node (lf 24740957888517) (lf 8855401020266358947884) (lf 24740957888517) (lf 24740957888517)) (node (lf 9371810785588483047582) (lf 747678907372978196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040943791) (lf 819754099167117364)) (node (node (lf 85837127663780156267462668) (lf 918833285667848244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 59928551661581) (lf 14093884496544365527102) (lf 9297915703657241051164)) (node (node (lf 11611234443) (lf 9371954901322555981888) (lf 11611234443) (lf 11611234443)) (lf 1810525) (lf 3359035) (lf 6420241643651337650206)) (node (node (lf 1107986125593821334) (lf 140751985139800) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16443547813) (lf 711654507528044572) (lf 138549069316126))) (node (node (node (lf 3557007381) (lf 9297969756748374245422) (lf 3557007381) (lf 3557007381)) (node (lf 46734412161093) (lf 1153029267752779812) (lf 46734412161093) (lf 46734412161093)) (lf 17248952553) (lf 1008911876090257472)) (node (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (lf 62128917192777) (lf 141304224555201) (lf 7527082315773431414812)) (node (node (lf 1062952877763674276) (lf 1008918473160163404) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510338135) (lf 3457357) (lf 8855220868584682405918)) (node (node (lf 1007679) (lf 1044926379994693640) (lf 1007679) (lf 1007679)) (lf 1080992019110461640) (lf 10940022812) (lf 8855301938875533361192)))) (node (node (node (node (lf 1138823) (lf 7895990184446622285868) (lf 1138823) (lf 1138823)) (node (lf 8389107741) (lf 81365202747404) (lf 8389107741) (lf 8389107741)) (lf 68726792233005) (lf 774711505823563816)) (node (node (lf 118208171532435) (lf 1135002771931168814) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933703852101) (lf 1044942872669372484) (lf 48933703852101) (lf 48933703852101)) (lf 135805995245751) (lf 139646433132611)) (node (node (lf 88859811120682653817520134) (lf 9298167919530025418806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510288983) (lf 3244301) (lf 7896125283639350624284)) (node (node (lf 1974441) (lf 15033172052) (lf 1974441) (lf 1974441)) (lf 1585320401323098192) (lf 3514795) (lf 8265006123018195828766))) (node (node (node (lf 1006706695) (lf 7896071249239915102252) (lf 1006706695) (lf 1006706695)) (node (lf 8523341879) (lf 140753326931980) (lf 8523341879) (lf 8523341879)) (lf 9298240007368015970476) (lf 94563637682220)) (node (node (lf 729097) (lf 100067638165556) (lf 729097) (lf 729097)) (node (lf 1679563) (lf 140753058463824) (lf 1679563) (lf 1679563)) (lf 14020088513050675216444) (lf 7526983236581629083676)) (node (node (lf 7046766631) (lf 1080969471202066496) (lf 7046766631) (lf 7046766631)) (lf 1810643) (lf 3522847) (lf 123155772080156)) (node (node (lf 1098981675319574692) (lf 139653010145376) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1990819) (lf 3375485) (lf 8265105202209998159902))) (node (node (node (lf 9887797112474035109892) (lf 8855446056262632734764) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 17248559295) (lf 1071938082557263892) (lf 17248559295) (lf 17248559295)) (lf 9372026984762366017710) (lf 1135006070465912884)) (node (node (lf 10551960982613777399822) (lf 963869282075836468) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 129756131049668) (lf 9445881521099734106334) (lf 7527046286976412385308)) (node (node (lf 15771984011) (lf 139650862661696) (lf 15771984011) (lf 15771984011)) (lf 6510321693) (lf 3408193) (lf 8264916051025648255006)) (node (node (lf 532535) (lf 129749619933192) (lf 532535) (lf 532535)) (lf 7449927719) (lf 810737553593761820) (lf 8264916056523206393896))) (node (node (node (lf 46732801187861) (lf 100067235512366) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 1044925280483409956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329300565) (lf 1135012667535679552)) (node (node (lf 1368227) (lf 9372080995515052818484) (lf 1368227) (lf 1368227)) (lf 14430134419) (lf 1157563658807279808) (lf 98966515908636)) (node (node (lf 11142328850567594852390) (lf 117661435084876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6376054815) (lf 3359063) (lf 7527082316872943042590)) (node (node (lf 1548467) (lf 107757508788232) (lf 1548467) (lf 1548467)) (lf 1080992018976014504) (lf 1144000075715338268) (lf 112161460944936)))) (node (node (node (node (lf 1335443) (lf 7084360466799689891884) (lf 1335443) (lf 1335443)) (node (lf 12685058205) (lf 972859988789870604) (lf 12685058205) (lf 12685058205)) (lf 139104127639725) (lf 864783498371137576)) (node (node (lf 118209782210711) (lf 117659421818926) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166948361) (lf 8560262135479863541828) (lf 48933166948361) (lf 48933166948361)) (lf 135805189939383) (lf 15033172035)) (node (node (lf 100617059360903) (lf 139650191573046) (lf 100617059360903) (lf 100617059360903)) (lf 123709622509769) (lf 3424537) (lf 9298077833243826683932)) (node (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (lf 843843) (lf 3244397) (lf 9371810767442782191646))) (node (node (node (lf 2617368583) (lf 7527172396562072010796) (lf 2617368583) (lf 2617368583)) (node (lf 12953575607) (lf 90165322481678) (lf 12953575607) (lf 12953575607)) (lf 62129856897071) (lf 11544059948)) (node (node (lf 1286299) (lf 864790090139303988) (lf 1286299) (lf 1286299)) (lf 1663115) (lf 141304224653501) (lf 8855148809891132719132)) (node (node (lf 57727112224777) (lf 8265105220901695832128) (lf 57727112224777) (lf 57727112224777)) (lf 1827027) (lf 3227943) (lf 138548935098396)) (node (node (lf 1098981675319459988) (lf 139654889193596) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15906709733) (lf 3473789) (lf 9371909846634584522782))) (node (node (node (lf 1215988393071165446) (lf 131952938975276) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 565315) (lf 972859988790345750) (lf 565315) (lf 565315)) (lf 1657386792662171728) (lf 12214362166)) (node (node (lf 1581215) (lf 1144013269855010868) (lf 1581215) (lf 1581215)) (lf 1818826) (lf 9408965512754617893054) (lf 7527055294175667142684)) (node (node (lf 11068532857727317475340) (lf 13422461000) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8389369933) (lf 3547567) (lf 9371720695450234617886)) (node (node (lf 532521) (lf 81369229328392) (lf 532521) (lf 532521)) (lf 16577798375) (lf 918820090991370268) (lf 95668786282536))) (node (node (node (lf 85771907383428) (lf 7896071250339426730030) (lf 85771907383428) (lf 85771907383428)) (node (lf 98531217821732469624815622) (lf 1153040262869221412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104664461493) (lf 13423370312)) (node (node (lf 29140078370853) (lf 9298023804341949300790) (lf 29140078370853) (lf 29140078370853)) (lf 102762974726248130400632852) (lf 3416479) (lf 8264961085922410414108)) (node (node (lf 11745468585) (lf 123158993305676) (lf 11745468585) (lf 11745468585)) (lf 17114603743) (lf 3539287) (lf 98966650126366)) (node (node (lf 1564827) (lf 5369282568) (lf 1564827) (lf 1564827)) (lf 15906726091) (lf 819744752982736926) (lf 1134999473396285480))))) (node (node (node (node (node (lf 548871) (lf 123156577386536) (lf 548871) (lf 548871)) (node (lf 4362575901) (lf 17180524552) (lf 4362575901) (lf 4362575901)) (lf 1941613) (lf 963857187447791646)) (node (node (lf 2080563219) (lf 109962840309806) (lf 2080563219) (lf 2080563219)) (node (lf 40136939708425) (lf 140748629082150) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 13690830915)) (node (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (lf 1108007568621101266) (lf 3383707) (lf 7896071240443822080028)) (node (node (lf 16174817455) (lf 138552156323916) (lf 16174817455) (lf 16174817455)) (lf 1826975) (lf 3539291) (lf 819741999237611550))) (node (node (node (lf 4630585349) (lf 8855247897879028072492) (lf 4630585349) (lf 4630585349)) (node (lf 1564735) (lf 972885277557686284) (lf 1564735) (lf 1564735)) (lf 132507057627309) (lf 1080956280485314600)) (node (node (lf 963870386419851398) (lf 9298167915131978907694) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 57730333745161) (lf 118753162035270) (lf 57730333745161) (lf 57730333745161)) (lf 1040507) (lf 1144052852273938499)) (node (node (lf 8486285992611741450374) (lf 8265060184905422045248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 761939) (lf 3490077) (lf 1134992876326518812)) (node (node (lf 12282388627) (lf 9298239994716249522262) (lf 12282388627) (lf 12282388627)) (lf 1990885) (lf 3178869) (lf 112160789856286))) (node (node (node (lf 9740205152082650513412) (lf 11543412780) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226783) (lf 6125057704176870785044) (lf 12819226783) (lf 12819226783)) (lf 17114734831) (lf 11677491246)) (node (node (lf 10478164980977407000588) (lf 9298023803242437673012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 59928820162629) (lf 9335178535360133824700) (lf 756690504942682140)) (node (node (lf 3154485291) (lf 8855446067257749012544) (lf 3154485291) (lf 3154485291)) (lf 2056395) (lf 3506477) (lf 8264898036627138740254)) (node (node (lf 855784546461073558) (lf 107757508788251) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906676933) (lf 3408255) (lf 131951999451166))) (node (node (node (lf 1220629) (lf 8264952088618760306734) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 8707610890496253411364) (lf 1663171) (lf 1663171)) (lf 17248952559) (lf 105558753960000)) (node (node (lf 1843393) (lf 9371909858729212428340) (lf 1843393) (lf 1843393)) (lf 53331750395977) (lf 141304358904001) (lf 9297942725255005323292)) (node (node (lf 12684992677) (lf 138551887888456) (lf 12684992677) (lf 12684992677)) (lf 16980353229) (lf 3293511) (lf 783713202218582046)) (node (node (lf 516147) (lf 1044925280483049480) (lf 516147) (lf 516147)) (lf 1908841) (lf 1008892084880957468) (lf 100066832859176)))) (node (node (node (node (lf 1138821) (lf 138549740404776) (lf 1138821) (lf 1138821)) (node (lf 8389107765) (lf 140753058463752) (lf 8389107765) (lf 8389107765)) (lf 68727060930605) (lf 10603749406)) (node (node (lf 47832447049751) (lf 9298077843139431333934) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745223) (lf 1153052357631524902) (lf 57730333745223) (lf 57730333745223)) (lf 13798700558169410289718) (lf 1335380)) (node (node (lf 1368103) (lf 8855401025763917086774) (lf 1368103) (lf 1368103)) (lf 1777753) (lf 3293449) (lf 9371810766343270563868)) (node (node (lf 1581229) (lf 14362001492) (lf 1581229) (lf 1581229)) (lf 1585320401457348696) (lf 3440993) (lf 9371765731446508404766))) (node (node (node (lf 13221666949) (lf 7896026213243641315372) (lf 13221666949) (lf 13221666949)) (node (lf 8523358271) (lf 1062968266563715084) (lf 8523358271) (lf 8523358271)) (lf 9298240007368016167116) (lf 783720904101576748)) (node (node (lf 729111) (lf 138550143057966) (lf 729111) (lf 729111)) (node (lf 15571026121) (lf 1044953867785797712) (lf 15571026121) (lf 15571026121)) (lf 2056435) (lf 6641539521041959993372)) (node (node (lf 22542605918217) (lf 9371864829330008408128) (lf 22542605918217) (lf 22542605918217)) (lf 680011) (lf 3440927) (lf 117658213859356)) (node (node (lf 134702322573461) (lf 131956428636256) (lf 134702322573461) (lf 134702322573461)) (lf 1892515) (lf 3449251) (lf 10603888670))) (node (node (node (lf 42333143932933) (lf 117659287601196) (lf 42333143932933) (lf 42333143932933)) (node (lf 1581121) (lf 8707610881700160389140) (lf 1581121) (lf 1581121)) (lf 17114718439) (lf 864790095440904244)) (node (node (lf 990895282651873428) (lf 8855355988668131672116) (lf 990895282651873428) (lf 990895282651873428)) (lf 100344827939109294114947140) (lf 115457101795695841518534718) (lf 6420241642551826022428)) (node (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (lf 6510321749) (lf 3506491) (lf 6641602572536254922782)) (node (node (lf 1107989974220062870) (lf 81365202731016) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15369543845) (lf 756694358065217564) (lf 139648580960286))) (node (node (node (lf 5704491029) (lf 7084369475098456277038) (lf 5704491029) (lf 5704491029)) (node (lf 97926681079912863791333380) (lf 90165322760228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577896691) (lf 1080969474624847936)) (node (node (lf 352291) (lf 9298239976024551850036) (lf 352291) (lf 352291)) (lf 1513262256791060552) (lf 1157564759124345024) (lf 810733700471226396)) (node (node (lf 1433647) (lf 13690896460) (lf 1433647) (lf 1433647)) (lf 8523620447) (lf 3244369) (lf 95668115193886)) (node (node (lf 417835) (lf 1062940778772611080) (lf 417835) (lf 417835)) (lf 1080992019110461608) (lf 10469531676) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 8264925065921484406828) (lf 1204359) (lf 1204359)) (node (lf 12953559221) (lf 129749619949580) (lf 12953559221) (lf 12953559221)) (lf 110016382146554406048989228) (lf 783718705078321192)) (node (node (lf 118209782145171) (lf 1144009971320127534) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729796874309) (lf 972885277557784644) (lf 57729796874309) (lf 57729796874309)) (lf 140204310323415) (lf 14362632278)) (node (node (lf 100617059377319) (lf 9371954895824997842998) (lf 100617059377319) (lf 100617059377319)) (lf 6510288981) (lf 3162383) (lf 8265060165114212745244)) (node (node (lf 1974465) (lf 1144037459110920276) (lf 1974465) (lf 1974465)) (lf 17248821465) (lf 3539297) (lf 8855301933377975222302))) (node (node (node (lf 2617319431) (lf 8265006130714777223212) (lf 2617319431) (lf 2617319431)) (node (lf 4228243487) (lf 738671705165299726) (lf 4228243487) (lf 4228243487)) (lf 9298240007367613317292) (lf 1008900885470511148)) (node (node (lf 1261056275651919880) (lf 9297978767246163886132) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15772262603) (lf 140753326932048) (lf 15772262603) (lf 15772262603)) (lf 14020088513050138345532) (lf 711654508668895260)) (node (node (lf 57727112241161) (lf 12885590080) (lf 57727112241161) (lf 57727112241161)) (lf 1810635) (lf 3195173) (lf 9298167905236374257692)) (node (node (lf 1098981675319574676) (lf 9372081019704308629600) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 8929278100447367282850) (lf 3391869) (lf 8855401012569777553438))) (node (node (node (lf 9887797121270128132100) (lf 123156845821996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1581245) (lf 1153040261795479572) (lf 1581245) (lf 1581245)) (lf 1974385) (lf 1144013269854871604)) (node (node (lf 999903581552459926) (lf 1080962874132299828) (lf 999903581552459926) (lf 999903581552459926)) (lf 129757137707210) (lf 9445881521099734106302) (lf 7895981168451274506268)) (node (node (lf 8633859947400709554314) (lf 9372081002112122585152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6241820749) (lf 3473729) (lf 8855211861385427648542)) (node (node (lf 450601) (lf 17179967496) (lf 450601) (lf 450601)) (lf 7986798663) (lf 819740898585133084) (lf 94569274638376))) (node (node (node (lf 99516339626131) (lf 9297978763947629002798) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026930679425286276) (lf 1071946878650286116) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68727329169461) (lf 1144019869408149568)) (node (node (lf 1400995) (lf 7896071254737473241142) (lf 1400995) (lf 1400995)) (lf 64327403610133) (lf 3162371) (lf 9371756723147742019612)) (node (node (lf 16040452263) (lf 9298122895628379537484) (lf 16040452263) (lf 16040452263)) (lf 8523603999) (lf 3408215) (lf 810734799982854174)) (node (node (lf 1548459) (lf 972885277557686280) (lf 1548459) (lf 1548459)) (lf 7449976939) (lf 756694358199435294) (lf 963862685006069800)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527082324569524437036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980091061) (lf 90165322481676) (lf 16980091061) (lf 16980091061)) (lf 130307900154029) (lf 900812295390167080)) (node (node (lf 118209782145159) (lf 9298122879135705120814) (lf 118209782145159) (lf 118209782145159)) (node (lf 57729259970569) (lf 8707836088069808390212) (lf 57729259970569) (lf 57729259970569)) (lf 1144050111280365782) (lf 1144037459110920227)) (node (node (lf 127005875364007) (lf 8265042170506912530496) (lf 127005875364007) (lf 127005875364007)) (lf 15034163414) (lf 3375389) (lf 9371864809538799108124)) (node (node (lf 3691405331) (lf 8855446079352376918102) (lf 3691405331) (lf 3691405331)) (lf 942147) (lf 3375473) (lf 109961766567966))) (node (node (node (lf 4765048839) (lf 109962706092076) (lf 4765048839) (lf 4765048839)) (node (lf 17114341567) (lf 140748494503950) (lf 17114341567) (lf 17114341567)) (lf 69826572574767) (lf 1144008874291871788)) (node (node (lf 1302683) (lf 7896071253637961613364) (lf 1302683) (lf 1302683)) (lf 1679437) (lf 9445872513900345131228) (lf 86871887822876)) (node (node (lf 7046766601) (lf 8855401031261475225664) (lf 7046766601) (lf 7046766601)) (lf 1827019) (lf 3309863) (lf 139648446742556)) (node (node (lf 1499191) (lf 4697841672) (lf 1499191) (lf 1499191)) (lf 16443580645) (lf 3506557) (lf 8855446048566051340318))) (node (node (node (lf 1215997189164187654) (lf 138550008840236) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 581699) (lf 140747555340310) (lf 581699) (lf 581699)) (lf 132507192107241) (lf 1135007169977540662)) (node (node (lf 1843359) (lf 8265105214304626065460) (lf 1843359) (lf 1843359)) (lf 1949898) (lf 141304359002353) (lf 783712102706954268)) (node (node (lf 11068532865973856059404) (lf 8855446071655795523656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6241755165) (lf 3195205) (lf 6641611579735509680158)) (node (node (lf 516157) (lf 1071938082556772360) (lf 516157) (lf 516157)) (lf 15638257831) (lf 89620667334684) (lf 7527082322370501181480))) (node (node (node (lf 98966516703378) (lf 8265006131814288850990) (lf 98966516703378) (lf 98966516703378)) (node (lf 1646665) (lf 8707908128071660404772) (lf 1646665) (lf 1646665)) (lf 138554908754148) (lf 112155823800387)) (node (node (lf 55528357437477) (lf 109963377180726) (lf 55528357437477) (lf 55528357437477)) (lf 1761367) (lf 3449251) (lf 100066027552796)) (node (node (lf 12953444525) (lf 9298167931624653324364) (lf 12953444525) (lf 12953444525)) (lf 1827031) (lf 3359067) (lf 9297969747952281223198)) (node (node (lf 1466539) (lf 118753161953288) (lf 1466539) (lf 1466539)) (lf 15906726059) (lf 819741998096760862) (lf 8265105207707556298792))))) (node (node (node (node (node (lf 548883) (lf 9298167911833444024360) (lf 548883) (lf 548883)) (node (lf 8389140541) (lf 1044953867785797640) (lf 8389140541) (lf 8389140541)) (lf 62129722712141) (lf 1008895937332641822)) (node (node (lf 3691241495) (lf 918829987132964910) (lf 3691241495) (lf 3691241495)) (node (lf 48933703852103) (lf 8707908129171172032550) (lf 48933703852103) (lf 48933703852103)) (lf 69826975260759) (lf 1144026466477916236)) (node (node (lf 8412490009117514285188) (lf 12214501430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 999917878962176150) (lf 3178761) (lf 8265006121918684200988)) (node (node (lf 1974447) (lf 139651667968076) (lf 1974447) (lf 1974447)) (lf 17114587295) (lf 3318163) (lf 8264961087021922041886))) (node (node (node (lf 1409392645) (lf 98967589650476) (lf 1409392645) (lf 1409392645)) (node (lf 4362592311) (lf 140750642249740) (lf 4362592311) (lf 4362592311)) (lf 139104127590605) (lf 11275624488)) (node (node (lf 1543675913) (lf 9371954891426951331886) (lf 1543675913) (lf 1543675913)) (node (lf 128107668906181) (lf 127550328799302) (lf 128107668906181) (lf 128107668906181)) (lf 1007723) (lf 6198817663272125448220)) (node (node (lf 8486322021408760414342) (lf 8855355995265201438784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 761931) (lf 3522845) (lf 1144000075715477532)) (node (node (lf 16308953267) (lf 9372026971011221946454) (lf 16308953267) (lf 16308953267)) (lf 1876131) (lf 3162487) (lf 9298077834343338311710))) (node (node (node (lf 1006739467) (lf 1135001672419541036) (lf 1006739467) (lf 1006739467)) (node (lf 17114325167) (lf 738671708118220820) (lf 17114325167) (lf 17114325167)) (lf 16175194287) (lf 1144009971319816227)) (node (node (lf 10478164998020038606868) (lf 9371810779537410097204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 44535388872717) (lf 2089087) (lf 8264898035527627112476)) (node (node (lf 7181033515) (lf 123158187999296) (lf 7181033515) (lf 7181033515)) (lf 1663131) (lf 3359023) (lf 92369580261406)) (node (node (lf 1107989974220161190) (lf 17180876870) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906676901) (lf 3473791) (lf 9298239963929923944478))) (node (node (node (lf 1946329107) (lf 8855247898978539700270) (lf 1946329107) (lf 1946329107)) (node (lf 1728707) (lf 1153012775078117412) (lf 1728707) (lf 1728707)) (lf 16175177961) (lf 963875879145439267)) (node (node (lf 123158188507292) (lf 123157382692916) (lf 123158188507292) (lf 123158188507292)) (lf 62127843418185) (lf 141304358772929) (lf 9371729701549977747484)) (node (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 14832738461) (lf 3342663) (lf 7895990176750040891422)) (node (node (lf 516139) (lf 1062939679260966920) (lf 516139) (lf 516139)) (lf 62129453998121) (lf 1080953531236483100) (lf 7896071247040891846696)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (node (lf 4094009373) (lf 140753326931976) (lf 4094009373) (lf 4094009373)) (lf 62129722466349) (lf 1134993975838007326)) (node (node (lf 84023517546408279781031942) (lf 963865983540953134) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933166964745) (lf 107757508804676) (lf 48933166964745) (lf 48933166964745)) (lf 140204310421719) (lf 688195)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (lf 53332287348821) (lf 3326217) (lf 109961632350236)) (node (node (lf 1974445) (lf 1135024762163740756) (lf 1974445) (lf 1974445)) (lf 1585320401457348688) (lf 3473761) (lf 864777995511398430))) (node (node (node (lf 13221798021) (lf 8264961094718503436332) (lf 13221798021) (lf 13221798021)) (node (lf 4228309039) (lf 140751984590860) (lf 4228309039) (lf 4228309039)) (lf 9298240007368016167084) (lf 864785697394393132)) (node (node (lf 172041) (lf 139649654702126) (lf 172041) (lf 172041)) (node (lf 127557845983428) (lf 1062968266563715152) (lf 127557845983428) (lf 127557845983428)) (lf 2056427) (lf 6715326497336932417564)) (node (node (lf 57727112241189) (lf 963875879145603136) (lf 57727112241189) (lf 57727112241189)) (lf 104576584825608356753915930) (lf 3473695) (lf 9298122869240100470812)) (node (node (lf 134702322458773) (lf 9298240000213807661152) (lf 134702322458773) (lf 134702322458773)) (lf 1990891) (lf 3187075) (lf 1134993975838146590))) (node (node (node (lf 42334217674757) (lf 9298122878036193493036) (lf 42334217674757) (lf 42334217674757)) (node (lf 175926223028284) (lf 8781397857995132813332) (lf 175926223028284) (lf 175926223028284)) (lf 16040911023) (lf 98966985932852)) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947084) (lf 141304358953199) (lf 6641602571436743295004)) (node (node (lf 11745452171) (lf 9372026958916594040896) (lf 11745452171) (lf 11745452171)) (lf 6510321741) (lf 3350935) (lf 7084324430306089467934)) (node (node (lf 9076653868811560468630) (lf 107756703023112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274567) (lf 774708756574732316) (lf 9372080983420424912926))) (node (node (node (lf 5704687637) (lf 7896026214343152943150) (lf 5704687637) (lf 5704687637)) (node (lf 1026932878649893058) (lf 140748494782500) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9224480056519836713138) (lf 12885450816)) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (lf 5839167571) (lf 9482770506746634698944) (lf 7896017197248293535772)) (node (node (lf 61026049777679) (lf 1135019264605585484) (lf 61026049777679) (lf 61026049777679)) (lf 6510338079) (lf 3391829) (lf 9371729702649489375262)) (node (node (lf 94905178124558540946620442) (lf 140748628738056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8855486620552901755048) (lf 1134992876326379548) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 95669054717996) (lf 1335431) (lf 1335431)) (node (lf 16980123837) (lf 747678904554258444) (lf 16980123837) (lf 16980123837)) (lf 139104396091627) (lf 810740302842593320)) (node (node (lf 100615985488007) (lf 8265105211006091182126) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535120437257) (lf 1044942872669454404) (lf 44535120437257) (lf 44535120437257)) (lf 140204310323383) (lf 14362001475)) (node (node (lf 100616656707719) (lf 131953610063926) (lf 100616656707719) (lf 100616656707719)) (lf 5973385289) (lf 3244303) (lf 8855355975473992138780)) (node (node (lf 1080969475363537064) (lf 16107044948) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 1153045214564942040) (lf 3309923) (lf 105563719991326))) (node (node (node (lf 4764803079) (lf 105564659515436) (lf 4764803079) (lf 4764803079)) (node (lf 8523341871) (lf 1062930883167813646) (lf 8523341871) (lf 8523341871)) (lf 1957999) (lf 1008913530458210348)) (node (node (lf 237595) (lf 9371765743541136310324) (lf 237595) (lf 237595)) (node (lf 13758980235) (lf 1153049062452035672) (lf 13758980235) (lf 13758980235)) (lf 114852565098911132447113276) (lf 7895918118056491204636)) (node (node (lf 2751766537) (lf 1135012667535818816) (lf 2751766537) (lf 2751766537)) (lf 2056413) (lf 3227941) (lf 9371954881531346681884)) (node (node (lf 1098977826827436180) (lf 138554572243056) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7315693605) (lf 3416479) (lf 117658348077086))) (node (node (node (lf 25840603750411) (lf 9298167914032467279916) (lf 25840603750411) (lf 25840603750411)) (node (lf 17248559293) (lf 8781713109969049321492) (lf 17248559293) (lf 17248559293)) (lf 62129856946257) (lf 864791194952532022)) (node (node (lf 1302685) (lf 12080283700) (lf 1302685) (lf 1302685)) (lf 129757137707204) (lf 9445881521099733975230) (lf 94568469331996)) (node (node (lf 59926403915789) (lf 8265060189303468556360) (lf 59926403915789) (lf 59926403915789)) (lf 8389369941) (lf 3506497) (lf 94568603549726)) (node (node (lf 532533) (lf 17179983880) (lf 532533) (lf 532533)) (lf 6912794663) (lf 864780749122306076) (lf 7895990182247599030312))) (node (node (node (lf 99516339626117) (lf 7527136368864564609070) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026932878448541828) (lf 1107975676206120996) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13724904574675183108148) (lf 1144019866924638272)) (node (node (lf 1466531) (lf 8265006136212335362102) (lf 1466531) (lf 1466531)) (lf 102762974726248130400632900) (lf 3227907) (lf 7527091322972686172188)) (node (node (lf 16040583343) (lf 9371909871923351961676) (lf 16040583343) (lf 16040583343)) (lf 15101321431) (lf 3424599) (lf 7896017198347805163550)) (node (node (lf 1564851) (lf 1044942872669356040) (lf 1564851) (lf 1564851)) (lf 109412288176133265261412394) (lf 783715955963707422) (lf 1008898681950863400)))) (node (node (node (node (lf 1089541) (lf 810742496564248620) (lf 1089541) (lf 1089541)) (node (lf 12684992669) (lf 140748494503948) (lf 12684992669) (lf 12684992669)) (lf 139104396091621) (lf 918826693899681832)) (node (node (lf 963857191810515078) (lf 9371909855430677545006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57730333810761) (lf 1153040265016705092) (lf 57730333810761) (lf 57730333810761)) (lf 1144050111280365750) (lf 16912769148)) (node (node (lf 127005875298439) (lf 109964048269376) (lf 127005875298439) (lf 127005875298439)) (lf 14564376776) (lf 3391773) (lf 963856087936303132)) (node (node (lf 7717969971) (lf 123159664394326) (lf 7717969971) (lf 7717969971)) (lf 106994141370981130044981282) (lf 3408241) (lf 918821191039942686))) (node (node (node (lf 11208417415) (lf 8265060173910305767468) (lf 11208417415) (lf 11208417415)) (node (lf 12819292335) (lf 17180524558) (lf 12819292335) (lf 12819292335)) (lf 69826438324271) (lf 864786796906020910)) (node (node (lf 1269907) (lf 8265006135112823734324) (lf 1269907) (lf 1269907)) (lf 44535388921925) (lf 9445872513900345131196) (lf 9297870667660967264284)) (node (node (lf 11342766245) (lf 117660629778496) (lf 11342766245) (lf 11342766245)) (lf 2056415) (lf 3375405) (lf 6420223629252828135454)) (node (node (lf 3691307031) (lf 127553751547912) (lf 3691307031) (lf 3691307031)) (lf 15638241477) (lf 3539325) (lf 123155906297886))) (node (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 1153040261929697302) (lf 614467) (lf 614467)) (lf 16175194349) (lf 1144014371850010678)) (node (node (lf 1581213) (lf 8855401024664405458996) (lf 1581213) (lf 1581213)) (lf 15973728458) (lf 141304359002337) (lf 7895990175650529263644)) (node (node (lf 11068532865973856010252) (lf 123158724870216) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8389369885) (lf 3227973) (lf 6715398556030482104350)) (node (node (lf 499755) (lf 972859988789870600) (lf 499755) (lf 499755)) (lf 16577847527) (lf 85767544659996) (lf 810740297540993064))) (node (node (node (lf 98966046916740) (lf 105564793733166) (lf 98966046916740) (lf 98966046916740)) (node (lf 44535120453701) (lf 1153049058962374692) (lf 44535120453701) (lf 44535120453701)) (lf 138554908754100) (lf 1008918477656555596)) (node (node (lf 88255274378863047984037892) (lf 918834385179476022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103366625961301253300994070) (lf 3482023) (lf 9371765730346996776988)) (node (node (lf 1433773) (lf 9371954907919625748556) (lf 1433773) (lf 1433773)) (lf 17114587351) (lf 3391835) (lf 9371756724247253647390)) (node (node (lf 9224227824150015983770) (lf 127550328717320) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040943819) (lf 864777994370547742) (lf 117659019165736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371954888128416448552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094074925) (lf 140751984590856) (lf 4094074925) (lf 4094074925)) (lf 62129722662957) (lf 1008893184392585246)) (node (node (lf 5838725143) (lf 8265060175009817395246) (lf 5838725143) (lf 5838725143)) (node (lf 57729796874311) (lf 1153049059096592422) (lf 57729796874311) (lf 57729796874311)) (lf 69826975162455) (lf 117653516222531)) (node (node (lf 8412526037914533249156) (lf 1144014369366638646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9076798002144061571222) (lf 3211529) (lf 105563585773596)) (node (node (lf 1417385) (lf 1008923970718318676) (lf 1417385) (lf 1417385)) (lf 1843297) (lf 3375457) (lf 100066161770526))) (node (node (node (lf 2483134469) (lf 9297969755648862617644) (lf 2483134469) (lf 2483134469)) (node (lf 4362592303) (lf 118753162035212) (lf 4362592303) (lf 4362592303)) (lf 139104127590573) (lf 1134999476013858856)) (node (node (lf 188437) (lf 131953073193006) (lf 188437) (lf 188437)) (node (lf 14497161412) (lf 17180524614) (lf 14497161412) (lf 14497161412)) (lf 2072827) (lf 6346391615862070296604)) (node (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (lf 778323) (lf 3359007) (lf 8265105201110486532124)) (node (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 3252619) (lf 9371864810638310735902))) (node (node (node (lf 111062084173963) (lf 1144008871808499756) (lf 111062084173963) (lf 111062084173963)) (node (lf 17114325151) (lf 8781388850795878055956) (lf 17114325151) (lf 17114325151)) (lf 17114718443) (lf 1144009973803499566)) (node (node (lf 10478164998020038606860) (lf 109963242962996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 59928820162573) (lf 14093884496544902398014) (lf 92369446043676)) (node (node (lf 11745468587) (lf 9298167925027583557696) (lf 11745468587) (lf 11745468587)) (lf 9224371956932425629850) (lf 3457327) (lf 9297915704756752678942)) (node (node (lf 1107989974220161174) (lf 140751984590875) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443547845) (lf 3506559) (lf 9372026940224896368670))) (node (node (node (lf 29139004465171) (lf 98967723868206) (lf 29139004465171) (lf 29139004465171)) (node (lf 1613893) (lf 882795692287361060) (lf 1613893) (lf 1613893)) (lf 17248952557) (lf 1008911880586788928)) (node (node (lf 303139) (lf 9371954894725486215220) (lf 303139) (lf 303139)) (lf 62128917192781) (lf 141304224686273) (lf 7084360458003596869660)) (node (node (lf 130304812884133) (lf 963882476215369804) (lf 130304812884133) (lf 130304812884133)) (lf 16980353181) (lf 3391821) (lf 8264925058224903012382)) (node (node (lf 516123) (lf 140748494503944) (lf 516123) (lf 516123)) (lf 132506789404873) (lf 1080949679992627228) (lf 8265006128515753967656)))) (node (node (node (node (lf 1335429) (lf 6715398563727063498796) (lf 1335429) (lf 1335429)) (node (lf 8389107757) (lf 140753461166088) (lf 8389107757) (lf 8389107757)) (lf 68726792429613) (lf 1144003926154002462)) (node (node (lf 100615985488019) (lf 11677630510) (lf 100615985488019) (lf 100615985488019)) (node (lf 57729259986953) (lf 972885277557702724) (lf 57729259986953) (lf 57729259986953)) (lf 140204310421687) (lf 138546787287107)) (node (node (lf 88859811084653856798556166) (lf 123157516910646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5973401685) (lf 3178765) (lf 918820091528314908)) (node (node (lf 1581225) (lf 1144031961552699476) (lf 1581225) (lf 1581225)) (lf 1585320401457315920) (lf 3490145) (lf 7896071241543333707806))) (node (node (node (lf 1105927) (lf 100067101294636) (lf 1105927) (lf 1105927)) (node (lf 4228309023) (lf 1071986461069115404) (lf 4228309023) (lf 4228309023)) (lf 8855504637150434525356) (lf 918828892922937388)) (node (node (lf 729109) (lf 9372080992216517935150) (lf 729109) (lf 729109)) (node (lf 7181279307) (lf 140751984590928) (lf 7181279307) (lf 7181279307)) (lf 2072701) (lf 7084261378811794538524)) (node (node (lf 2751782921) (lf 1008911876090396736) (lf 2751782921) (lf 2751782921)) (lf 1827037) (lf 3490079) (lf 9371909845535072895004)) (node (node (lf 846776247694688404) (lf 138553498501216) (lf 846776247694688404) (lf 846776247694688404)) (lf 1925283) (lf 3219847) (lf 1144001175227105310))) (node (node (node (lf 42334217805837) (lf 9371909854331165917228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581247) (lf 8781532965983954173972) (lf 1581247) (lf 1581247)) (lf 17114718383) (lf 12080930868)) (node (node (lf 10551960982613777399830) (lf 9298077846437966217268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 120960038027460) (lf 141304358887615) (lf 7084324429206577840156)) (node (node (lf 15772016811) (lf 138551351017536) (lf 15772016811) (lf 15772016811)) (lf 8389402717) (lf 3375425) (lf 7527046288075924013086)) (node (node (lf 450613) (lf 5368807432) (lf 450613) (lf 450613)) (lf 7449927751) (lf 783715955829489692) (lf 7895981175048344272936))) (node (node (node (lf 29139004465157) (lf 8855256906177794457646) (lf 29139004465157) (lf 29139004465157)) (node (lf 918844288368394372) (lf 972867685371740196) (lf 918844288368394372) (lf 918844288368394372)) (lf 2007157) (lf 1135012670153392192)) (node (node (lf 1351843) (lf 139650057355316) (lf 1351843) (lf 1351843)) (lf 16309215443) (lf 1157564758318907584) (lf 8855247889082935050268)) (node (node (lf 11142112669538808283150) (lf 8265105227498765598796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 8523604055) (lf 3424597) (lf 7084360459103108497438)) (node (node (lf 1564861) (lf 107756837699592) (lf 1564861) (lf 1564861)) (lf 1080992019110232232) (lf 1144003926019784732) (lf 8265060171711282511912)))) (node (node (node (node (lf 1204363) (lf 9371729710346070769708) (lf 1204363) (lf 1204363)) (node (lf 12685058221) (lf 1071938082556772364) (lf 12685058221) (lf 12685058221)) (lf 139104127639757) (lf 819747502097350696)) (node (node (lf 118208171532423) (lf 8855401021365870575662) (lf 118208171532423) (lf 118208171532423)) (node (lf 57730333745221) (lf 140750642348100) (lf 57730333745221) (lf 57730333745221)) (lf 140204310192311) (lf 1135024762163740739)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 6510288969) (lf 3326231) (lf 112160655638556)) (node (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (lf 827459) (lf 3359083) (lf 9298023791147809767454))) (node (node (node (lf 1543626759) (lf 9371810775139363586092) (lf 1543626759) (lf 1543626759)) (node (lf 8523341855) (lf 972859988789870606) (lf 8523341855) (lf 8523341855)) (lf 62129856929839) (lf 1080958479508570156)) (node (node (lf 253979) (lf 7527136372163099492404) (lf 253979) (lf 253979)) (node (lf 1925323) (lf 1153055659521900632) (lf 1925323) (lf 1925323)) (lf 141304224719085) (lf 8264852999531353325596)) (node (node (lf 7046766629) (lf 1144019866924777536) (lf 7046766629) (lf 7046766629)) (lf 1810587) (lf 3162407) (lf 131951865233436)) (node (node (lf 9002857884217955877012) (lf 139654083887216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6778560549) (lf 3441021) (lf 9298122870339612098590))) (node (node (node (lf 25840603750407) (lf 9371954890327439704108) (lf 25840603750407) (lf 25840603750407)) (node (lf 2105537) (lf 738672807629848598) (lf 2105537) (lf 2105537)) (lf 1657386792662171752) (lf 12215148598)) (node (node (lf 15100797085) (lf 1135006070466052148) (lf 15100797085) (lf 15100797085)) (lf 15973728458) (lf 9445881521099197104318) (lf 6641611578635998052380)) (node (node (lf 11068532865973856059428) (lf 112163608428616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 6241820701) (lf 3522881) (lf 9297933719155262193694)) (node (node (lf 434217) (lf 882786895388639240) (lf 434217) (lf 434217)) (lf 16040927463) (lf 864776894858919964) (lf 8264925063722461151272))) (node (node (node (lf 810733704834072708) (lf 864786791604420654) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12027736542807803314182) (lf 140748494864420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104664576181) (lf 13422362691)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 102762089264516544363790356) (lf 3293443) (lf 7896026204447548293148)) (node (node (lf 1071961176664260774) (lf 8855446073854818779212) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1843423) (lf 3490135) (lf 8855247890182446678046)) (node (node (lf 1564843) (lf 140750642249736) (lf 1564843) (lf 1564843)) (lf 16040960235) (lf 810734798842003486) (lf 11274977320)))) (node (node (node (node (lf 872488965) (lf 7896017206044386557996) (lf 872488965) (lf 872488965)) (node (lf 16980091053) (lf 1062940778772611084) (lf 16980091053) (lf 16980091053)) (lf 139104396091597) (lf 963862690173468712)) (node (node (lf 963870386419851410) (lf 8855446057362144362542) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 48933703852041) (lf 1153049061109858372) (lf 48933703852041) (lf 48933703852041)) (lf 1112522164304265398) (lf 16912449603)) (node (node (lf 6715398561535624495238) (lf 918839882737614912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15034163400) (lf 3440925) (lf 1080949679992766492)) (node (node (lf 12282405043) (lf 9371954913417183887446) (lf 12282405043) (lf 12282405043)) (lf 1892581) (lf 3457393) (lf 7896125284738862252062))) (node (node (node (lf 11141300359) (lf 112161729380396) (lf 11141300359) (lf 11141300359)) (node (lf 12819292319) (lf 140751984590862) (lf 12819292319) (lf 12819292319)) (lf 140203907735787) (lf 918829992434565166)) (node (node (lf 1269899) (lf 8855301945472603127860) (lf 1269899) (lf 1269899)) (lf 44535388921869) (lf 9445872513900345000124) (lf 9371657643955939688476)) (node (node (lf 15637749927) (lf 9298122889031309770816) (lf 15637749927) (lf 15637749927)) (lf 1826971) (lf 3391789) (lf 6715371534432717832222)) (node (node (lf 7986405415) (lf 17181138952) (lf 7986405415) (lf 7986405415)) (lf 15638241445) (lf 3359103) (lf 9298167906335885885470))) (node (node (node (lf 10134659219) (lf 7527082325669036064814) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 747687703466000420) (lf 680003) (lf 680003)) (lf 141303419363561) (lf 1144014369366499382)) (node (node (lf 1843357) (lf 117659824472116) (lf 1843357) (lf 1843357)) (lf 1949918) (lf 141304359002305) (lf 8264925057125391384604)) (node (node (lf 11611234469) (lf 9298167929425630068808) (lf 11611234469) (lf 11611234469)) (lf 15101305037) (lf 3162439) (lf 7084333437505344225310)) (node (node (lf 499739) (lf 747687700647411720) (lf 499739) (lf 499739)) (lf 16040911015) (lf 963856087936163868) (lf 98967321215016))) (node (node (node (lf 98966516703364) (lf 9298023799943902789678) (lf 98966516703364) (lf 98966516703364)) (node (lf 48933166964805) (lf 1153051257985663012) (lf 48933166964805) (lf 48933166964805)) (lf 134706416615604) (lf 1080976071694614604)) (node (node (lf 99517413531813) (lf 7896125297933001785398) (lf 99517413531813) (lf 99517413531813)) (lf 103367511432038939215151126) (lf 3514795) (lf 7527136358968959959068)) (node (node (lf 1433769) (lf 131955086458956) (lf 1433769) (lf 1433769)) (lf 14967038111) (lf 3440987) (lf 7084369466302363254814)) (node (node (lf 4362575925) (lf 118753162035208) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 86867056287774) (lf 9298122875837170237480))))))
set_option maxRecDepth 524288 in
private def p17811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0416c453980b614e40744585865e16122c7c37708f9161619982d885e70d441794583894216722c0c02d164915fe1078ad288c70984562417588c605d2260c4a1161912d62608b06818b02d406240d1816e0342087c4a10969031e05a80c6819302d406440c3816a030a067c0b7019d03a6074810e8997128c26544c78946131a2acc4a115a112c625084b08967128425944c989461322298c5590a6114962ac852489ef164427b454d8b22163a286c54d0a1904fe2c2813e8ac716142b145698b4215a227ac5b509e9159e2da856687eb17041fa457b8b8215ea2b5c5a70ad513ce2d684f287eb165c1fa439d8b2a0e72196c583065915f62bf832c8af715ec19644f78b020cb227ac57d0659001e27a800689e713cc003413f89ee001a01dc03b027d039e1da80e694bf00ec58f4a57894e2bfa522c26115f928e62548b0488db12ac236415381e6054a268c4a909a1135625484d489af12a426b412381e2048a090c0f10241032e05c80ca821303bc084410781de041a082c0ef0209047e078811e84df0984137427584c209d2200c4ad080112fe25384be897b129c25e44bb894e12ea069c0bb01a5130e25384c294370844563427184c209c2136c26104d9070601e81c08a270e0428949e184822c422d7c4a9162514ce13085328b4b07ec0fb81c48b4712e4276454b86660b72291c23d159d07b629181ed0b22152a02fc05f162a006c1b282b505a515b615882d28acb0dec23e42d787ee0b5a0e0c0f103822baa0e5c3410611007600e89e10276278400e81cb051e29aa2b0c2f50a93162429dc5b50ad9145e0308346879b086c0fe41cb94d6278401a83cd0a9a14340e543cd8aca00741e684ce8a27113c57b450b86d62bea16fc2b1068d0b6e16d833b05bd06ee2d68512803b29ac00e81bb14de0a344f041bb803a09ec53b41258b8215240f6401d824a00745384111842e06da06bc3770729007653589e1003a2cd2017c54d0a2d0076017800914ae00f452f80ad148a0f5409780e9003a010c088850b14ea1614180853b027e2c5418d81bb01ae027a29bc21b035d049609289e084e70984139451587b20faa181c34106760c0a13bc2b105b906fe59c8562822300cc0df81110a6e16b428285af00850496538827702490f3e24585a30b5a169213bca6b006a096c093812f14be03c41ed812315ea05ac5398a39079e09dc2b085a70a2a016c0228a1a8b5f007459a455f8a3a14a22adc14f03f90f4e2d7855a824b29ac59a812514e104fe07483d50221049600e812514ea0f4c2af412594ce297c52b83db01e2070409f812494cf00d400e8b3b0085007600e802314ce09841de82a504e52cee286854d0aca2c7a57ac17315e929de53b8393063d295e0548a569673161429d4b2787ba13345938b37875a11420e5c1cb00852cd60588a6e958b11ac1e383b283eb098456241cb8042007c50d41c9839207d40e545398a7207c62d385148373002404e41b5837207c40da4b3386f60c0a572c24515c9028e05188c3041e2062051c20503fe0804413409f8146004c04f4b3184520db4584448183b2230223ec2b105b110ce24083a308f910c621983a108612cbe0ad8b2d8b7215062d08540965708f40e14b2980be027207ec3c30b3d039e073802702aa03f2593c3dd099a1272592c261079609d2591c0f30292006a590c4cd08a1157e01a855e963f0f54267c25b04ed05d60ba84cf08a109e612d803b04f12c760cf81fc8aaf155c28245af8b5e141a2afc25b04ee010c2af85ad0a0916ae17a85b70adf16ac2b745b387ae0faa27cc5b309f216241c5426b84b209aa58dc5ad0abd2c6607380fc962f144429a4b1580be01e2589c385048e135a584cb0907152c46254837d092e1352587c0b7045e02140674aef844e2bba586c20f082212ca585c38d161309342c785910aa91306254823b06f2139426a83dd042a0d8426083f700fd2c1e1bc8b068b3b0d64204859c960f12a42728b058476135a581c2ff160313ec29542f3816a0e2c17980c495ff0d8c260407f894e12fc260846b07820eca03dc07b001a01fa57ec02b04dd2bee1c684c915f32aec2c345198b56146257bc24509b12bd607883db027e048a579c1a503f92bc60cf81c495df08141264aed805601f226cc4a909b114ce1e5802d04e102fe2d78532808f02fc0234ae985620b3a293cae90a4d140e29385030b0e0e32575c3e102492ba62e0858695cf15dc1c64ae589520e0422784d68a23169c2884ae389be260a2ccc5a70b312b8625384c08ae317042b84adf8a3a162229fc5b50a7d15de56085888aeb16442bb44fb89f615d2269c4a909a5167e1fb842c87e3167c22c43ef87de0e7c1f845bf89fe16ea2cfc5bf0b82166a27ec4fd0b3d2b461068ad095bb2aec2d84adb839a07ec0bb4ad981e603d40fe4ac789422b1a56bc5510a3b16d428e426584c609941a34ad585da0bfa569c40b02b52b461ae840b09652b3e0cf8acd828e085c0fe4acb816a0d740624ac995821542563c35d09612b161e382728aaf16b429b45018a02155a561c5c50a8f16842a345458b8215122cec45909661674560c5b50b652afe2e08526957b171c297c5910a5d2aee2e085be957309342df85c10a9d13fe27f8522872302d41a8820301890e3e05b836d0452033a190c39106420e3a16bc2b705ad) (ReplayFast.packedGroup 6 0x2fce0d881fd01ee05040ab4bd186e20c3c5e8402983620f140144bf1971607f25f7c363083e130a5f6cb9302b52fae1e2859e97d308ac1264ac9959209325f3c4970a1d2f9626f8bd516492f8e27f85c693d308cc11a87c089c708ec27149df93be04dc4f441ed828607b2271c4e317452f86290854102b12c0e1b88b0297ab111c5ea4bdd86ae2f725efc35704062f7603580c4978703dc5e14bab975625125edc06b16352f661ef845097af0e0426b84d5088e123a5eac44b08ed2e7e2418081173d2f4e1088aca97a30bb45814bcf889e05da5cec23706e62e7459d4bcd850227e25e5c19f03852e361088b8c96bb08441ae8b5c97932aec568445f88be0b6a096c12d13d92f1e03c81ae978b10d416d44d387d616cc1ec84d29787018c0d7408b86e208dc568808b17392f062dd84ff16ed2cde4f6813514c902a652e80a9140d12761ee8b370939132e24184ca977f099c17b4bbd86de1672566c24315992b561878ad4975b0dec120849717592eee57e82da97730dcc5874bb786b20b1c2594bb586ca15b25d9c339060904b64f3812d14152e365658a1b00c62e323f0c1d903a21f825d8c20509612ebe24b84d8975b110c26c4bab83b2200a5d4c43504ed2e9e10b8af5035d0996132807e974b120c2894ba388862e525d0c41f14ad2e7e2638b9d957a033a567c4c7159e033a582c32f1609051e2278146829712b40a581fc973710d416a4b998816050c0ab4b978f0a2b2a5cac38109ad296e1ae8211172a03120deca83037a296a03ac07501952e562df8a1a972715042904123807a048a5c8c30f132111ee23d81b2970f01cc03a801a92130744487478595ae093231ac1fb03e606c2236c909010e1e120d0c1a108d900a60d881b3005204122a9c4fd0aa518ce319863507651c4e205883c83830d641ae8712828f09145c3814716ea05e40e08176971f0d940654b8d88de06da247c495091d2e2e15982b502a5053e56c814f03f92e260d081fc87470e8c1cf849e8b332bd40db45358b3214d25c3c385048e1362247c48f07652e1611f81fc966b102459a4b0d886a05c257ac1fb02d1142e1bd82dc83eb0d940fa43d18946142a192c03907a10af619282bc81d300e4074459d846a2c32267c2b10b3900d601a84ce8653082419444a5842e2bd20dfc027037d0fd625283f4970708345ab44c786e6131a568c23115a12e061bb827696bf08445af4b7f86be15b22bac3550ae92dd61c18b7496fb0f1c57343cb805a0f2a5a1c36716852dee1a682e707192d5e1ad8b568b7b16f45bcc50115dd131e11b84c695d708441ae851d158203145758a1a96ef0d54035821101892cae0898b2a95a30dbc5684b758486034a5b9c36b071516762ce82ce96e313c45724b6f810a0e3a5b6c36906a20e2a02dc09900b52dae1af839496072c0c0674b6986e2021c0674b6785620d8c21482d296cb0e2c57c84c696c70e1412384d496c3110c2d74b5f86ba031a5aec0c70a4a16f425945038852295a068c50301a1165e123859695cf00ac13a451195ce12ca284c3db07d5014602885110a1114e6095804287a305b41e8853896b70dcc0684b5986ba08442594b17858215ea029cb1700a50426014810884d709ac1e98042969b0db45a64b57809e031a1fec4ad07fa0d1a5aac35106512d4e0488097003506b61b584a3016a0d4427a4109835a042220ec41d082a0eca23bc47708f20eca5a8c36906d625021d4c3a9073e11fa5a7cadf071907d606581f505a10c1e1a0833b060d2d36068815d8a4e0e2a0acc15d03ba05625a5cabb167610d41704b4986f6072c1704b4786d60db43cc4b45952a28041418aa4953f0a541498a0a93ef2a5c4fb82a1153d2d0e11084be96370bb418782f886570d9c58d41098792042215ec32b057a0bda1f0c3e102412d060a1840d009e056a59fc143021a05c2589cb130b6d2cf621d8b3b846e0dcc2644b398572011a575c06315d52cde1d48b36966b0d642594b25870228e20b7c10d02dd150e0a185b10b7215142a084fd02e2055c09684568193150c27f80c8963f050c0ad4b1b84422b82260c35909812c4e2b782f8962308ac2634575841611cc25842ff8aea0bfa57dc361043e0de426e824115c2135426b841915f52c3621d84c8960f067c0d94b0586760b4a139c3c304e52bfe56484b295fb0f7c0904afb87ba01fa57bcabb09912bd607f81b095d711bc0d943f188760fc256dc42115c10fc61f884c895a72cb40ab432980d20312166c32905992b4624484c68aeb15d42e34acf8102120c0e343cd88fe11ec0cf83cc958f2b1c0fe410780520f240d68106958f0ffc0a94ac5875a0e8423f4031803e00c40214557803e010a0fac02b03e903a61e8801f01d1133e14184ce837f0edc0df450f833e071a074c16d0086155c07444f389e6143c0294a778ade15f253ac19f047a071a539c3bf02090f2e1e5810485ab0dec13b42d185a20ccc16a4a71819a0392537c38b09ea1622535c19f035d299e1f08122829f053c1d94a5f867e0d1416c45c18706034a2dac311134116b61c380e48a2b0eec28a45a7848207f22d0c58501ad15ae28e839083e32c6c52f405b870608fc069400780b607c4003455d8ad615722cec3c30ad9165e1c280d28b2b0ad40234591847a2b6a0dfc2c504d500ee0df803a87d30ee41f443398672)) (q (ReplayFast.packedGroup 6 0x2ab451582c515353296497830f1271328e0cf8ace994308ac1b58c8b869e322a2b5c56b0b110e161c28a38993f08e42874c9d86d61672630c23518c1326e042822e9473137c51c4c99841a2f7264bc23716d104e6096812b02722a1a64ac13b026e279a27cc4f9096527be14389ee99270d54176806d16250af6176806b057a15ea648caa316a92b1e5638b3a96af08a45fb4a9f89be140a33cc23715ed098e54f89f684c3098c1bb837b06360982137c20d16ad098613082a704de19e2647c363085932361028b34991708145844c8986462c0a643c35104062cda4bbc9770aa132161a78c83840a2cc2147c28f13e1320612580e498ff0c44043815c985330a42c44adf95be2f7263ecadf16a931761198c5c98f70e0422882da95b7087c56d4c7980fa032a63bc221019531d61098b0698e72a5c1648a2898d7067c11c81c295472b7c1904a8f846a2bda4ffc22b16c927ce1b0837909ba0e52141cb4b0a9d09fe2a482f684df09fc130826f13e627ec13e89fe84df09841378289052a2a3a137c26115260a0c551422f86da08bc137427f98d6098413f4bcd85362f325e0cbc116b127be15089ee84ff09fc4f7828513e109fe148827f13f131ae14c8c6a8b7f16fc5e94a9995322e0a638c5890a3a2dda637c19f15d5098e13182d8976f147c2b782f696bf084428e8ac1176e2d7a2dfc5bf16b131b6237806314b531ae130829f051a2a321d3c39f074e10ba361c06d00d21b0a3eec7dd00d61b02634c20f08160d3c2594c6795c20cac1b080e498cb03040724511867a0d0c16c427991f6074448e403b807609e2192c0450649104e17384090a210fce22a83f302aa104a630c43b07a12cde114836d1615278e11e89e28a7301ac5e98adf18c90f5659b812f18c10086010853884f30f5413c4b97840a2e5a3c2c785072131961868b6c98c714745e94af986da0e3457c84c698c304a44f349eb98c2279409489ea98c304d40978a6298bf0214117815c8abf2f4c2af80ce98bb0ca42af8b688b1b08142058aff17ed13f627e858c8977107c26d84ba89cf08542738ba098b7137c4f04b138aea11cc5894c59846a2d9262bc34b069e1fe20e0c34f03812d561048b548a230d3c288486b846221aa62ac34b15ef0dac57b838a9887172c30e86110c32310c3144c53870609da628c3111351313e188884a989b083c2584c4b841a031a624cbe307211b3e26086ce8f730dac1b683690f712a662df84c08a4f08a45b4403d807a2ca2182c37b060909be293838c805b00b41374281953227cc1408a0495ef2bdc2c34b1186d62c42623c3670985311611583d0988708ac56b4b8581762e1254ccc4315320a0c5544281850227ea621c28f05362a3a620c34d0696247a442c34d069622125f4c20517d1291626086e28a6714cc1368a45078e06d21ddc3bb077e06c261fc34f069624d261ec20304021b5261dc313112530e618983111319308e1a8834d06961c3a016c02d18451a4e345830d0d2530de10d847709852d961b58b64820b01e40824c3584660572619c19f0482070a618c229049930be1a78351069a1c62616c34f06a20d2c3914c2b924e20d45c18706985314745c14c27846621d2612caa315560a3c4ff4a61878609b2293c527019d1b2610186c882bb0db40ae80ce93c7123c26c45a78952067c2d349df93c604ec09889de93c7278c094813513bd278e530812f13c5308e10b802b0b310c5e189831712b12ec61a78bb092530d3c1a689289843110c16d4c1f88462ed2564c20515922ec260ec3130f55306e3aa84c10f9130661898932969b08cc5a6446b844e2bbc5fb875687930d3c1a6834b12d906ce0d9846b079111ee188831313150f261e4847a982f0c4449e4ad797062b5c5fb4be1809e10345f08b828f8308ac11487c096af013c2068b56982b08cc5b44b3f88762cfa3d8c18f0f61302655f8b6913392b762ce8add16692b1e56e84b284cb02e413247b19812200a236c7b108d909961b382648b3f0ee42cf4017802e068c56344d3877e134a609c37d09ad304605a80b70d6d2e7e10e8b8e96eb3044472406180c22bb2595c09916e926b610284b292ef2b0459a4851847a044c11b837316562e7c0e247138e2625ec42a840d13591c4e42884090e2521464bb88508a07087c2814acb843e07f20d4c1a91595301e1208381180e111c26c4c0787020ecc247844b09b1152e197854a83d7301c2df8574821707ac0cb810a981f2aec6078b3a982307544a24c0f886a05da5d7c241175d30361b1841f0ad92e4e17682f696c3136c5b04b57963e2e4c5ab4c0b82261642085c1c5021605c2604c1d711c906a60d48a1a980f08241ab8071018930161f08afd09b1300e28e80c4802300440a94c018402055a014c21b0052130a58acb1502092ffe1b98237019d2d6e11b8b5a91eb24244a247e18fc223d40e987e697fb111413b4bfb826227b24bbc41112ed2fe6158844f05b92ece0a6859496730dec5d947b1811202143d8455b829a2ce2256c37d09b104160d783c9020911361e2842c889312b42ad4095889211341d9408f812a023c00d4b8989562e222aec55d037d01d61b2821900e92fde100824c961b042c5864bf588de018c58d4acf86e608dc55f8abb159d0f260d783c903652cb62418308847f08fc0e2410f965a043a5c2c19f1709) (ReplayFast.packedGroup 6 0x4ac0998337003205fc30c861d0c22172c3078ad6803304ac09980a101ca0d8403b81ef09860e941d8847f001e006401b4077875e0eac095845102660cdc253833d15b2086c19283af075604ac228800f02660e94078801901de01dc13a85d1068a05b45248a43149a0ed450a416d875e0eac22880ef007205b44ed8a4f142e29440b38a4682db19cc0b6865c868b03bc5088a3302aa18e2192c3af075604ac2288133014203c40078019068a01dc2e88a3514aa0c945254345875e0eac22880f1143e28bc339865d142605b6307816d0cdd0cf61bb834505b90cde05080f301de087c0b440a1875e0e9407980f5085610bc253818b0c9605f40c38acb13aa184c31186190b9602ec1138203014217cc26e824d0c52153c55d8b3c844b0ebc1d582db08fa05d419e838106ee168c56c4133844a04ac09383ab074a0faa095c337144218940c68185026604ac31584670c7d152e0788600866f288431280f101de04cc096856d08c2152a095ca210c4a061407880ef026604b419b8461025604d4507466f8c562b5c31f45f5844e08a42fa46678c5a175402786608c8318f4316866f0cc2050c1078411165e1302319c3af07560e941d886670c6619f43208cb10bc1288623480ef0c4a03c44ef4a0f81e203bc51d8a65027205b431f462583221892302c35915fd18065448a8314420554163862e825703c40778a8b150204ac50745f9841e13042088ad288cf03c4077813908ce04ac54481551441119e4e98155141904e600e8a1d058e29fa099c0f101de119c232812d827204b4532813314f905de1588b8102ee142c30285f90c021224588424581e203cc1228bce93db12a44eac0b9043a2b6219bc0f101de04b44f689d508c205b45074335866a0cdc56c4537842e169a29ac081165901e61a78afe806f01e429b4007806e011400343f38442311a1dac2c7076a039c29a83f2813302645aa4afb883e0b42566c30d15f50586288816081870d5c061459f81762b32149c293179910a610f842883e7136c0f9426588b6167a0f1c23915e1042e2538264817b078c0854017817a005a0d4c209035100b6530802c967f08b459f4b99841e2e62475c24111d52f461be8bcb842a08ec51cc4df195228e25d0c37b17f92dae26d8ba0969f13745e84b1981e603d4254823b03f92b2e2538aca8387085c0e144fd89fa2dea20ac1d5082a1852029c02700a62c622e6c2010406173252dc3b7004510a607980ef08511e161b58b4e8d3b080c3c2453781ea03bc29b46478456089c32346738cd618f421d867282ef03c40798176885310a40b440a18c32188c2f985cb0c42028430e465d8b9e179421d85ee8c970ebc1d585e982ea0b6a24dc20306b6031211fc43b1739089607880ef13bd02861738c86813314742c48b6c802b00542f4869d0386192c07880f501de126c0f78bcb038a125c04c80a083871a7411f85e881330894115860f01321972050c35d040609345b58ac8802b028406d8019002a02741258a5b0386192252dc019002a02740788c330c9508fe11f85d114b5044607a80ef02212f96035826a96d711bc2a88be50369126e07a80ef036231b40d740a187560ec424d864b01e202840e4437986f22daa538c24b14e1105610b841496d713845b54bc786da2c3a2edc0bb0bb51a2e589854e89770d8c25d4657869e0e2a32ac36b0991193e1898b528bb712a41238ad88ba317442ed464d86ce31da325c1d10cad1926325864903aa195211fc64f08e61a2a050c0f1002a006407a809d047e0282307c2290456183a2edc5db00d219322e8c06b00da1742325c1cf03a2192a20ac00f003203d40778bc6880302e4253822115b1070e1d580f1076203d40e181c90482126a19dc4ef15c10cce24b851282ef08f40bb41f3882a0ccc26b832f06762b840f98400866707bc0fb8ae10666100265ac49309a1044e0898af0996712841aa84f49963089c56b4caf88222bfa656cb3905b6020421a8b9c99570c441c54ca980fe1352653c36916a53296249848d07652db61888b6c98c7113c16d4aff840a2bfc1264c3786ce301e214856c84d72c6c1358b6885f3152417c4be580c6318a5ebcabf071d13461be84d097ab137410d84be97a30de41b084d500fe135a599c08717a109ae2b7852a837f112c22383b282cf0a540df416182c2059c0fe405186722cca011c023052a00cc1354031808a0144018407f87ba2b841fb807e970f08146184b5386960e2a589c37316252c8e2018b7e962708dc55d84c9086a2e0257dc2ed06d20bf24f1c381056e111c16e449f893e169c24d426184c2278a54dc261186d2a4e1308b86811f09840474a2b84c2301a04ac2610129289e1308bd4944709845f248eb84c22f5a0a7c261029d123e130848e904709845a9441d84c2107223bc26108ed1fd61308afa80bf098402f47df84c22c8a25ac261096901fe130807e876709841d9401b84c2006a27cc34f06d613e22abc3551625047e53381c7023d12b62dd84ff16a90f4e1e984ad1036102441144ad8822102c46543d3919e209c20688ea837f06fc1e98556804300cc01040c380d6030a0acc23b095903e607c81588fbb1f7c0ea87ea8d871b0c3ee47f394461fd418887f294470c4c18787fa8373305c652400d801a06e2164ca2b0592289c1618a2285930b1c1648a929457))) (q (q (ReplayFast.packedGroup 6 0x35e12f825b01ad07c63458b568043008406f868d03f207c2112c25904be15d423985aa83f30c5433b41f1835217aa0e5ca7705ed070e10c8b06837f0dc40bb8b010a4d06ee0e885d28043008406d860a83531a3412c825f06ae01ac5db8bde81af05b42b982fc804306a401089f30d4206a406b84e90cda06ec34180df1626146c2f58bdf0d19035e0d483610042035a0ddc021195a1a541b982370946021c0df80df06b617aa0d4c1a90d3e1a543468371016e097c12e830f196606ea0d4c1a900420dd42c28394837f02dc12f825d065a14c406741a98d3e06fc0d483730d4106a60df81a9094202dc12f825d06ba08442bd84f50a3616c42948bd3065212c4587846f0386029c5ff80cf045219d20e1c063014e2ffc3298c750cbd06fe25080b704be09740d4835d037e08a40e1857b09ea146c2948bd3014e033a0e1c3710d1a2ddc28e81d10d2a154432c8aef0666190a0dfc4e50cd906ee2b981768353037c2f540e188122d62010c3190616096412f81a90a761a541b881770af214c429380e1037606fc35080210386175c1ab806b05ed070e1b881770af214c411080f304462da20dfc37102ee15e42988c968377038418c869506160dc40bb85790a62149c043866300422ffc34840e1863206a434a830b06e205dc2bc85310a4e06ec0df868f0cc60d7407085dc837f02dc12f825d19660d5c33880e10bd906ee1b881770af214c405b816d03d22da20d4c31903520dc434a41a98ae60c2c34a817784be096c04382fc825f282c0978a8682eb145c576416d84ba097c27a4169862615d42ab85bb064e15343274167839e0744460415586c2130a0a7c367083e2c140e582d282732ddc1898aa2801f08ec10a8363001d04ce2048604801f003c51c412b801e2f2a088c00f17a1042e00781be81eb003c652407f801e01fa079c00f169d03c6007826081df003c54d40e9801e2a4a073c00f0215023e007808e817f003c5154095801e0252056c00f144d02860078a2280ef003c475405f801e123a02cc00f1045014e007841c808b003c23b4039801e1fd201bc00f00bd008e00784628043003c25a401d801e0eca00dc00f003500662c3864e802b0d34117400f875e0e940958133003200540c7818702fe003c00e8021085d007607880ef05a2007401c867f0cc218bc31f8201044e09342a7854500462a2401b8a7e8047050c203845502e201140aa89e7004629a2022ca1d13a6296c512403985a203bc09c854b006e0b1c1618a24806f29045068a31154200e40b3400f874a003c13a8015025605fc1d783ab18f611f2010cc8f15d10076514801d147a2a5c5598045076e05546398052802b0064099812b07560e940078015004209c41f6861b006727dc1318ab10536280a010c133003204ac311801500661874078827b006e18841738a83145228f450180210072011407485070a0a02fc0dd80e700b211641b684fc806f04cc00a861d01b6038c06f85f30c32172c1148ad7082a1842019c61d074a003c077801d143a0b1413a8a68802b04cc095801901de00544f380ef01e2299400e8a1d0066007c311858f0c420ba4021850503e229b200ac133025600dc03b862101c6037c30c81950852005203bc133006e184c00c812b075e0e9405085cb015a03cc3138aef0c32093c129818b00ed03ce01b812b0032129c2818195049e094c52f8ad8815b0d4430986230a9e154455d851d193a18a407986270a0606543088253041a2c6406280ad137d03ce560851d0ab22f4c0d48a1b0c22018c30a846f02210286099812b01ba2ed406a8619032a100c2fa842900f2189a01bc1330256188c00c817d03022b9430886190c520804115824d0a9e154455f8ac101e6188463480370c4e02842e540f381b62c4c2f940378266060430c817d0c22080400c8ae50c5208ac12685550a9a153c55d835106d62dcc264843505aa1a4a00cc257003200dc1b182b1026604ac2b680f30c3205fc07a803700320d8c2b6812b029d03ce00c803706c615b409580f3029f07e411240f381e605fc01b801906c615b4158812b01eb129c25c8ad9067e02ec20083af07560b7422884dd01c903ce01b801906c615b425c8429094e04cc09583ab074a03c407983b101ea06543088245040218a4115824d0a9e05a40a78c0f017617ca0b4c133048a18a41158019006e10a43088201049a153c55d83af075605d4121823d02ee0b5430b808b0c3d028620080d501be08f42f9862116de185a01bc019026604ac050816d0c9605f40c386190c26089c0b48403038627b401b41c38c4e18642e5835d15fd05a607980ef176a070c0b4416d814200641d283af025610b45bf84f08143006409583af074a062c12a825100ef10b419a856c8033095c00c403781be13b200cc019025600dc06f84f0806f0064099812b006e04cc0c384150c3100de01b8077002a13b4122863280ef1864333817f0c8100de00c812b070e13c200cc01909ba00dc07282470bb6086c07880f505b613340e28648806f0ebc1d585e908010066095801901be13ba00cc12b02660cdc00c803701b618cc03b80a10cd6175431e866104de18b2050c5cd0c8e093203bc54f1576028403b867f0d0a327431f40a18c6e18ec64e862a80ef154428e854f15762e0c2f285cf0bde327406d85e0806f04cc0bf8c428033) (ReplayFast.packedGroup 6 0x2ed41398ae8873b0ff4228439b869e0d34445429785460a5c4f8439985ce31821cbc31312610dbe638864e868b0dec221827684db2f8c588402d84da0f1c016433f86c603ba19ecbdd11b10cde1a8834b0e010cd61858c1d195a0c9a174cabb17522cea170c1ff035103461b680d084c30ce4184421d86fa0982017c367043a02b422583f305d200bc0dd416786fa2d24170848d09260adc17480ee8137026c0b388f686630a3c55b409b82ce0cc2049c09b0126006a198c1d511610a6e0e88870851f23044a78473126504be14d812e812f2d14149828f1519016611a886a808f025c02c87df008d0bc619882f118f10cb60e881d5116905a60368168864f0c4c4cc41dd83aa1de20accafd07c205620b8c1dd02e10c96239877880fb004c004807c860f2b3c2c342f588f62672179c20116110ba621384190039031e10480c685bb1a2c12642cb8e5231a4369413f827e09c2163c34f071a15dc260429b82762fea141cc99131909fe0ea88de800f12ac57940018002001a138c001073904fe000813e84c70744486425f80d201ac468425d848213845d141f983f20c8212dc34b131909664258a9912e109565c4849e84a323745aa872883d309442c481e884a31474121cb77131108be2a68313064108961a8872c83f30c4c4c741f38102120c64f886083d3193c4c441df86262622079c21f01e5070e1158ab90b3906a61138b0a804b0004108835d17a6031c59a805d004a13ca0b6c19f10a104ae6148b7a81a714a42e184c717fe120c0408c9e800b08e46514003840a160a000c0050002000c0d4866c8043090424b80d280070364305800103f20d441b6800300420014095838b094207a42c3858902ba2afc28e808103e619c40438329161e1a5c328865b092e327a010c00303f20db40e1800106a202d412f825d0d461284108832d09ee05b429285bb0b12286c1798690800700040fc8351045e00840f08203000604aa010c22f019a00040608021044a3204001c1f90006137c0ef4225800207e41a8836d0716162428e822f019a070c00080c10042039426f8224845f07e4000835104b600144e2812a844b2f7434841f3819a000406080211901079e10f850304da29841e384bc83bf070c3504005800a07e2021c30b0085070e0fc836b00020d4412f825d094602d40028a6e837f02bc1c841bb85de0682081c21f092603d402284270206166206bc43f03e5000601080010d31034e1c081ba814b0874065408d86fe01640694043860e142a000c005000100be266807e800b0c4c34640038626198a000c0a501ae08bc0fc800101ba000c251834f025609441a7825f04b20dac1c585890a760bd423784a304fe018c112812b03a203542fb81c30bf5000e331834f04be0974251836b14de077c1c58589158212c40f38b6507360e641cb81d503a20f3c23a4001845e07e425180a5000209c430182550255000606b80dd045e07e406b800106d6128c347834b048606fa000c22f03f20dac06b80a504c6018c14d800104fe03542ff822b06f630dc158863105062fda000c06306d6128c12c825f04ba0004001834d0712161c2c4857b0ace0b2c20183f316fa270a000c06306d60004001c27f0cf500061a682e306d6128c121839b000a000c0008399071627fc2c581d103b2146424585a90a1a00bc021808d01650a6e1318063045e07e41b5827f0cc5098e06b829b045e07e406b836b0946096412f825b04ba098c0bb89c114dd0a6e1108b8e84ff096412f834b04fe2d4a117c22f03f1098624b8308845f035c11782610d3e1a841b381110cda1a3406a860b04520db41a5825904be05745a985890a76029c17b427584822f9a0e3c4970482067c04081c684e3035406b4261814a1a5212ac34b0d0d08be0fc8255045d06ee26a84d9088613c2095c25f04ba02dc1b68a6e81af00842f182c70042178c095836b0946097c12e81bb01ae03642eb41bb8042178c095836b04e209d42e440d781ae1722095c0a50bbe00842f1825f04b609742f8837d0536172405b836d0376175c09582610bda137c4e28a6e84c317c405285df06fa06ec2eb812b0042178c14d85c906da0982095c0210bc60d241a7812b0bd906ee01085e30be20a6c2e480a50bbe0b742f382550bda136c4f081ba84ab0db412a42dd8042178c16e83210b26140414d85c90042178c114836d049a0784163824285bb02942ef80210bc60b9c2b285d8858f0d2c2ee429b81b2175c13ac0a50bbe016c0dd42718946090a131c34b069a19ea130c4a10485095605b825d04be12841a784f50b12195a112c3550449090e12f825d01af02dc53740a5814a177406a80a501ae021c2ff41bf81aa183206bc243014a177406b80d50bfd035e12d825f06d20bf42bc8531016e06fc06781e901ae0d341a78bff0cc61a4433d868f04a70e040074245870204aa121c0a500421a220bbc64d00562df413a83c307e50296052802102ee181c06a85e2814b090c122834b06de096c4dd838b04b2097c12d85870b1215c429d82fd014a0bda128c0d50bf909161a5836f0946097c12e8a6e848705dc010825f04b608bc2f185f10b920da465385870ae20bf40408596845f035430541f980421a620bbc02104be097405b81bf06e2021c0bb857909f614c406781e90afa0d2c2f180dd0cd1008607180210cd9)) (q (ReplayFast.packedGroup 6 0xd341c5858705b21f0a10ac34d06d60e342c4851d034231843a4812b0d5106863a98b830d7101fe63087c28097000c02c804b01b2085406e832703160d3417181a10466161403f404b80b2012c1bfc2e7136d012e00180dd00950b8e454876d102e1b941b6812a83431afc3ac826f0f8d012e00180d900b206843b686450dca012c44941a180b2000c06c834d064e1f2c1198102814f01140d040598006161408840518626223c390884304de2652001c0510792000c053898505c6029c1bf8058814f01640018051070e008410e4031814e15aa00fc01f0061000e15d8002876f0c3465343b1861e324a089c23d02250e7611a83f085e710ec1898c5481cf0d2c179405180060b8c1c3805101ce0cd44448985011a0982028c2e3000601641d8822106ce0e743d1896b011a0c4c02843b185c616b21cec22704521d82171c0590006016c10ec1d112050146081807e808f0b6c1ce83dd00a1000e00182e3069a01640238c2106fe26e44568401043909d611382290ed5011e02c82e3070e000c073834d008e0db41bf88ad066a09d41c54047870e039c1a687cb0ed60cd45b985930a020fdc0234301844e08ac114876c80070b8c00182e700b20c041a687c307620dfc4db43b1869a0ec41848c5e876324544f0810306130c4c4ca4301844e08a43b442e380060b8c02c83b118420c0402d81d111f50c061a6830906010ec600182e700b2016c1f0437f84560cd40cc430984560b6c21a8af70616118415542e18626317a021c36d0b8614a42c484c716762ffc1c58483086a0204021405980b2249a16cc23705b10166001822f1842306402c892905b610d44a88a8f10f9098611a819882cf0dec130405982ce0164184892b183231041704309983201641a682e102ce254203fc15d010201fa170c795046e066216cc37b157e2aec067808105b60ce421a84cb061106665e28af680b3249c02d80d505c2059c16c837f0176161416d833915b60ff4220839b12a2128c02c887d11ee1c1c4608835185602d40cc439b8436011425f42e18006059c16c82e3069a247402d82db086a254402c83b1076d0b660b382d9000500be040802e85b308bc43a892b124a0dac64e85c70a9a193c48f422f85ce252a0b3c22f0832059a117cb6102cf000c4a582e7124d01fe1bd82db067201fc1844015881226b2001c003110a059c1178003002a22b20b3c87d000702340014047831a1d52001c047045e000c00a804702ce1f2c1b6838d04eb164c28083f7043b063442e4167844e1f2c1b6838d0b0e2afc58780cf010200bc48c40479882059c119801507f62542017ca5f0439005600a83c306da08a4017804707360e342c38abf019e02045b781d510e209d44334047805e0f2400a83c3005e0db41c68587157e2dbc610838d0b2614041c384f113c22bbc48b402f808e222402383c3002a00bc41f8201011a2cda017c0150786011c0e8836d06fa321c38b8903175e00bc04682e11199011e00a83c306da0d341c68587157e2dbc02382d909b6278443842d9808e00541e1822906da0d341c68587157e2dbc067808105b221c2023c003070e039c00a83c306da0d341c685930a020fdc11481d50b0e2afc5b780cf0102011c41784970482143c4124047878600541a6822906da0e340ea8587157e2dbc0678081008e0b6616c89e0808f321c37d88b1005e011a1e1c0030f46000c3b5801500060f0c20a818d0eaa1f24200c2270801105611387c30f92102403c43c3802a000c20a83c308330e1c073c44301ae136c1be84d101ce304a1e1c37d03de2ebc21a87c30eaa0fdc2a983c2882b005400181d9030e1d12203cc1d064107be0e8878682cf000c3ca4015802a21f2025c36d069a0e342c4851d0b0e2afc0618bdd0096076c06880cf0106000200ac003002a1e541198bad13c2310460c810382ba020416c40e7996a07bc07380e4802b000c3ca88f7124e021400a404786ce059a001c103008e101c001822f0603016c14d4003808e040c20a8387184213c42d78301086a0c4c4ca800312d506de0db840315e910561c38c2109e20c04189899687f72f141e8404780b60354023810307f61cec38b834d045d0fee1a8822f0537074448c422f978a3112023c04700b60a6c081404782060354023822e879b0744417422f879a1b541fb8555045e1c821e6c3cd00d625ac6588842808f03541fd8063008e061c0ec86c287f70f340ec81870d8d0f36113869c875b129c277832b16860f0421783ad07f60f32208cb8306522062081cc190642035408181b58b121474615410380b60f1a023c247008e04044f18ba7036a040c25b8b62878f0f1c47b440781aa30ba200c41100f10cf6101832906790fde1138bf687db2f7c42343e183a224521ebcbdf111d07b63678708833308240cc81ec879f086c23c84bc86032d8c2cb8301155d0f1e0e981870fd50f0e2068458876f117c15543b581d219321d9c43b151d0e7652f837b05b6161419c839c82b327840ac812f09a60f521d8c30b15ed0ebe64a8a0a87570fdc1eb845b08a10ae6189896a81232c3c438408d869a0d2c4b540478b82024404682b9008d0e961be8bae86070aac15383bd0b650b6652f82d9043b0dec2c282db06720c2410e849907390b661bd82db06722c9c18442b786f60b6c16c8303056e0f74590427386ca) (ReplayFast.packedGroup 6 0x3541a68251042a0b9c1b5834d0f1e199411b8af916f6318406883d10906161c2c48879086a2afc29f817d17fe20c40408083081a302c3f28a75009a22ea128c793038a24ea0f9c0dd00b50796260889a80b705640f2805b129a0b9c001894106220e1c277807f86362aba02dc0030e7603641a687b900b60c441c585890a3a2e0c0f9817d00fe31fc0ed8bdd108d07ce1a687b900b60c441c585890a3a07cc3b68c7f03b62f7444941f3869a012c3e5405b8f720d344d2872f0256213c0bd805a83cb056400181f304a20d341b583110716162428e81e5069a252c1738c6110f909461b5834d12761c0c1738c61025621e40be883083e703640f9834d038a1aec1a6836b038a0b641a681c50f860b9c630876a83e70d340f9872905ce31840c086dc83e703641b5834d03e6096418981df05ce2dec630812b0b0e2afc44687b502f62c3c41541f381b206041b5834d04a20b9c5bd8c610b0e16243b28abf0a3a2be45ff832903e509461a687b3112e077c1b5838b186a31642c480810906147464f825085c70b8c59a42598f6a0d3462f890b0dee0b9c630812b10da05ec415422f93461ca454c8848843b2b443c3415982b20354001815901ba24f44a8834d042b07143ca41e582fa30aa0acc18502b1071611b8c7e82b30d340018159069a000c0e280d916a2305c1c585890a3a063461541c5869a016c0e28b6d0b0e2afc64b81930f2907160c9893c82b305640dfc6e10e56012c35d41bd81b224f202dc05b0f95059e12c89a682b30364383405b915a26a4025c23318fd000e0b3804b043a016c0de8003070e06fc0ac839a837f059c0de804b070e056427889e1130a08ac10a883f13060d3c2c6897e82cf06f4025892680630d441b68229037e0e2c018815c80b7012c0de834100b6053610e892682371ac4194877081df1c5c19488cc804b0094368402f881a00ba025c04b18c6000a025c1590096000c06a80d900b603bc10a811b05ce0f82077c34d02fa08bc077411b879a0a6c1a6836b071a162428e8b8303a21bea077c9510f0a30aa017c20115ae079401740a7847a2c72029cbf70e95012e053804b029a07ba025c053029a0d34001804b05ce0ccc077404b8006012c3e140ef871a0dac3e54053814e1624560814d068206f4001838701de0e6c02981dc81df05f460d40a7837a05343ca405384420d9c11e80b9033e046c224816701de014c1778491014d059e0cf823d093207120a6c1bd069a0db40ac814d02ce0e2c5bd891503a20e5a0b3c14d06da161c55f8b0f0b2614040b38b57042a20ba0b3c14d06da161c55f8b0f037a23da0a6c159000605341998166829b0e1c00181bd068205640a6839b02fa164c280858915820e1c27889e106fe08a45f48bf710b505361a0814d037a05641d6404d81f2013400043ad80060e1c1cdc23d01720ccc0be83ac83fb0d9c19583a7073505360ac81bd070e13c44f081670b0e01644a8411b894e02e4110823d033e07f40a684490236046402280e9160d0dfe4dc84c110b90d060de85ac837f06fc28d80ab17ad059e1b6816716f626da19acb8307da20da193c7dd0643075c240430b86522e0c413430986522e0c41242d982fa1f0c095875484c31f140958756842b05f4001416786da0d340b3838a837b0604001419995320844209885882b3000c025c44505b500be5c1804f17d90096194881a800700bc444802f033200941a48003009609140ac404b86a2012c00140258006036401787a3005e0ae4017834112fe317c0128003005e06644c28ae313c2240a012c36d0716162461a8b4d00ae0154560851d18d2000c0178681004a037438b4199800606f406e8c2282b30374617410390be0ca436c404b81ba1c6a017c02f05ce040c45381030006012c27188ac8097000c081802f009603643b588ab069a010c5af80dd0dc1040e0ac802f0006066406c82e706fe1f0c11982e706120b9c1a6810318be278448a41998006036411a834d02ce06620acc02f0096000c1a68159037a138c4dc41bd81b2059c130415982b2036406e81bd09c60c9a0dec34d037a2d7c2c4838b06da138c3e541bd89c61cea0acc0dd02b203640b3c4c5066905661b5834d071616245af80d9069a0dac1c5858705b21aea048c8ab0982205201dc313111d00be0258003031600bc06c84070b122b0460d402f80760d341b6838d0b0e2afc1a0815901220c2c01782b713c100be1a6836d071a161c55f8c3b005e2ffa0acc03b069a0db41c685891582012c001818b02b20c842608c5f101d0566001815904ae27820acc00300960d040c5803b019a037410a403b80760d341b6838d0b0e2afc11980cf819e02041e4403b86da0d341c68587157e08cc067808106820f0c13d800305f6063c1ef82db02062eec5538167150612741278159037a00ea1efc36d069a0e342c38abf046600bc067409186da02421e4c30b16710c8662f887285c708441fd421586421624560851d0b0e08e410a83c919460b8a1e1c317070e0c7c1e18aae842b085403f412387be048a1fdc20b0d550fc63bd8c910d790f263708c9110d2038443243c384ae000a025c04b0683064c001407f8eb22e0c35f405995762afc1bd8b4b17fe131c1a0853480970164001804b00fe0f0c185804680ff0dac06c834d071a161c16c807f0ed50f0e173836b01b2)))) (q (q (q (ReplayFast.packedGroup 6 0xd3418883690716162428e8387032605dc0d082e700fd05de1c38311010e137c006831b14b90036109809f001a067c0c78b14812303740268177069a0c441b4838b0b122b040de8c63069a012c1888369071616245608090837b09440cc826080b7014407f804d09c6013402d84df042608ec001838708f60c6c4e4838101422e5426a84bd0896111c12a842f03f605261e281b080b7013400180dd09c61ed411782e706da212c163812b0e59014602880d500a2037402d8149064205fc3ee4149869a07e202dc05101ba000c49e405181fe01341a6800300a2036402d836906220e2c2c4851d082206f4373405b82920d3402d87031062148428e804f0ad216245b081bf92760b9c5bd8161881a0b32028c38700a203920a4c34d02920da4188838b0b121474560841103d905263818831153224fa028c0ff009a138c0a484df15ca0134001805102c20d340df4161869a0c441b4838b0b1214ec28e858717060564194881c82930d34001804d09c60144188836907161624560851d02c231fc0ed81490e6e104c39c414986160ca41e98b5880a3052426f8ae500f607fc1c3805103c107fe12f86ed00da1c720a4c34d029208bc1b68b7b0b12147456081ff01c20b2a128c6a709821af20ffc30b0e5903fe07f818b078d05de271804c82c30d34188836907161624560851d02ee0b9c17183f082931ecc35a8775095a0b8c3db40ff809a12a41c380ff033e05240bd85230b3e02e4072414981fe0d34001818b04a224f41b483110716162429d80b9033e085c0268241069a03540a481ff0c9a018c58d846f07e605840d841ff869a03540a4831103fe0964176836900060e1c18d84f1138e28b465982bf155d0966610804c84a3062c001893d069a0c441b4838b0b1214ec28e85871266056438341ad833e09040d641498f1a012c43b4101958214745c6408f8952085c5c281490202023c2cb41ff90fe012c3cb41ad894a011424a811715e103fe0be800301fe03741a681ad01aa07e643e81e580961e520d6c0dd127903fe07f818b069a0da4188838b0b1214740de85870a7606b20decb550e0d03fe0268003037a03fa0f0c31b14a506b637388b902b302d41768bdd018601ac0ac41778d720ca43bb40ff81fe05dc1b687b482ef0d341c58b7b182e138c2da40ff869a162428e818b00b71c0c19488ba80a708040ff8828809b016c029804d069a000c4d4836906220e2c2c38abf0a4e03543e54083833e03fc0d78bf50949016e029873b00a60134001805b01060d341b483110716162428e824b0669044e1c58b790b25020e397884f19622e0c44e851d0b1207e417381851349016e14d805b13520d341b4831103b21cec1c585890a3a067c10b839100c606bc07f880c80b70d3402d836906220e2c2c4851d03aa0cf4379405b83aa238a029c04d00a60d341888b730b2614041158bf7009a05dc029805b069a071406a875480b70d341888b730b2614041158bf7069a0c445b985890daa020c421405382ee0134001826300a60134001805b03c20964029804d0456000c089831317ee2102089c19f043208ac0d68251047a02e4224824b070e044c27781fc83c30d341c381e10aaa153417a8b7283c307840c2889882270d345b98589158227fc241822b03ca044c5fb82c083cb0794408425197ee20420d6c34d07ee0e64424405b869a0e1c128826d0a9e15442aa8abb0a3a1534588805b16e6120c0ec81ac84db0b64189888d0e3a0e1c0ec80af035a126c241826c85b308ac1a689ff16e6120c2c4851d00b6044c16c8bf70da50b665c182c183b21f3a128c36b069a07842aa854d16e6193c38e8cb1189d07861fb884a835b044c3f94179909a0dbc4204177809a0d340018387035a07841318311038a27fc5b984890b0e2aec1288177122a076464e80d50eba05e439f4177863605da128c263069a0c444ff848916e6162437d8083120907860d684a700a601341a6800303c20c440e28b730b0e2aec12882c10172148c06a87c3193a1daa160c34d03c20c445b985890b0e2aec12582c1193a0c44253838709de0c6c4e485230dc2020c44742c1869a0c445b985890e6e020c4ca42518622000c1c3831b04a205de0bb8421059109461a6831116e616240c481d90d8e020c3fb41e1831a0d3416c82c106d607842e3854d04a10b665b9858715760784160c1d9058205f43ea42c182f222620f0cc9d134106b6026818d069a000c0f08311038a2dcc2c9850105822fa40d642c1869a0c445b985930a0208ac1608187049a076436442c1869a0c445b985930a022fa20f0c1e104b30dac1a685550a9a09620f0c1d903c109665b9825196f6077a0f0c18717d21ffa0d6c0d50f91014e026800303aa09fc1a6831116e6164c28081c5045606b40f0805301aa094410082030d9909461a681f384560dac58441e1869a07140f080d50eee0b9c630817d0eb507861a681e104061bbc1738c6103b21b5c0bf86c083c30dac1a6831104562c220d6c34d062207141a68b730b1214743bc818d06120354378415985ee078458b40d189120bfa041c53b0a3a0c441a682ed00d6030c0d682c105ed016e4088b830db9013602d804d01ba2542026c05b02b2000c0f9804d01aa0dac1a6825105ce020c18881c507121dfc5e4858681071e3c64d88f2809b07cc02d81590006) (ReplayFast.packedGroup 6 0xbc5fb854f157e2da4081837b00b21cd419582d703f9040e08188948237218c41088e7040201fa089c0b9089207f2085c9ab14e2214c11080b903aa08a42068bf70a9e154455f853f16d223942d38141180203dc4ce83a5015a18d2081c99f00fe266a053ca5f094e03e4053815a817b02f4092410184822bc4287812309b103d622380ad021603d40dd40ff84de2282077c2af086e10140a283f481db20cc027870481d703ac0768124814f22f40a0821b014d034621d8ac6804b0d6401240c3897e2b841e082d7085d023654a8aab0532280203fc373038500961138cae802b01ec0128015029901ee06e80d91846009400a800300f601fc188804d18be16243ce86b10a3a062c64c874e80ff01fc3cf407b984623fc37a88fd0f0201340358c7f0b12076c601402580f60354012407b818602cc00a80030f460ae44b8807b011a021c1b6838b18fe161c1148571123e2e9456a407b80f62afc2c3808d0099030e06e8024816b090426c8b0d039901ee2938c2716d1009605980150006009405a807b0e2e25c45b685890a3a044c49384a904362e1426f838516c60ffc24a805f008a0f3c1e2863480f7009400a800300f61c5c1a880c304fe248203dc0b3002a000c1c384df05720c6c03d8a5301a21ba4036870e81a301a403588c8816b00941c380b501ca02cc00a8003070e137c0c582b90636003405440b5804a02cc00a8003016a1c4435886e903aa1bfc06883490489034637481d50dfe137c0258ae50db102d600a800306a20344077804d0b0e162455f851d065202d2077c92100621e7a068c351004a02cc00a800309be25c402685890a3a046c0258ae50205023e27180b2804b005438b8c2f000600540598971009a009406880ef130616240478589158220fc2ac897e81df3084059408f833e023c10b810081a330bc001801512e2030e02685890a3a03ba012c0250b5902d645b85270235009606c8c2f0006005405a804d0b122b04012819f0186034438c86b118d2012c368817b0db103460cf8213009a162428e801515d61e9463f81db17ba25b2061c213185e01342c480c315d61c54358818300961b62061c9810f4a060c025888a804b30bc0018015016a01342c48ac10a3a046c02581030306030c0688329119e31a40bd802481a3005438b40c3985e1c5c19488ca816b25cc38880b501b21e7a05ac36d01fd0226188836b04621224044832316c902ce04680b281132b4404480d08167000c00a80b312ea030c0268587157e02d4495852701aa1e9a05ac0dd018502ce0618015016a071406a87a2806b0c44176804d0b1214ec17b858b0a32161c2b88c590906121c28782710102158c56680350165030e61180150e2e000c00a80c312e201342c4851d02272f7c4b540ff86de259a061c0150186036449340c3802a030c1a88716818702d400a8985038a1e8a05ac003002a25c203fc2e112cd014602880c3058a0afc0e540518a36014428f405b839e23ca028c56f016a0af2026c3691955005600a80d5002a0144026834d000603fc02d807f06d20c441c585870b262afc28085270eaa0fdc0ec876b02fe1d1203fcc21069a212c3da89a104020b9c59b405b81720d3402d836906220e2c2c38abf0a4e07643a281dd03de090403f405b83b2016a07fc051009a0d3407f836906220e2c2c38589157e2b042938c1b069a0c441b4838b0b0e2afc293824b070e044c2788ae5082a1daa07fc05104960134001838701fe09642788ae50256212a07fc9a70f6a08141b6841301fd04ae4d384011131044e1888369071607642c38abf0a4e06243a2405b830e1ff200ac05b002a0144026834d00061b54395836906220e2c2c9850107ee318c370405b80a2016c00a804d0006044c5b685890a3a2f7c5c1884282270d340898b6110962e0c02785210ad2268417381610255044e01887b480b70054028824b009a0d34001838702261cac1b48311071616242c98ac10a0204e402d818516e104e61fb86d48227059c1b48b6d0b1214745c1885b1842066202dca450d950056028804d000600541a6811306d204e4173805b0176091c0a3814b0dc2051c1a6831106d20e2c2c4851d07ad052e0ec81a903aa074410186fb0de201fc363413982260d3418883690716161c55f8527031a1f0c05d824703aa07640e8880911d201fc48a411382fa2264113872b0d3a01ac4c540ff831a268203fc21f033e052c0d6401580a201340018c21002a01fc1a6836906220e2c2c4853b0a3a161c125838709e22b9407f86e302b2224207fc34d136a0b9c0d482030e7101fe396817d1136089c34e806b13190056026805118420d34102801506d20c44209838b0b0e162455f8ac10a4e2ec40e8846f01fe044c09c814700fe21ba09cc17d0ed103fe1a6836906220e2c2c485870a761474102841303aa1bbc0ac88d2802b000c0268051184205f400a88970dba0b9c09c888c802b0d3457785510a3a2b0400a82430e5102460ea88e080ff02ec29b808f0c69016e12585ac80a303fc026800300a2016c03f80d5069a0da418881b5071501fe1a6883101aa1c0c5c1804f0a4214742b48589184206fa02dc003009a014402d8c170f2a0d341b4838b0b0e15c4043807f0a26120c56a893280ff0d34025887c80b7000c49e805181b2013402880ff0006016c04880dd09be)) (q (ReplayFast.packedGroup 6 0x65c5cc8bc3018904ee1b6813b03d2268a09dc35106da0e2c2c4851d158231a4141413986c604c41a8836d027216d41c58c5f0b0e242c11c819f048a2b3c4d4413986c609141a8838713520bd41d9413181ba1caa095c541001d04a65608042823b193c4cb410b87661f2a047c0150aca0474047800502523034095810b134e11ec641412b86da0e1c17a812b0716164c28083f7183e212a095c34f04b504a62b2893c823f050c0b7411d81ea15943da411186a20d2c359410b869e0892084c34b076504061a7834b0f590346205820f01a103fe1a8834b0e3d023e07a80050b5a0e1c04780030636005403a818704e60c0c16d408f811e000c49e847b04660db44c5834b16120804425408f8f6a000e2b28002810b06cc080404582a2011203dc35106961b6a00dc4e7011d00160028866801b100c5da400581ea001400d400b973619e2002c0dd0ed61b841a8800b115a00ec1b68c5f071621c40028586801700ec03d80dd0dc20d443b5836d04260e1c62f838b001621c42c48c6f1155002e06e821306c6137c54f811114ae003418d8a5d010e0214436800b193d01ce08f8c6a803703d400a887d003600ec3b58c851155006e00d887d16ce04c410d8b6b17de107c1b180b9171e07d416981ab02120ad415980ff076a0cfc124819107ce04744ef87d88037006c43e81d9030e1f6200dc01b070e13c401d887d0ed601cc4568ca1115501ce447822906da0d2c5a98c5f18fe164c280812913c2226200dc01506c6301c1c380e5070e0d8c095810b082e086c27784bf008a2e3c43e876b06da01cc03a801b0c9e223a00dc5870b262afc55d8501071e149c5e380810252006c2418499098e227200dc50f039207dc08e801a825721f4095876a826f0d2c598412b8256223a098c76b00621b82095c34b04520db43278c7f0b2604c4280812a8263161c2c98abf0a022f1c1c781c7025104ae5ab881082532d5c407411b869622e2087cadf0c9d00d611a8311069e2bdc21e8c59090a11bc2388b0700c600d2082c2ed177d040e64e873681ff0d0c5f840d7886a314a014c4db0b5e2d8c1ee824701ae12ec20f802881eb048c00a40f186a22bdc32a80af1891034e1a8834b0e4102d60878156815b08a4053c35d0b190286050813702522a12050ca7b0262298a04ac095026a04dc504409d8f622dd204aca7b02762792046c095052e023204ac291053a0a7c4fa408b9402309414589f8800f022c0c580068117001c0c38baa80b32e4417a401b8b2a006a02bc4e701c9001e02b8193000d015e5d58191000d015602b8055027d00a658282d100461352003c0071355005e59f8ac31679004e1bd80588023067c1dd83eb0a120f640f1400f841a2d02003c00f01b2001a007c8530f7a001c00780110026005c06e890f0e622ee4294852f0a3a171c64c808b0236267200bc0dd121e2ee4294851d00521cc2008c00703020042009c00f136100460038011001e004c06e801701a6147404a8c97157a040a04ac095193215944c340958aca1c9a00bc00701ba005a014cc99170625a200bc0950e61004e003800f114a27a406e873504de25f4009851b1932264a009cabf16d215944cf40118f62001e0038944801f214c0098011002e137c1be800f01ba2b940c78029012b03fc4bc40298df2074c36240178026094c0098011012a08ec26f821b07022c9405084d5088e12f41d1842e802723d4008c0950436067c00880dd18b6063c00681811866327c5338009802600240824011802e001c3c8805f017e004443d89390e0a08cc5b485290a3a32644974017800e248c206800700221c14076820d170609bc290887b0a8205fc05387e680230e040038095033e090410d80b906ce0044227817f089203c423c8028802324bc10d80b90b4e067c2538011074a02b407a814907e500463c8887b046605041c0824112722da4599852d0906151c26c80b5088e005c008809c81f30d8c25380f8812b02543d88c64812b1ec4003809506c6129c38280f9817208845c78381056205d41674095800e02543d88832812b025400380f90f6222f207cc7b10182248c20680ed170609bc290887b0a8205fc07c87e6812b1cc400380dd1289001e00389aa80b30ac416a834705de0252003c00700b225e4091c38308f9046e16a84351676264a003c0071901042e10d833a81770e0c05d410393622ef445040bb81760ac419c8346817f0df423e405f87022fe2005c417084a017a003c853000e002c06a87bd01aa1f045fb854f157e2da405f856508da2ffc4cf40bf8aca088406a87c117ee153c55f8b6915762e3c100899f0206131c59d8bff090610d4040855b0b22302c08c87fb01d2075c46d400b80b2002c06a87a08017001c02c897d04560804125837316ae07440e1854f1202221c55f8b69073625ba003c9090216048c19982210236048c24b837d06ce02e425380070b4e2e2c1a382ef017d001e0918497074a0df4110811b04820d9c05c84a70016001c05fc4cf017d002e05c8b8b07fe0d1c0a9800b05e1048e1148b571812153a08dc05912f1044e212833e80b326ac4298059005e1cc4085c0d50f79016612588f51356214c0858059049613bc0ea8229057600bc5fb854f157e2da4089839b0e61044e11e88db0e4e086c0cf811280b3092c27781d504520aec08d88530402) (ReplayFast.packedGroup 6 0xdec49a82e900310476606893e81f3037401a801501f204742b281d511a223741a58114823b037407c80150aca042208ac313076504261c3893b125a06e408440f981f207140ea808706962e7421d88d281f300c40e28c15069614bc2e38114817f00d405f8015006203e40ea856511c503e600a80dd006215944a040bf81ba00c407c81d5017e236207cc031126e02fe1a5804a8037006c35e40b98f9a05a43d740798c9e0dec098405f915e05a4449403d80620d4409a403b80d20312018c01f007600c4014803d03a2237c5d688b0807700f401d88c08063017c01e803501ea1de401e8005017200d405f803b070e13c40188015044e00f40e886f106ca2ed4267840300ee01e445940bf817200d40188015007a03e437840b9807a00ec01a88c080c30d2c1db82ed061a0be201ec1d5007a005401d8707013202fc49e403d823a00541b180b904422e3c00a81a715d2018401e411d823a00ec09e411d83aa05a4499803b8076017e02f8014819f0d44025403b8076094c00a403b806a037401d80f50de223b43bc88d506da0dba01dc03b019e0374063c1690e4100ee06780d916aa14742c4851b157e07ac105834f070e047402c803b018e1eaa08ec069018a1eaa067c12f01b22d5428e85890f920db408e40c786da08cc067838a812714740634083839e23e2014c3690622024c07a801f028e00a40a5834f07161624560814501ba020c3b78c7f03b60a3c2584083812603d4188836902960d3c1c585891582161c55f801f040a149c0418772828b051404980f502960d3c0a3801f029a012c0c28004829b138c3b7414b828e00a4049801f11d90526355836f0ee5051e049801f11de024c07a801f028e0d2c46a4147803e07143bc4145812603d400f86f100621de2049c14501260d3c06a80dd03aa1e54025818510f905160c98144828302640a08099038a1aea0a2c09301320ec40ea870081d710cc18d833080530054273802901d505060ea870a81270264049801b025f037439c4093825e024c09e413f83aa254a09ec1d5129d024e00a841f15f60fcc133846f012604e209dc1d5126d04e60ea8932825f0264097413586961c92097c1d50e0d047e0068afe81d700541c380eb01c9046655d8bc51675024e18680928023084c0084113845a047a085c35717b5016623d8058806b069c01a407184120d2c03880c586da03141c54103926609a448e40eb84422daa041c325096101762c38abf17fe162428e8351041a020c625804900ba2afc05b8001894608dc075800082031c5c26086d481d324dc5c9894081830e9c1f440a98a222fca000cbff00022d6a04fc3af026a325453e409386960edc1768560803f007c0d3817d00690226001847a803f007c0d38185006900fe5ef87aa803f005408081a7006a2ecc15d80f5070e027c0c080e50182086403a8b8f01d204640bf803f063e0c5c1f78aaf140e007c1508ab4807f0e1c13d803f063611ec00fca2d147e281c044801e807f024c01f409f820203d41c38565063611ec04f80a88203069c01a805f034e00d41c3818109dd03c61cf83a10225032e11580f0818b300c2c4408d811a0a02047c289155102260978a7307a9020e10683510189013600a8045894e0d8c05d4035811e011400280f5006900f6254838105bd00d600a8311006a08cc5b4804b0a5e171c0268239007a0d2c1a882130106139c12980dd02061c92041c349019630b2026c03500960d2c1a7801505f6027c02684e7132d01361198b690a5e171c025834b069e021c18882fb070e0c6c52e899709be26545de8998806b0054109808309ce040402685891582042c0448239033e1f2457586bb0c121eac3e58035189a307c3aa410b89c6020e041831101ba044408587c2811304e43d780890f0504e61db8587157608743e54083810603743d585390d75020e00a82530f910116022808f000a03d4041410584322e3a041c1170272020c02581d918ae062409d4083822e04e41138311002a0da4080804d0b12164c28e853b0a02076409e81050106322c3d64083842e2f7c35281d101061ab2082c42303122e7c3a08063020a0b4209ec11702720fdc3aa4117981a0052022c08f000a03d40228117027204f4025834f069607640c387f8827b040402685890b2614ec28081d9042e2bbc0e887ad0e8e020c3c44139987e079208bc139008b023c00280f5008a045c09dc23316d22afc2c3854f00960edc1a78c3f07ee211208bc101009a16242c98ac10a0211ac3c9874d18d21e5a022c0f5070e0114072411592622ef449b40e78f261e340848798808b023c17d8045070e13bc18d847b018202cc0ca82bb00ea049c51f8a07027628b2022c0f5070e039407a808f05f6001407382330172086c0ca812708f604fc2d3804518661694040848319120572022c19f043604f408a8117036206bc02280e8827f005417d809f01820e1c15d847b063608cc1b4804b010e2da41918a1913ba296451b852b003e13ec14482fc807b08cc17d804b010e0c8c58184830a1e00f4578413b803e09ec13940e785f60da423d87950eaa1eac11380e682630ba42c3408f811e064c047818b026104e65b38014826303d4002808f00061ed41b68015026204e40bc82130276077c09d8351187208340a18233016e12842ac85b10b7216ec092854109fe))) (q (q (ReplayFast.packedGroup 6 0x1d4203ec003107901ee001883280f3000c429407180061f5a037c0030fa101b6001874280d3000c3f3406780062012030c0030e09017e001873480bb000c398405b8006201a02bc0030d89014e00187ee80a3000c400404d8006200a025c003110d011600186de8087000c44f403d800621ea01dc003114100de00189aa806b000c3df40318006257a015c003129100a6001897c8047000c4d9401f8006229200ec00310ad006e001895a8033000c4aa401580062572006c4e113c1002e0358357061e0bb41b880b700a1001608c854e8007007c00180d9001600141b580190422043c0018015001a314c21a80cb1171001600180d9001a002c00c8005000600c4462801b11c62cac196401b806214e446c40198006036400c800300160054006801b1186035c065401b809a000a00cc003002a0034018804511e1000e00c800300160034002817d0e9608343ba8b6d0b1214745ee87728033000c0058351003207141b5800d000a05ac0be881f00ba193c4684019801a00c43be800d0062006418988d88033002c018800d000a05f4414820d06a2031403588d88017003400586f0801b0224006836b003200a2006c023003a00ac00d80d90019006e00d8169039e00c4483402b8046007400a8031094e0d8c0e780bb0f15008e011802906da02dc002816b06a20824062838b00de019c2c385890002024a014c01d0016073c37d4023803a008c1a882090075008e0058031039e1bf200ec01d06d600640114001957e0002011c02303020012011c023000a00ac59580288057002c2d6402980161caa011c01d004600a406c800b0d7500a600580d30389008e00a8123001600c40a081d5066d007600e800504120d440188b5500d2147406285890716008c59587ca8047005401881230f710076018800b0e75006e018813e80330d4463e838a8017002c00f80310166006418883130aca234200cc03101660354002817d0032002c00f801b04560074011834b0ee62fdc2a78565157e149c4684023803208040f9401d806202cc06a800502fa002c00f874b103a0d2c0e28565103d006e018877d00a604dc46c401981ba002c00f811b003e03740058031016603543b788c5038a159445d400d806202e2005c1d501ba3064005820b003213e42018031176a02ca005c00b0036020c01880b3003e08845f7800d006202cc011805a8037006c00280310166002c0148ba1127d0036237800d1265006e00580190052035401880b3083e088400f82d100462e3c576892d0f1e068c015400b8016006c01880b30aca016a005c0d5003600c4059800b0aca1e3a005c01f006202cc60c838709de006400e80eb187e002a00ec01900620e1c27780b3003e2d0c1958ac50752109400e81a5126600ae002823d06d60c1c327401b81aa04e400c834b0429006606e801902d200c449b4019806202cc1b280dd12a6193406a8063168e1594574894104ce0c4449b834b0c9e1524074400d80da0182002c0f50062006400680050eda0dac01586a916aa14742c4801a80570064006800501ba07543af401b8c9e1d8a006c02b06d6006401a801b001a05240b487aa801b005406e80370ee61dbc1898205001a13e201bc0dd02d207543c6401b8056006401a8015006e044400d803d0ef61dcc18983b3181a1dda01ec36b16aa075428d851d1576162464e864f0f521e3427387ac8037044435586b3062607541d986af00361ae201bc02b003200d400a80dd006e1dec3b9876f06960c4c1d987770046024201bc01501ba159401b81d50f1d00de018802906220754073402b803200c43e5401980560064002803706a2082404c8b5500d2147406283130086223201bc019005608dc01b8015007a0d2c2b2888c807b08dc01b8015007a1b6c36e8313001500f600a80dd0aca00140ea8878806f001463f81d5069601ec06e887680570064002803100be00640188005002a2d9c40b820700561b941a8806918760312015c031000a03740ea8880803300d400c802b06da0dbc46a836d069e084411980690abe02ac062402b8056006401a8037069e07141b68015007a031c37580790dd900f600a834f095e03745da8c1f080600f405184f909660c4c2de88b8807b0d3c0e2820b02d207542598129125900de00c802b006a00f41a780370dde04543754037869e071406e8037040a22fc08a88b8807b05a4105834f038a1c8401bc015069e03745da840309662b042de8043021100ae00c8035005600541a7804b0aca00da015c019046600d4018802b0de605a4392402b802a03745da840300560d3c0188aff118900ae01881690275006600c802b007a01c401a8029002a0db402b807d11c201e446b407d86a208245aa8069018a14740218c3880e3033c00a80350aca0d440ff807111a2045446e407186a208245aa80c50a360c4c55d8b3d131100f60158035019e000c01bc03111c6263c628807080570064015803d006d015e00a838700ad00f600a802906da045c39180790e5900de0158019046600dc001872905e61c7201bc1c5010e08fc07f402b803200c400a803d009615943974023883e2bec110864d17de01f401583a9158a00dc011814e803302fc07c80350032024400a8c0d183e0dec174854f07ee075441340918052005401a8c0d01210066014801501ba04741b68015181a) (ReplayFast.packedGroup 6 0x83c36a408f88ba03f2046c08d126500561f280148097012c003402f8f6a268449e884b135207c4395884b005e25c2046c3150029022e04682ad0029021e1728014810302ec04b404180820052018c2ab0062005202ec0d901b60092021c1d900ad00e6154805d002b022c4ab8015010e20ec021879b00722594040891d01be074438688fb03aa32c40ec88c7110605b43f6408b810e20ec021879b00722594040808b1239021e00a80df0e1a00e44b280430f360dcc040891d040605f444181c3031a2582040c0e3002900e600a80870e1a00e426e80808073021c01c870c810f037c00a4039802a038c48e8039010302044b1403984960054043883b007209e2043c24b002a021c4b0825d04f1021e00a8087011e255c1378094811f005404780df0e1a0c7404089f312c50206005883b010225840488a9912ad024600a808f063a0de2040c01500861e6c0408090812b2b94441408f802a023c048c0e31239023e1258015008625643cd800b1076022c4b2808f12c613744f08278811f022c4b2822906aa16341a28960811708a400a820105b9021e06f870c810308a4102824d015a15445608c8d16b22c8c41c4073833e08e4039407f842629aa03dc0fb08e2103c05a407581da02aa026c205041e01ea019c1d300cd00c60458033006201344fd406b80f2102c01b406581ba03aa030c06700de015c54c805280b3001c07c404780160652016c1010e71006e25184a10045006606f87068017062c00d806100fe0164005894f005a01640c589328017006402c807f00c2006c06d818d030e05f40c5887d043e01941c984dd008e05542018795124e24cc4a8833909460dcc21d8b9d073a002c04083051279011e237804700d624ca023c795124e24cc119835b04d6011c49e40658fd6087c1b084bf08de01943ca8927126624f4119835b17c901961b08375072a0c640f3892707de24741f2806480b301fc00c80db030e05f402c81d90e8a01d4043809500722032043c203000a093203ac22301e60c0202cc01b02fa061c00c80db00b2018403f81d90406021c03a824d0aa214745ef87f880eb0d740ea81330fb601d45cb4087844e024203fc01901be061c363801901be062c0ec870680c30634030407580c6085c5648aff08de06da030c1870316018202cc18b030e063402c806180c20764404406180a21fa202cc01b030e062c02c892703b21fc202cc01900b20e4c0b1815f02ca006c06d818d030e05f40c5807514be13ac19385370176018203ac155020e160416480af0162275c4ec82c5139501a60ec874480b3006406d816303160594633801b030e05f402c80618fe21fac405840906b209d457f40598032036c0b1818b02ca319c00d80df03b2253c4998707005b00b4493405183b2252a026c033050e2812019c08b00620a7414289fc80630a8414f808e8037163c00cc1870316006400d8123003206340c3817d0316001c00d80d500620764038806700a2014c11381c108120272018c0990166018405580d3005b10245e0401b817e07640364019831603340728007031a061c0be810309e200645da8365099e059420d807705b600b41d58bd9025900660c580cd01ca006400d80310b02061c04f804c80630a94052401b80320aa400c827b0206062c003818d030e05f41f184f1003600b40ec8099016600f401580ab023210ec204859b08ad00b6034807100ce014402d820500fd006e03b89e1077e0ee402c831b14f20b245578a9d01d228b200cc003031603340728007031a061c03a802d003213c41f780328033028c00d80310032081404340a58b0a0aac15380a5077a2b9a03ac07504e5040e0c581870235022e0458c2505460a345524097812a1faa02ec05d012e0a4c4f740e98aba0422064c37315b902ee0ec81d311ed02560ec81d10fc50246114873c810f25dc5c340659296040c1728a9480bb025c02e829504fa27f202ec9f505122a42025c36117a9010e06d80430093092c012404581b20092021c0d9014500ee2a38170803f001c043400183020002008c20d0192056a000c18f049e095c0c581150002007c06e81930006001c0228043002203dc1e58be100960b445f5844d09ae0fe419782ce8023010c08a8007021e102c038803b012a27ac1ed8011024100ee003803b04ca2c9201dc09f00e1000600081930086102c003810e800300040c98042800303740c5800701b2011408a810f022204a4106855916ba16fc2d8804900ca0002012c117032200dc0498117000e03e40c38079004a02ec114858d06aa033a012c03703aa02440978063004a05fc01d4025800e03e411380250b1a03a41ae810500b904be00380f9006e061c03c840b0b7e035402e40e181f201745bb80ce817300d406380b901c2031204ecaff00cd000e001809c800f000c00340ed800603b2094c0031821047600187128237000c3f0411780062eaa08ac003102504460018766821f000c451410980060baa07fc0030d3503e600189ae81eb000c4bd40eb80061cca074c00312f1039e001891081af000c48940d3800624ba067c0031321032e0018938818f000c35b40c580061e8205fc0030f2102ee00187bc8173000c3dd40b38006251a055c0031245028e001891a8133000c4a1409380062512048c00311c90226001882c810f000c42a40838006)) (q (ReplayFast.packedGroup 5 0x9342a88ac1005a006456b801b12fd00660118858801b000c007800b00021fac4a5883502fe21f400b892704de0062001c00f03221fac007819101020614000801100ba002c3a287d30fb21ff4006800310190046007805d003e1e5400886bb00161d54010817f04ea2fdc2a8851d007d008602e800f00d21e5200fc0010b1e002c007801f106a00844a78001124e037c54c87068043007c00780010032002c0078835041a00844998bdd0a36147c55f856f192e042c4a8846f0095008600788c112660d5c1938c5d02fe21f200fc527157e153c010801e804720fc646885a803f002c0008b57003d00862938abf0a9e080c618401f81be1b52004c009000100764a58835081a249a00dc83f1306029c38b40178b1e0002004c3770011004606f8000801f038c000400984ee11745bf4007939a273c16189d108ca00e2002c3190b41000e00283f6800301240058079001600f4003801d023a00dc0228003002e033c00480f5006a253c1a98181031e000403281430426067c027800f0022014c031838101090026004800101250026005803d000e007408e80cf06aa083c25985b90a8200dc0228003002e067c0b58b99163e03dc00d8075031e084c026807f00c20024119854300e6017c21a83a51651006e022801b01ba02fa00dc0030432002c01e8007003a04740678355041e12cc2dc8541006e2e6407b85b70ade005c06880dd033e00ac01081b1003606ba00ec1930049005e00b80248037018c2378b1b0195005e01e80cf000e002c0c78001032600dc08e8045009a08cc0198017003e01f40378089003a043421d8b3d019200ec2e24017802e006c1aa80d10051006e00b820f0286006c11980b706a6014c06884c10bf215fc02d80ff01ae01ec2d88543004e151407781250872010a00bc0e700ce005c01140538a7a150455d85b9167a1304011404d806e037405c80c5018e020c09585b88067002c03c8001019e002c003803d0302063c0c98037023a10c401983550006083c25985b90a820134029800f01ba015a026c001028600dc1aa820f096616e42a08b9901ee02dc25082330b6204940cb823b14be084c2a184350702301426c80a10a2a02a2021c1130336067402a40338066039a01ec05900d600dc0c9809300da002c067806b006e064c0c88185007a089c026824d0aa214745ef80370322010a036c0cf00d600dc0c98191030a00f41138355023d00f603881d9007901ae005806d08a601aa036c08f00160244067800706aa12cc2dd84ff01c1017e2dd84ff0b622aec036854308762f7402f406d80da2cf402d408f86ca001c0058bb515d2023c16d40918422) (ReplayFast.packedGroup 4 0x300220004007893c8003001c0008375000a16141ca8469006100162b280050006002c007801c800b000c002800d0011001600180070016004c0048007001e0014046801480270014009400383b2000a00ac0871559004e53080c1011500260078008800f004c00780070013014400140078012004c0008319001e002c0018321008201440ec8533124e20d406f8007009e1c1a009c00f08a6004c2298001063205fc1f7800300020c641c98014801b003400b401580820054505401788a6003c009c047024e000a006c453001e0014288800102fe0fbc0018041002a26f4493835f099e004a002c00106320b6c002830302fe0ada001c01100ba003c005800d000605fc04083270e8a1f4c3fe823d033e2d5c2a78acf101a125c1d2817315e1000e00681d50006004402e800f0016000413a801704fe23a404d88250ef2219c0a180b704022d5c2a78abb0a8a2cf447789e109ba090424b83a511da10d425080bc802f000c00681d1002201740058001002e22643da89a11096243410080191862153c55d8b3d135213744d380ad01be1caa00cc05d00221ed4005884b1342003c00080df0e5600bc13780ad00ee25c407889a6802f000402e82750016005c00d80df003200041bb800b06c2086c061401b80020e4c15b4019987a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17811 : (runProg 6 (evenMask 217) (s17811,get4 s17811 0) p17811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17811 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5408,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1502 29),(R (R Z6857 u68 68) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2731,Z4230⟩,⟨⟨Z512,Z5541,Z512,Z512⟩,⟨Z1821,(R Z7563 u64 64),Z1821,Z1821⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4609 u60 60) u124 124)⟩,⟨⟨Z926,Z5675,Z926,Z926⟩,Z2225,Z3339,(R Z5141 u106 106)⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5812,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u109 (R u103 Z2422 103) 109),Z3739,Z5249⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1536 93),(R (R Z6970 u64 64) u70 70),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2775,Z4294⟩,⟨⟨(R Z562 u76 76),(R (R Z5578 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1837,(R Z7762 u64 64),Z1837,Z1837⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z984,Z5719,Z984,Z984⟩,(R u45 Z2297 45),Z3455,(R (R (R Z5175 u60 60) u106 106) u124 124)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2507 113),Z3830,Z5280⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5488 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1592 93),(R (R Z7166 u64 64) u71 71),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u103 Z2819 103),Z4402⟩,⟨⟨Z671,(R (R Z5605 u60 60) u124 124),Z671,Z671⟩,Z1931,Z3208,Z5075⟩,⟨⟨Z1042,Z5742,Z1042,Z1042⟩,(R u109 Z2322 109),Z3531,(R Z5201 u106 106)⟩,⟨⟨Z1406,(R Z6533 u99 99),Z1406,Z1406⟩,(R u113 Z2553 113),Z3881,Z5306⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5515,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u88 Z2873 88),Z4518⟩,⟨⟨(R u80 Z819 80),Z5641,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u103 (R (R Z2029 u71 71) u99 99) 103),Z3298,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z1128,(R (R Z5783 u60 60) u124 124),Z1128,Z1128⟩,(R u109 Z2358 109),Z3645,Z5226⟩,⟨⟨(R u29 Z1472 29),(R (R Z6798 u68 68) u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2616 113),Z4170,Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5412 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1506 29),(R Z6869 u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2748,(R (R Z4241 u60 60) u124 124)⟩,⟨⟨(R u12 Z522 12),(R (R Z5556 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1825,(R Z7626 u64 64),Z1825,Z1825⟩,Z3018,(R Z4655 u106 106)⟩,⟨⟨Z934,Z5693,Z934,Z934⟩,(R Z2241 u99 99),Z3353,Z5146⟩,⟨⟨(R u88 Z1240 88),(R Z5839 u106 106),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R Z2456 u64 64),Z3759,Z5256⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1556 29),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2780,Z4310⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5583,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R (R Z1867 u68 68) u99 99) u104 104),(R Z7776 u99 99),(R (R (R Z1867 u68 68) u99 99) u104 104),(R (R (R Z1867 u68 68) u99 99) u104 104)⟩,(R u109 (R u93 Z3147 93) 109),Z5059⟩,⟨⟨(R u28 Z991 28),Z5723,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u45 Z2303 45),Z3462,Z5179⟩,⟨⟨Z1327,(R (R Z5861 u60 60) u124 124),Z1327,Z1327⟩,(R u113 Z2512 113),Z3857,(R Z5294 u106 106)⟩⟩,⟨⟨⟨Z264,Z5495,Z264,Z264⟩,⟨Z1604,(R Z7219 u104 104),Z1604,Z1604⟩,(R u103 Z2829 103),Z4422⟩,⟨⟨Z696,(R Z5618 u106 106),Z696,Z696⟩,Z1943,(R Z3235 u64 64),Z5086⟩,⟨⟨(R u93 Z1076 93),Z5746,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2329,Z3589,Z5208⟩,⟨⟨(R Z1410 u92 92),(R Z6650 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2557 113),Z4123,(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z471 12),Z5519,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1723,(R Z7530 u64 64),Z1723,Z1723⟩,(R u88 Z2884 88),Z4535⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5647 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2047,Z3306,Z5118⟩,⟨⟨(R Z1146 u70 70),(R Z5797 u106 106),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u45 Z2383 45),Z3675,Z5231⟩,⟨⟨(R u29 Z1476 29),(R Z6812 u68 68),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2675 u124 124),(R (R Z4178 u60 60) u124 124),Z5369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5425,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1510 29),(R (R Z6884 u70 70) u71 71),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2754,Z4254⟩,⟨⟨Z551,(R Z5570 u106 106),Z551,Z551⟩,⟨Z1829,(R Z7735 u99 99),Z1829,Z1829⟩,Z3041,(R Z4671 u106 106)⟩,⟨⟨Z960,Z5700,Z960,Z960⟩,(R u12 Z2249 12),Z3375,Z5159⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,(R (R Z2461 u16 16) u64 64),Z3763,Z5263⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1566 29),(R (R Z7030 u64 64) u70 70),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2784,(R Z4343 u106 106)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5595 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7807 u64 64) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z3181 u64 64),Z5064⟩,⟨⟨(R u28 Z998 28),(R Z5734 u106 106),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2314 109),Z3467,(R (R Z5184 u60 60) u124 124)⟩,⟨⟨(R Z1355 u92 92),(R (R Z5867 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2519 113),Z3873,Z5298⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5499,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1641 88),(R Z7268 u104 104),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2835,Z4463⟩,⟨⟨(R Z748 u16 16),(R Z5632 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1973 u70 70) u104 104),Z3258,Z5093⟩,⟨⟨(R u93 Z1088 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2333 45),Z3615,Z5217⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R (R Z6726 u68 68) u70 70),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u49 Z2588 49),Z4138,Z5322⟩⟩,⟨⟨⟨Z478,(R (R Z5529 u60 60) u124 124),Z478,Z478⟩,⟨Z1761,(R Z7540 u104 104),Z1761,Z1761⟩,Z2963,Z4547⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2122 109),(R Z3316 u124 124),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5804 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u45 Z2395 45),Z3716,Z5238⟩,⟨⟨(R u93 Z1485 93),(R (R Z6840 u68 68) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2680 u124 124),Z4187,(R (R Z5387 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1532 93),(R Z6925 u70 70),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2769,Z4270⟩,⟨⟨Z557,(R (R Z5574 u60 60) u124 124),Z557,Z557⟩,⟨Z1833,Z7748,Z1833,Z1833⟩,Z3045,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z979,(R (R Z5706 u60 60) u124 124),Z979,Z979⟩,Z2273,Z3434,Z5163⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2497 49),Z3813,Z5267⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5464,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1580 93),(R (R Z7087 u71 71) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2794,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5601 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u109 (R u103 Z1912 103) 109),Z3199,Z5069⟩,⟨⟨Z1005,Z5738,Z1005,Z1005⟩,(R u109 Z2318 109),Z3501,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨(R Z1359 u92 92),(R (R Z5872 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2549 113),Z3877,Z5302⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5503 u60 60) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7370 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5637 u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R (R u103 (R (R Z2025 u71 71) u99 99) 103) u104 104),Z3263,Z5106⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5771 u60 60) u106 106) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u45 Z2337 45),Z3620,Z5221⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),(R (R Z6756 u68 68) u104 104),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u113 Z2603 113),Z4155,(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z507 u76 76) u106 106),Z5536,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1789,(R Z7551 u64 64),Z1789,Z1789⟩,Z2990,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z894,Z5661,Z894,Z894⟩,Z2159,Z3331,Z5133⟩,⟨⟨(R u88 Z1228 88),(R (R Z5808 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u109 Z2411 109),Z3724,(R (R Z5244 u60 60) u124 124)⟩,⟨⟨(R u93 Z1491 93),(R (R (R Z6848 u68 68) u99 99) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2713 113),Z4206,(R Z5401 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5409 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1503 29),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2734,Z4231⟩,⟨⟨(R u12 Z513 12),(R (R Z5548 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1822,(R (R Z7611 u64 64) u104 104),Z1822,Z1822⟩,Z2999,(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z927,(R (R Z5677 u60 60) u124 124),Z927,Z927⟩,(R Z2236 u99 99),Z3341,Z5142⟩,⟨⟨(R u88 Z1236 88),(R (R Z5814 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u109 (R u103 Z2423 103) 109),Z3741,(R Z5251 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1553,(R Z6994 u70 70),Z1553,Z1553⟩,Z2776,Z4298⟩,⟨⟨(R Z563 u76 76),Z5579,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1838,(R (R Z7769 u99 99) u104 104),Z1838,Z1838⟩,(R u45 (R u29 Z3121 29) 45),Z4731⟩,⟨⟨Z985,Z5720,Z985,Z985⟩,(R u45 Z2298 45),Z3456,(R Z5176 u106 106)⟩,⟨⟨(R u93 Z1292 93),Z5858,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2508 113),Z3842,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5491 u60 60) u106 106) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1593 93),Z7202,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u103 Z2821 103),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R Z693 u16 16),Z5606,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1936,Z3209,(R Z5081 u106 106)⟩,⟨⟨(R u29 Z1044 29),Z5743,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2325 109),Z3533,Z5203⟩,⟨⟨(R Z1407 u92 92),(R Z6537 u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2554 113),Z3882,(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨Z459,Z5516,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u88 Z2875 88),(R Z4527 u106 106)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5642,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,Z2041,Z3299,Z5113⟩,⟨⟨(R u88 Z1132 88),(R (R Z5786 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 Z2363 109),Z3649,(R Z5228 u106 106)⟩,⟨⟨(R u29 Z1473 29),(R Z6800 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2628,Z4171,(R (R Z5360 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5415 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1507 29),(R (R Z6873 u64 64) u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2749,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z531,Z5557,Z531,Z531⟩,⟨Z1826,(R Z7629 u64 64),Z1826,Z1826⟩,(R Z3023 u60 60),(R (R (R Z4662 u60 60) u106 106) u124 124)⟩,⟨⟨Z936,Z5694,Z936,Z936⟩,Z2242,Z3357,Z5147⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R (R Z2458 u16 16) u64 64),Z3760,Z5257⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1557 29),(R Z7017 u70 70),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2781,Z4314⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5584 u60 60) u124 124),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R (R Z1869 u68 68) u99 99) u104 104),(R Z7797 u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104),(R (R (R Z1869 u68 68) u99 99) u104 104)⟩,(R u109 (R u93 Z3150 93) 109),Z5060⟩,⟨⟨Z992,Z5724,Z992,Z992⟩,(R u45 Z2306 45),Z3463,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨Z1343,(R (R Z5863 u60 60) u124 124),Z1343,Z1343⟩,(R u113 Z2514 113),Z3861,(R (R (R Z5295 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨Z265,(R (R Z5496 u60 60) u124 124),Z265,Z265⟩,⟨Z1606,Z7222,Z1606,Z1606⟩,(R u103 Z2830 103),Z4426⟩,⟨⟨(R Z722 u70 70),Z5621,(R Z722 u70 70),(R Z722 u70 70)⟩,Z1945,Z3237,Z5088⟩,⟨⟨(R u93 Z1077 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2330 45),Z3595,Z5209⟩,⟨⟨(R Z1411 u92 92),(R (R Z6714 u68 68) u70 70),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2558 113),Z4126,(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z472 12),Z5521,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1735,(R (R Z7531 u99 99) u104 104),Z1735,Z1735⟩,(R u113 Z2921 113),Z4538⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z2052 u8 8) u39 39),(R Z3312 u124 124),(R Z5120 u106 106)⟩,⟨⟨Z1148,(R (R (R Z5799 u60 60) u106 106) u124 124),Z1148,Z1148⟩,(R u45 Z2385 45),Z3691,(R (R Z5232 u60 60) u124 124)⟩,⟨⟨(R u29 Z1477 29),(R Z6813 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2676 u124 124),(R (R Z4179 u60 60) u124 124),(R (R Z5370 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1527 93),(R (R Z6896 u70 70) u71 71),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2757,Z4258⟩,⟨⟨Z554,(R Z5571 u106 106),Z554,Z554⟩,⟨Z1830,(R Z7741 u104 104),Z1830,Z1830⟩,Z3042,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z967,Z5701,Z967,Z967⟩,(R u12 Z2255 12),Z3382,Z5160⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R Z5846 u106 106),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,(R u80 Z2480 80),Z3764,Z5264⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5459,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1567 29),(R Z7039 u71 71),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2786,Z4350⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5596,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u109 Z1905 109),(R (R Z7811 u64 64) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3182 u64 64),(R Z5066 u106 106)⟩,⟨⟨Z999,(R (R (R Z5735 u60 60) u106 106) u124 124),Z999,Z999⟩,(R u109 Z2315 109),Z3489,Z5185⟩,⟨⟨(R Z1356 u92 92),Z5868,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2521 113),Z3874,Z5299⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5500 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z7277 u64 64),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2840,Z4467⟩,⟨⟨(R Z776 u71 71),(R Z5634 u106 106),(R Z776 u71 71),(R Z776 u71 71)⟩,(R (R Z1974 u70 70) u104 104),Z3259,Z5096⟩,⟨⟨Z1091,Z5752,Z1091,Z1091⟩,(R u45 Z2334 45),Z3617,Z5218⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u49 Z2589 49),Z4143,(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨Z491,Z5530,Z491,Z491⟩,⟨(R Z1762 u106 106),(R Z7542 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2965,Z4550⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5657,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2152,Z3317,Z5126⟩,⟨⟨(R u88 Z1181 88),Z5805,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u45 Z2398 45),Z3718,(R Z5240 u106 106)⟩,⟨⟨(R u93 Z1486 93),(R Z6841 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2682 49),Z4190,(R Z5397 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1533 93),(R (R Z6951 u70 70) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2770,Z4274⟩,⟨⟨Z558,Z5575,Z558,Z558⟩,⟨Z1834,Z7749,Z1834,Z1834⟩,(R Z3046 u124 124),Z4705⟩,⟨⟨Z980,Z5712,Z980,Z980⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3451,Z5164⟩,⟨⟨(R u29 Z1266 29),Z5853,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u49 Z2502 49),Z3826,(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5470 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1583 93),(R (R Z7094 u64 64) u71 71),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2796,Z4366⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5602,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1924,Z3205,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u28 Z1009 28),Z5739,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u109 Z2319 109),Z3505,(R (R Z5191 u60 60) u124 124)⟩,⟨⟨Z1360,(R (R Z5993 u68 68) u99 99),Z1360,Z1360⟩,(R u113 Z2550 113),Z3878,Z5303⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5506 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7376 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2867,Z4507⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5638,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R (R u103 (R (R Z2026 u71 71) u99 99) 103) u104 104),Z3292,(R Z5108 u106 106)⟩,⟨⟨(R Z1119 u24 24),Z5779,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2338 45),Z3633,Z5222⟩,⟨⟨(R u29 Z1468 29),(R Z6760 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2605 113),(R Z4162 u106 106),Z5343⟩⟩,⟨⟨⟨(R (R Z508 u76 76) u106 106),Z5537,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1818,Z7552,Z1818,Z1818⟩,(R (R Z2993 u106 106) u124 124),(R Z4595 u106 106)⟩,⟨⟨Z896,(R (R Z5669 u60 60) u124 124),Z896,Z896⟩,Z2189,Z3333,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R u88 Z1229 88),Z5809,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3733,Z5245⟩,⟨⟨(R u93 Z1493 93),(R (R Z6849 u68 68) u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2714 113),Z4207,Z5403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5410,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1504 29),(R Z6863 u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2737,Z4234⟩,⟨⟨(R u12 Z518 12),(R Z5552 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1823,Z7618,Z1823,Z1823⟩,Z3011,Z4618⟩,⟨⟨Z932,(R (R (R Z5690 u60 60) u106 106) u124 124),Z932,Z932⟩,(R Z2237 u99 99),Z3351,Z5143⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5815 u60 60) u124 124),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,(R u109 Z2424 109),Z3756,Z5253⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5440 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1554 29),(R (R Z7000 u64 64) u70 70),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2777,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u12 Z567 12),Z5580,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1858,(R (R Z7770 u99 99) u104 104),Z1858,Z1858⟩,(R u45 (R u29 Z3125 29) 45),Z5057⟩,⟨⟨Z986,Z5721,Z986,Z986⟩,(R u45 Z2299 45),Z3458,(R Z5177 u106 106)⟩,⟨⟨(R u93 Z1293 93),Z5859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2510 113),Z3850,Z5283⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5492 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1594 93),(R Z7207 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u103 Z2823 103),Z4417⟩,⟨⟨(R Z694 u16 16),Z5607,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1937,Z3211,Z5083⟩,⟨⟨(R u29 Z1057 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u109 Z2326 109),Z3536,(R (R Z5205 u60 60) u124 124)⟩,⟨⟨(R Z1408 u92 92),(R (R Z6599 u64 64) u99 99),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2555 113),Z3884,Z5308⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5517,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7500 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u88 Z2879 88),Z4529⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5644 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z2042,Z3300,Z5114⟩,⟨⟨(R u88 Z1134 88),(R (R Z5787 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 Z2364 109),Z3651,Z5229⟩,⟨⟨(R u29 Z1474 29),(R Z6801 u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2647,Z4174,Z5367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5416 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1508 29),(R (R Z6877 u64 64) u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2750,Z4247⟩,⟨⟨Z538,(R Z5566 u106 106),Z538,Z538⟩,⟨Z1827,(R (R Z7733 u99 99) u104 104),Z1827,Z1827⟩,Z3037,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩,⟨⟨Z941,(R (R Z5695 u60 60) u124 124),Z941,Z941⟩,Z2243,Z3359,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5841 u106 106),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R (R Z2459 u16 16) u64 64),Z3761,(R Z5261 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5449,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1564 29),(R (R Z7021 u64 64) u70 70),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2782,Z4326⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5585 u60 60) u124 124),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z7798 u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u109 (R u93 Z3151 93) 109),Z5061⟩,⟨⟨Z993,(R Z5732 u106 106),Z993,Z993⟩,(R u45 Z2312 45),Z3464,Z5181⟩,⟨⟨Z1353,Z5864,Z1353,Z1353⟩,(R u113 Z2515 113),Z3866,(R Z5296 u106 106)⟩⟩,⟨⟨⟨Z266,Z5497,Z266,Z266⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7223,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u103 Z2832 103),(R Z4442 u106 106)⟩,⟨⟨Z724,(R (R Z5622 u60 60) u124 124),Z724,Z724⟩,Z1948,Z3242,Z5089⟩,⟨⟨(R u93 Z1082 93),Z5749,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2331 45),Z3613,Z5211⟩,⟨⟨Z1412,(R (R Z6721 u68 68) u70 70),Z1412,Z1412⟩,(R u49 Z2578 49),Z4130,Z5312⟩⟩,⟨⟨⟨(R u12 Z475 12),Z5526,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1759 u106 106),(R (R Z7538 u64 64) u99 99),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2942,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5650 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z2084 45),Z3314,Z5121⟩,⟨⟨Z1167,(R Z5800 u106 106),Z1167,Z1167⟩,(R u45 Z2386 45),Z3708,Z5234⟩,⟨⟨(R u29 Z1483 29),(R (R Z6817 u64 64) u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2677,Z4183,(R (R Z5379 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5428 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1530 93),(R Z6904 u70 70),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2762,Z4262⟩,⟨⟨Z555,Z5572,Z555,Z555⟩,⟨Z1831,(R Z7742 u104 104),Z1831,Z1831⟩,Z3043,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z970,(R (R Z5702 u60 60) u124 124),Z970,Z970⟩,(R u12 Z2257 12),Z3385,Z5161⟩,⟨⟨(R u88 Z1249 88),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R Z2482 u104 104),Z3773,(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5461 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1568 29),(R Z7048 u71 71),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2787,Z4352⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5597,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z1906 109),(R Z7822 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3183,Z5067⟩,⟨⟨(R u28 Z1003 28),(R Z5736 u106 106),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u109 Z2316 109),Z3491,Z5186⟩,⟨⟨(R Z1357 u92 92),(R (R Z5869 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2529 49),Z3875,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨Z314,Z5501,Z314,Z314⟩,⟨(R u88 Z1647 88),Z7283,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2843,Z4470⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R (R Z1976 u70 70) u104 104),Z3260,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z1114,Z5756,Z1114,Z1114⟩,(R u45 Z2335 45),Z3618,(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u49 Z2591 49),Z4146,Z5334⟩⟩,⟨⟨⟨Z502,Z5533,Z502,Z502⟩,⟨(R Z1763 u106 106),(R Z7544 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2970 u60 60),Z4551⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5658,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2157,Z3321,Z5129⟩,⟨⟨(R u88 Z1183 88),Z5806,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u109 Z2409 109),Z3719,Z5241⟩,⟨⟨(R u93 Z1489 93),(R Z6842 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2705,Z4198,(R Z5398 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5436 u106 106),Z35,Z35⟩,⟨(R u93 Z1534 93),(R (R Z6958 u64 64) u70 70),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2771,Z4278⟩,⟨⟨(R Z560 u76 76),Z5576,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1835,(R Z7753 u64 64),Z1835,Z1835⟩,(R Z3047 u124 124),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z982,(R (R Z5714 u60 60) u124 124),Z982,Z982⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),Z3452,(R Z5172 u106 106)⟩,⟨⟨(R u29 Z1267 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2505 49),Z3827,(R Z5278 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5476,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1590 93),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2802,Z4378⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5603,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1925,Z3206,Z5071⟩,⟨⟨(R u88 Z1016 88),(R (R Z5740 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u109 Z2320 109),Z3527,Z5194⟩,⟨⟨(R u28 Z1368 28),(R Z6006 u68 68),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u113 Z2551 113),Z3879,(R (R Z5304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5507 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7382 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u88 Z2870 88),Z4510⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5639,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R (R u103 (R Z2027 u71 71) 103) u104 104),Z3293,Z5109⟩,⟨⟨(R Z1121 u24 24),(R (R Z5780 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u45 Z2339 45),Z3635,Z5223⟩,⟨⟨(R u29 Z1470 29),(R Z6772 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2612 113),(R Z4163 u106 106),(R Z5345 u106 106)⟩⟩,⟨⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5539 u60 60) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1819,(R Z7556 u64 64),Z1819,Z1819⟩,(R (R Z2995 u106 106) u124 124),Z4602⟩,⟨⟨Z906,(R Z5673 u106 106),Z906,Z906⟩,Z2211,Z3335,Z5137⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5810,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u109 Z2420 109),Z3735,Z5246⟩,⟨⟨(R u93 Z1499 93),(R (R Z6850 u68 68) u99 99),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2719 113),Z4211,(R (R Z5405 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5411,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1505 29),(R (R Z6868 u64 64) u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2747,Z4235⟩,⟨⟨(R u12 Z519 12),Z5554,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1824,(R Z7622 u64 64),Z1824,Z1824⟩,Z3016,(R Z4651 u106 106)⟩,⟨⟨Z933,(R Z5692 u106 106),Z933,Z933⟩,Z2238,Z3352,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5838 u106 106),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2435,Z3758,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5441,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1555 29),(R (R Z7009 u70 70) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2778,Z4306⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5581 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z7775 u64 64) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,(R u109 (R u93 Z3141 93) 109),Z5058⟩,⟨⟨Z989,(R (R Z5722 u60 60) u124 124),Z989,Z989⟩,(R u45 Z2302 45),Z3460,Z5178⟩,⟨⟨Z1307,(R (R Z5860 u60 60) u124 124),Z1307,Z1307⟩,(R u113 Z2511 113),Z3854,Z5284⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5493 u106 106),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1595 93),Z7211,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u103 Z2827 103),Z4418⟩,⟨⟨(R Z695 u16 16),(R (R Z5614 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1940,(R Z3234 u64 64),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),Z5745,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2328 109),Z3540,Z5206⟩,⟨⟨(R Z1409 u92 92),(R Z6649 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2556 113),Z3885,Z5309⟩⟩,⟨⟨⟨Z465,(R (R Z5518 u60 60) u124 124),Z465,Z465⟩,⟨Z1712,(R Z7523 u104 104),Z1712,Z1712⟩,(R u88 Z2881 88),Z4534⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5646,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2044,Z3305,Z5116⟩,⟨⟨Z1139,(R Z5796 u106 106),Z1139,Z1139⟩,(R u109 Z2365 109),Z3672,Z5230⟩,⟨⟨(R u29 Z1475 29),(R (R Z6805 u64 64) u68 68),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2660,Z4175,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1509 29),(R (R Z6880 u64 64) u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2752,Z4250⟩,⟨⟨Z550,(R (R (R Z5569 u60 60) u106 106) u124 124),Z550,Z550⟩,⟨Z1828,(R Z7734 u99 99),Z1828,Z1828⟩,Z3038,(R Z4667 u106 106)⟩,⟨⟨Z959,(R (R Z5699 u60 60) u124 124),Z959,Z959⟩,(R u12 Z2246 12),Z3372,(R Z5158 u106 106)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z5842 u106 106),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R (R Z2460 u16 16) u64 64),Z3762,Z5262⟩⟩,⟨⟨⟨Z88,(R (R Z5451 u60 60) u124 124),Z88,Z88⟩,⟨(R u29 Z1565 29),(R Z7027 u70 70),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2783,Z4334⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5586,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u45 Z1879 45),(R (R Z7802 u64 64) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3158,Z5062⟩,⟨⟨(R u28 Z997 28),(R Z5733 u106 106),(R u28 Z997 28),(R u28 Z997 28)⟩,(R u109 Z2313 109),Z3465,Z5182⟩,⟨⟨(R Z1354 u92 92),(R (R Z5866 u60 60) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2517 113),Z3868,(R Z5297 u106 106)⟩⟩,⟨⟨⟨Z267,Z5498,Z267,Z267⟩,⟨(R u88 (R u80 Z1640 80) 88),Z7253,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u103 Z2833 103),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R Z747 u16 16),Z5623,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1972 u70 70) u104 104),Z3246,Z5091⟩,⟨⟨(R u93 Z1083 93),(R (R Z5750 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2332 45),Z3614,Z5213⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u49 Z2587 49),Z4134,Z5321⟩⟩,⟨⟨⟨Z476,Z5528,Z476,Z476⟩,⟨(R Z1760 u106 106),(R Z7539 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2946,Z4546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5651 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2121 109),(R Z3315 u124 124),Z5123⟩,⟨⟨(R Z1169 u24 24),Z5802,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u45 Z2394 45),Z3710,Z5236⟩,⟨⟨(R u93 Z1484 93),(R (R Z6839 u68 68) u99 99),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2679 u124 124),Z4186,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5430,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1531 93),(R Z6913 u70 70),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2768,Z4266⟩,⟨⟨Z556,Z5573,Z556,Z556⟩,⟨Z1832,(R (R Z7747 u64 64) u104 104),Z1832,Z1832⟩,Z3044,Z4687⟩,⟨⟨Z971,(R (R Z5705 u60 60) u124 124),Z971,Z971⟩,(R u12 Z2260 12),Z3430,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z1254,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1254,Z1254⟩,(R u49 Z2493 49),Z3801,Z5266⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5463,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1569 29),(R Z7061 u71 71),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2791,Z4354⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7831 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3195,Z5068⟩,⟨⟨(R u28 Z1004 28),(R Z5737 u106 106),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2317 109),Z3498,(R (R Z5187 u60 60) u124 124)⟩,⟨⟨Z1358,(R (R Z5870 u60 60) u124 124),Z1358,Z1358⟩,(R u49 Z2532 49),Z3876,Z5301⟩⟩,⟨⟨⟨Z317,Z5502,Z317,Z317⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z7312 u104 104),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u80 Z807 80),(R Z5636 u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R u103 (R Z2024 u99 99) 103) u104 104),Z3261,Z5102⟩,⟨⟨(R Z1117 u24 24),(R (R Z5758 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u45 Z2336 45),Z3619,Z5220⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),(R Z6754 u68 68),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,(R u113 Z2602 113),Z4147,Z5335⟩⟩,⟨⟨⟨(R Z506 u76 76),(R Z5535 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1788 u39 39),(R (R Z7545 u64 64) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2979,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z883,(R (R Z5660 u60 60) u124 124),Z883,Z883⟩,Z2158,Z3325,Z5132⟩,⟨⟨(R Z1200 u71 71),Z5807,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u109 (R u103 Z2410 103) 109),Z3722,Z5243⟩,⟨⟨(R u93 Z1490 93),(R (R Z6847 u64 64) u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2708 113),Z4203,(R (R (R Z5400 u60 60) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1535 93),(R Z6966 u70 70),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2774,Z4290⟩,⟨⟨(R Z561 u76 76),Z5577,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1836,(R Z7758 u64 64),Z1836,Z1836⟩,(R Z3049 u124 124),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z983,(R Z5718 u106 106),Z983,Z983⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3454,(R Z5174 u106 106)⟩,⟨⟨(R u93 Z1281 93),Z5856,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2506 113),Z3829,Z5279⟩⟩,⟨⟨⟨(R (R (R Z139 u68 68) u71 71) u99 99),(R (R Z5478 u60 60) u124 124),(R (R (R Z139 u68 68) u71 71) u99 99),(R (R (R Z139 u68 68) u71 71) u99 99)⟩,⟨(R u93 Z1591 93),(R (R Z7157 u64 64) u71 71),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2815,Z4386⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5604,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1928,Z3207,Z5072⟩,⟨⟨(R u88 Z1022 88),Z5741,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z2321 109),Z3528,Z5196⟩,⟨⟨(R u28 Z1369 28),(R (R Z6026 u64 64) u68 68),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u113 Z2552 113),Z3880,Z5305⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7493 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2871,Z4511⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5640 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R (R u103 (R (R Z2028 u71 71) u99 99) 103) u104 104),Z3294,Z5110⟩,⟨⟨(R u88 Z1122 88),Z5781,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2357 109),Z3642,Z5224⟩,⟨⟨(R u29 Z1471 29),(R Z6793 u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2614 113),Z4167,(R (R Z5349 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z511 u76 76) u106 106),Z5540,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1820,(R Z7560 u64 64),Z1820,Z1820⟩,(R (R Z2996 u106 106) u124 124),Z4606⟩,⟨⟨Z920,Z5674,Z920,Z920⟩,Z2212,Z3337,Z5139⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5811 u60 60) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u109 Z2421 109),Z3737,Z5247⟩,⟨⟨(R u29 Z1501 29),(R (R Z6856 u68 68) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2720 113),(R Z4227 u106 106),Z5406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17811 ok17811)
